import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.StaticPowers

/-! If the placement itself decides membership, a single witness
supplies copies at every horizontal vertex. The copied conditions
may have different bits, but the designated label of each remains
in the fibre after all binary coordinates are erased. -/
namespace DiagramForcing.Ground
open DiagramStage.Construction DiagramSelection LocalClasses
open LiftedProbe (Order)
noncomputable section
variable [ArraySize] {D I G H M V A : Type 1} [Order D] [Group G]
  [Action G I] [Action G D] [OrderedAction G D] [Group H] [Action H I]
  {J : Ground D I G} {p q : D} [Action H (Above q)] [OrderedAction H (Above q)]
  {full : D → Prop}
local notation "K" => ArraySize.K

open Arrays Rows.Presentation Language
namespace Rules
variable {Z : Data J p q H K M V A full} (k : Rules Z) (B : Basis H I K)

variable {X : Table J K} {f : Above q → I → Prop} (h : Supports p X)

theorem recordedAt (b : recorded J X f) (z : determined J X)
    (x : B.Trial) : (Z.items B.input h).atD x = f := by
  funext r i
  apply propext
  rw [b r i]
  constructor
  · rintro ⟨t,m,e,_,v⟩
    exact ⟨t,fun n l => z m n i (e.trans l.symm) (e.symm ▸ t) v⟩
  rintro ⟨t,v⟩
  exact ⟨t,Marked.bare J K r.val,rfl,fun _ _ _ x => x.elim,v _ rfl⟩

theorem staticAtlas (b : recorded J X f) (z : determined J X) :
    Atlas.Constant (Z.book B.input h).names := by
  let R := Z.items B.input h
  let L : Single J q H B.Trial := {
    atD := fun _ => f
    has := by
      intro u r i a
      exact ((b r i).mp a).1
    agree := by
      intro u r t i e g
      change f r i ↔ f t i
      rw [← recordedAt (Z:=Z) B h b z u]
      exact R.agree e g
    push := by
      intro a u r i
      change f (a • r) (a • i) ↔ f r i
      have y := R.push a u r i
      change R.atD (a • u) _ _ ↔ R.atD u _ _ at y
      simpa only [R,recordedAt (Z:=Z) B h b z] using y }
  have eq : R = L := by
    have m : R.atD = L.atD := funext (recordedAt (Z:=Z) B h b z)
    exact (show ∀ Y Y' : Single J q H B.Trial, Y.atD = Y'.atD → Y = Y' from
      by rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ rfl; rfl) _ _ m
  change Atlas.Constant (R.labels Z.pos).names
  rw [eq]
  exact fun _ _ => rfl

theorem repeated (z : determined J X)
    (yes : B.base.Dense (Witnessed X Z.near)) :
    WideSide (Z.items B.input h) M Z.window.flat := by
  obtain ⟨_,_,m,i,w,l,_⟩ := yes B.base (Bits.Extends.self _)
  intro u v e
  let C := Z.lower.get v e m.dia i w
  let t := Batch.atFace (m:=m) C
  have a : (X i).holds t :=
    (Marked.space J K).decide (bareBelow C.le)
      (Single.anchored (h.up C.copies.root) C.new) l
  refine ⟨fun n => C.copies.perm (n,n) • i,?_,?_⟩
  · intro j k eq
    exact (Prod.mk.inj (Copies.different (t:=t) C.copies C.new C.fresh eq)).1
  intro n
  let g := C.copies.perm (n,n)
  have y := (sent g X t i).mpr a
  rw [h _ (C.copies.fixed _)] at y
  have r := (J.moved g C.face i).mpr C.new
  have s := z (g • t) (Marked.bare J K (g • C.face)) _ rfl r y
  have d := C.whole (n,n)
  exact ⟨⟨J.mono d r,Sees.up ⟨Marked.bare J K (g • C.face),rfl,fun _ _ _ x => x.elim,s⟩ d⟩,C.profile _⟩

theorem validFibre (b : recorded J X f) (z : determined J X)
    (yes : B.base.Dense (Witnessed X Z.near)) (no : Avoids p X Z.far B.base) :
    B.Valid (fun _ => Tokens.simple (inParents Z)) (fun _ => f)
      ((k.routed B).phi (parents Z).names (Z.book B.input h).names) ∧
    B.Valid (fun _ => Tokens.simple f) (fun _ => inParents Z)
      ((k.routed B).phi (Z.book B.input h).names (parents Z).names) := by
  let c := k.routed B
  let T := Z.book B.input h
  let Y := parents (Ω:=B.Trial) Z
  have w := repeated B h z yes
  have low := Z.flatItems B.input h (fun u => Z.low (by
    rintro ⟨m,j,r,y,g⟩
    exact no _ (Z.above₂ _ _ r)
      (fun v w => (u.reads _ _ _ v).symm.trans (y _ _ _ w)) ⟨j,r,g⟩))
  have t := staticAtlas (Z:=Z) B h b z
  have a : Atlas.Constant Y.names := fun _ _ => rfl
  have front := c.checkPhi _ _ Y.unambiguous T.unambiguous
    (Single.on_parents Z.parents Z.pos.fix w)
  have back := c.checkPhi _ _ T.unambiguous Y.unambiguous
    (fits_side low (Z.spread.horizontal Z.pos.fix))
  have eq : (fun _ : B.Trial => f) = (Z.items B.input h).atD :=
    (funext (recordedAt (Z:=Z) B h b z)).symm
  have e : (fun _ : B.Trial => Tokens.simple f) =
      (fun x => Tokens.simple ((Z.items B.input h).atD x)) := by
    funext x
    rw [recordedAt (Z:=Z) B h b z x]
  rw [eq,e]
  exact ⟨k.constantValid B Y T a t front,k.constantValid B T Y t a back⟩

end Rules
end
end DiagramForcing.Ground
