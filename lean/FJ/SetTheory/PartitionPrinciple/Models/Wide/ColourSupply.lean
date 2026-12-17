import FJ.SetTheory.PartitionPrinciple.Models.Full.Orbits

/-! Distinct copies need not all be live on one array. It suffices that
they can individually be made live below each condition. -/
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

variable [Columns M] {X : Table J K} (h : Supports p X)
  {side : Vertex (Above q) → Prop} {ok : D → I → Prop}
  (C : Choices J p M M side ok)

include C in
theorem candidates (yes : B.base.Dense (Witnessed X ok))
    (v : Vertex (Above q)) (e : side v) (c : B.Below) :
    B.many (fun x => k.named B (Z.items B.input h) x v) c.val := by
  obtain ⟨d,b,m,i,j,l,s⟩ := yes c.val c.property
  let D := C.get v e m.dia i j
  let t := Batch.atFace (m:=m) D
  have a : (X i).holds t :=
    (Marked.space J K).decide (bareBelow D.le)
      (Single.anchored (h.up D.copies.root) D.new) l
  have start : (Marked.restrict t (Marked.bare J K p)).bits.Extends d :=
    fun _ _ _ u => s _ _ _ u.2.2
  have live (n : M) : ∃ z : M, ∃ d' : Bits I K, c.val.Extends d' ∧
      (D.copies.perm (n,z) • t).bits.Extends d' := by
    obtain ⟨d',y,z,g⟩ := Copies.dense (t:=t) (D.copies.subgroup n) Capacity.large d start
    exact ⟨z,d',b.next y,g⟩
  let f := fun n => (n,Classical.choose (live n))
  refine ⟨fun n => D.copies.perm (f n) • i,?_,?_⟩
  · exact fun _ _ eq => (Prod.mk.inj (Copies.different (t:=t) D.copies D.new D.fresh eq)).1
  intro n
  obtain ⟨d',r,u⟩ := Classical.choose_spec (live n)
  let g := D.copies.perm (f n)
  have y := (sent g X t i).mpr a
  rw [h _ (D.copies.fixed _)] at y
  have g' := (J.moved g D.face i).mpr D.new
  have o := D.whole (f n)
  let S := Z.items B.input h
  obtain ⟨b',e',x,read,same⟩ := B.decidePath Z.paths (fun v => (k.stabilizers v).take)
    ⟨d',c.property.next r⟩ v Z.encoder k.order.slots
  have keep (w : B.Trial) (b : b'.val.Read w.val) :
      S.atD w v.root (g • i) := ⟨J.mono o g',
    Sees.up ⟨g • t,rfl,(u.next e').readBelow b,y⟩ o⟩
  let z : (S.view Z.pos).localAt x |>.atD v.root := ⟨_,keep x read⟩
  let id := ((k.routed B).code (S.labels Z.pos).display x).run z
  have name : k.named B S x v id (g • i) :=
    ⟨⟨z,(S.profile Z.pos x v z).mpr (D.profile (f n))⟩,rfl,rfl⟩
  exact ⟨_,id,r.next e',fun w b => k.keepName B S x v name w (keep w b) (same w b)⟩

def picks (colour : M → M) (x : B.Trial) (v : Vertex (Above q)) (m n : M) :=
  Basis.minimal k.codes colour
    (((k.routed B).code (Z.book B.input h).display x).used v) m n

def supplies (colour : M → M) (side : Vertex (Above q) → Prop) :=
  ∀ v, side v → ∀ (c : B.Below) m, ∃ d n i, c.val.Extends d ∧
    B.onAll d (fun x => k.named B (Z.items B.input h) x v n i ∧ k.picks B h colour x v m n)

include C in
theorem colourSupply [WideColumns M] (w : OrbitBound H M (Above q) I)
    (yes : B.base.Dense (Witnessed X ok)) : ∃ colour, k.supplies B h colour side := by
  let S := Z.items B.input h
  let Q (v : Subtype side) (x : B.Trial) := k.named B S x v.val
  obtain ⟨f,o⟩ := B.arrange k.codes Q
    (fun v u => k.uniqueName B S u v.val)
    (k.orbitBudget B S w side)
    (fun v => k.settleNames B S v.val (labelOpen (Z:=Z) B (h.up Z.over)))
    (fun v => k.candidates B h C yes v.val v.property)
  refine ⟨f,fun v e c m => ?_⟩
  obtain ⟨d,n,i,b,j⟩ := o ⟨v,e⟩ c m
  refine ⟨d,n,i,b,fun x r => ?_⟩
  obtain ⟨a,u,l⟩ := j x r
  refine ⟨a,u,?_⟩
  rintro y ⟨z,g⟩
  exact l y ⟨_,z,rfl,g⟩

end Rules
end
end DiagramForcing.Ground
