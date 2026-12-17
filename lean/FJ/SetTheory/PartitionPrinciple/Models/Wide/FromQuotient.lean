import FJ.SetTheory.PartitionPrinciple.Models.Wide.FixedTarget

/-! Partial readings give the two injections out of the quotient. Every
canonical row can receive an edge densely. The domains and equality
relations are stated directly on the source labels. -/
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

variable (R : Rows J K q)
  {r s t : Above q} {i j : I} {F : I → K → Bool}

variable (S : Single J q H B.Trial)

theorem toLabelValid (t : Atlas.Constant (S.labels Z.pos).names)
    (stable : R.stock.Stable)
    (enough : ∀ x : B.Trial, ∀ r i, ∀ h : liveAt R x.val r i,
      S.Pool M x ((R.family x.val Z.pos.cap).support (r:=r) (cls R h))) :
    B.Valid (fun x => atRows R x.val) S.atD (k.toLabel B R S) where
  moves := by
    rintro g x r i j ⟨l,b,rfl,v⟩
    have l' : liveAt R (g • x).val (g • r) (g • i) :=
      ((Single.subset Z.pos.fix B.input R.fixed).push g x r i).mpr l
    let T := S.view Z.pos
    let c := k.routed B
    have h := PartialReading.translate _ _ _ _ _ (renameClass (Z:=Z) B R stable g x)
      (T.act g x) (c.move g x) _ _ (k.moveReading B R stable g x) (c.keep T g) v
    erw [moveClass (Z:=Z) B R stable g x l l'] at h
    exact ⟨l',_,rfl,h⟩
  names := by
    rintro x r i j ⟨l,b,rfl,_⟩
    exact ⟨l,b.property⟩
  compare := by
    rintro x r s i j i' j' t ⟨l,b,rfl,y⟩ ⟨l',b',rfl,y'⟩ h h'
    have e := PartialReading.sameEdge _ _ _ _ _
      (PartialReading.extend _ _ _ _ _ h y) (PartialReading.extend _ _ _ _ _ h' y')
    exact ⟨fun z => congrArg Subtype.val (e.mp (Quotient.sound z)),
      fun z => Quotient.exact (e.mpr (Subtype.ext z))⟩
  dense := by
    intro c r i
    by_cases a : ∃ x : B.Trial, c.val.Read x.val ∧ liveAt R x.val r i
    · obtain ⟨x,y,l⟩ := a
      obtain ⟨d,u,g⟩ := labelOpen (Z:=Z) B R.fixed r i x l
      obtain ⟨d',p,o,_⟩ := Bits.addTo y u
      obtain ⟨b,t',h'⟩ := k.toLabelOpen B R S t enough ⟨d',c.property.next p⟩
        (r:=r) (i:=i) (fun x h => g x (o.readBelow h))
      exact ⟨b,p.next t',.inl h'⟩
    exact ⟨c.val,Bits.Extends.self _,.inr (fun x h l => a ⟨x,h,l⟩)⟩

theorem toParents (s : R.stock.Stable)
    (h : Avoids p R.domain Z.far B.base) :
    B.Valid (fun x => atRows R x.val) (fun _ => inParents Z)
      (k.toLabel B R (Z.parents.singles Z.pos.fix)) := by
  apply k.toLabelValid B R (Z.parents.singles Z.pos.fix) (fun _ _ => rfl) s
  intro x r i a
  apply Z.spread.horizontal Z.pos.fix
  apply flat R a
  apply Z.low
  rintro ⟨m,j,y,l,u⟩
  exact h _ (Z.above₂ _ _ y) (fun b g =>
    (x.reads _ _ _ b).symm.trans (l _ _ _ g)) ⟨j,y,u⟩

theorem toBoth (s : R.stock.Stable) :
    B.Valid (fun x => atRows R x.val) (fun _ r i => inParents Z r i ∨ inOuter Z r i)
      (k.toLabel B R ((Z.parents.singles Z.pos.fix).either (Z.window.outside Z.pos.fix))) :=
  k.toLabelValid B R _ (fun _ _ => rfl) s (fun x _ _ _ => Z.spread.both Z.pos.fix x _ trivial)

end Rules
end
end DiagramForcing.Ground
