import FJ.SetTheory.PartitionPrinciple.Models.Wide.RowTokens

/-! At a contraction take the first available ground record of a local
class. This is a partial reading. The common-record lemma proves
separation without assuming totality. -/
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

def firstRecord (F : I → K → Bool) (s : Above q) (a : R.Classes F s) (z : A × V × Bits V K) :=
  Rows.hasRecord (R:=R) Z.chart a z ∧
    ∀ w, Rows.hasRecord (R:=R) Z.chart a w → k.records.le z w

def reading (F : I → K → Bool) : PartialReading (R.family F Z.pos.cap) M where
  showsAt := fun {s} a m => ∃ z, k.firstRecord R F s a z ∧ Z.pack z = m
  same := by
    rintro s a b _ _ ⟨z,⟨h,j⟩,rfl⟩ ⟨w,⟨l,g⟩,rfl⟩
    constructor
    · rintro rfl
      exact congrArg Z.pack (k.records.antisymm (j w l) (g z h))
    intro t
    obtain rfl := Z.inj t
    obtain ⟨c,v,e⟩ := h
    obtain ⟨d,u,i⟩ := l
    exact v.symm.trans ((R.determines Z.chart F e i).trans u)

def renameClass (m : R.stock.Stable) (g : H) (x : B.Trial) :=
  Rows.byAction m (Z.pos.fix.fix g) (Z.pos.fix.moves B.input g x) g (Z.pos.fix.acts g)
    Z.pos.cap

theorem moveReading (m : R.stock.Stable) (g : H) (x : B.Trial)
    (a : (R.family x.val Z.pos.cap).atD s) n (h : (k.reading R x.val).showsAt a n) :
    (k.reading R (g • x).val).showsAt ((renameClass (Z:=Z) B R m g x).atR a) n := by
  obtain ⟨z,t,rfl⟩ := h
  refine ⟨z,?_,rfl⟩
  have o := Rows.options Z.natural m (Z.pos.fix.fix g)
    (Z.pos.fix.moves B.input g x) (Z.pos.fix.acts g s) a
  unfold firstRecord
  erw [o]
  exact t

theorem moveClass (m : R.stock.Stable) (g : H) (x : B.Trial)
    (l : liveAt R x.val r i) (u : liveAt R (g • x).val (g • r) (g • i)) :
    (renameClass (Z:=Z) B R m g x).atR (r:=r) (cls R l) = cls R u := by
  apply Quotient.sound
  change Same (g • x).val (g • r).val (send (Z.pos.fix.perm g) (R.row i)) (R.row (g • i))
  rw [R.row_fixed _ (Z.pos.fix.fix g),Z.pos.fix.index]
  exact Same.refl _ _ _

end Rules
end
end DiagramForcing.Ground
