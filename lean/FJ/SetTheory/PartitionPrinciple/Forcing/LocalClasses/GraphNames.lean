import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.Assignment

/-! From a covariant formula on local classes to pairs of ground names.
A Cohen condition forces a fixed predicate if it holds in all generic
arrays through that condition. The truth lemma in the converse direction
will only be needed for this one predicate. -/
namespace LocalClasses
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open DiagramSelection DiagramForcing
noncomputable section

variable {D G M Ω : Type 1} [Order D] [Group G] [Action G D] [OrderedAction G D]

variable [Action G Ω]

variable {P W Z : Type 1} [Action G P]

/-- A name has a local meaning only at some placements. More than one
name may designate the same local element. -/
structure Names (A : Display G Ω D M) (W : Type 1) where
  send : G → W → W
  means : ∀ F r, W → (A.localAt F).atD r → Prop
  enough : ∀ F r x, ∃ w, means F r w x
  acts : ∀ g F r w x, means (g • F) (g • r) (send g w) ((A.act g F).atR x) ↔ means F r w x

/-- The alphabet P consists only of Cohen conditions below the given
one. The subgroup G fixes that starting condition. -/
structure Through (G Ω P : Type 1) [Group G] [Action G Ω] [Action G P] where
  has : Ω → P → Prop
  moves : ∀ (g : G) F p, has (g • F) (g • p) ↔ has F p

namespace Coding
variable (c : Coding G Ω D M) {S L : Display G Ω D M}
  (X : Names S W) (Y : Names L Z) (U : Through G Ω P)

def phi (F : Ω) (r : D) (w : W) (z : Z) :=
  ∃ x y, X.means F r w x ∧ Y.means F r z y ∧ c.graph S L F r x y

theorem phi_move (g : G) (F : Ω) (r : D) (w : W) (z : Z) :
    c.phi X Y (g • F) (g • r) (X.send g w) (Y.send g z) ↔ c.phi X Y F r w z := by
  constructor
  · rintro ⟨x,y,h,k,p⟩
    obtain ⟨u,rfl⟩ := (S.act g F).all r x
    obtain ⟨v,rfl⟩ := (L.act g F).all r y
    exact ⟨u,v,(X.acts ..).mp h,(Y.acts ..).mp k,(c.equivariance ..).mp p⟩
  rintro ⟨x,y,h,k,p⟩
  exact ⟨_,_,(X.acts ..).mpr h,(Y.acts ..).mpr k,(c.equivariance ..).mpr p⟩

def enter (p : P) (r : D) (w : W) (z : Z) :=
  ∀ F, U.has F p → c.phi X Y F r w z

theorem fixed (g : G) (p : P) (r : D) (w : W) (z : Z) :
    c.enter X Y U (g • p) (g • r) (X.send g w) (Y.send g z) ↔ c.enter X Y U p r w z := by
  constructor
  · exact fun h F k => (c.phi_move X Y g F r w z).mp (h _ ((U.moves g _ _).mpr k))
  intro h F k
  have l : U.has (Inv.inv g • F) p := (U.moves g _ _).mp (by rwa [undoAct])
  simpa only [undoAct] using (c.phi_move X Y g _ r w z).mpr (h _ l)

def Truth : Prop :=
  ∀ F r w z, c.phi X Y F r w z → ∃ p, U.has F p ∧ c.enter X Y U p r w z

end Coding
end
end LocalClasses
#print axioms LocalClasses.Coding.fixed
