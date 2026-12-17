import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.SupportedTrees

/-! The name is built from the two lists of forcing clauses. Its
hereditary symmetry is unconditional. Extract the four relations on its value
from the comparison of its five interpreted graphs. The verification of
those graphs after forcing uses the fixed index sets in Inventory. -/

namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable {M N κ : Type 1} [Index M] [Capacity M]


open SymmetricTree Tree
namespace Setup
variable {S : Setup M N} {C : Type 1} [Action (permutations N) C]

open ProductName Ground
namespace PreparedInput
variable {m : Membership S.ground κ} {c : Bits (labels N) κ}
  {d₀ : S.conditions} (e : PreparedInput m c d₀) (h : childrenOnly m)

variable (s : Arrays.Grounds (e.both.main.basis e.both.same).Below (Above e.both.q)
    (Table S.ground κ) (labels N))
  (w : Clauses (e.both.next.basis (a:=e.both.inMiddle) rfl).Below (Above e.both.t)
    (labels N) (labels N))
  (A : Dictionary) {d : Cone S.conditions} {F : labels N → κ → Bool}
include h in
theorem certificate_HS :
    symmetric M (N:=N) (((e.together h).terms s w).ordinary A) :=
  hereditary (S:=S) (ProductName.Comparison.hereditary _ A
    ((e.together h).terms_HS s w e.mainFix e.laterFix))

theorem certificate_value (seen : d.seen e.both.t)
    (ok : ((e.together h).terms s w).correct F d) :
    ∃ v : Values (κ → Prop) (Subtype (S.ground.has e.a.dia)),
      Name.val (on F d) (((e.together h).terms s w).ordinary A) ≈ₜ
      A.pure _ v.tuple ∧ v.holds ∧ v.X = ProductName.value F d m.X ∧
      v.E = fun x y => ∃ i, reads F i = x ∧ ProductName.value F d (m.E i) y := by
  let T := (e.together h).terms s w
  have l : ∃ r, d.seen r := ⟨_,seen⟩
  exact ⟨T.data F d,T.interpretation A F d,
    ok,
    table_eval l m.X,edges_eval e.both.firstRows l⟩

end PreparedInput
end Setup
end
end DiagramStage.Construction

open DiagramStage.Construction.Setup.PreparedInput
#print axioms certificate_HS
#print axioms certificate_value
