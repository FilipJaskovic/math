import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.GroundCertificate
import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.ReadMembership

/-! Feed any two ordinary product names into the construction.
The visible certificate is itself interpreted by one ordinary name.
The last implication, to be applied inside the symmetric model, uses
the order on just the old list, separately from the denser tests. -/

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

open SymmetricTree.Name ProductName
namespace Atomic
variable (A : Dictionary) (X E : S.Point κ) {F : labels N → κ → Bool} {d : Cone S.conditions}


open Ground Assemble

variable {c : Bits (labels N) κ} {d₀ : S.conditions}
  (e : PreparedInput (Setup.Atomic.tables A X E) c d₀)
  (s : Arrays.Grounds (e.both.main.basis e.both.same).Below (Above e.both.q)
    (Table S.ground κ) (labels N))
  (w : Clauses (e.both.next.basis (a:=e.both.inMiddle) rfl).Below (Above e.both.t)
    (labels N) (labels N))

def output := ((e.together (child_sort A X E)).terms s w).ordinary A

theorem output_HS :
    symmetric M (N:=N) (output A X E e s w) :=
  e.certificate_HS (child_sort A X E) s w A

def certificate (U : Type 1) (F : labels N → κ → Bool) (d : Cone S.conditions) (o : Pure) :=
  ∃ v : Values (κ → Prop) U, o ≈ₜ A.pure _ v.tuple ∧ v.holds ∧
    v.X = subset A X F d ∧ v.E = rows A E F d

theorem output_value (seen : d.seen e.both.t)
    (r : (atoms S.ground κ).realized (marked F d) (on F d)) (g : met A X E F d)
    (ok : ((e.together (child_sort A X E)).terms s w).correct F d) :
    certificate A X E (Subtype (S.ground.has e.a.dia)) F d
      (val (on F d) (output A X E e s w)) := by
  obtain ⟨v,k,t,h,l⟩ := e.certificate_value (child_sort A X E) s w A seen ok
  exact ⟨v,k,t,h.trans (domain A X E r ⟨_,seen⟩ g),l.trans (relation A X E r ⟨_,seen⟩ g)⟩

omit [Capacity M] in
theorem consequence {U : Type 1} (pick : Test.Pick U) {o : Pure}
    (h : certificate A X E U F d o) :
    ∃ j, Injects (image (subset A X F d) (rows A E F d)) (subset A X F d) j := by
  obtain ⟨v,_,p,i,j⟩ := h
  rw [← i, ← j]
  exact v.finish pick p

end Atomic
end Setup
end
end DiagramStage.Construction


namespace DiagramStage.Construction.Ordinals
open DiagramForcing Ground Setup Setup.Atomic SymmetricTree
noncomputable section
theorem prepareNames (A : Dictionary) (X E : S.Point RowLength)
    (h : symmetric CodeSize (N:=Labels) X) (k : symmetric CodeSize (N:=Labels) E)
    (c : Bits (labels Labels) RowLength) (d : S.conditions) :
    ∃ e : PreparedInput (Setup.Atomic.tables A X E) c d,
      d ≤ e.both.t ∧ c.Extends e.both.b.bits ∧
      Nonempty (Rules e.both.main) ∧ Nonempty (Rules e.both.next) ∧
      ∀ s w, symmetric CodeSize (N:=Labels) (output A X E e s w) := by
  obtain ⟨e,u,v,_,r,t⟩ := beginAt (has_support A X E h k) (child_sort A X E) c d
  exact ⟨e,u,v,r,t,output_HS A X E e⟩
end
end DiagramStage.Construction.Ordinals

open DiagramStage.Construction
#print axioms Ordinals.prepareNames
#print axioms Setup.Atomic.output_value
#print axioms Setup.Atomic.consequence
