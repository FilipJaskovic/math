import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.PlanProjection

/-! The only change of schedule is from the original binary
schedule to the diagram schedule in the first extension. The
new diagram tests use the languages on the old indices. -/
namespace CountableGround
open DiagramForcing LocalClasses
open LiftedProbe (Order)
open HorizontalSuffix (Thin)
noncomputable section
variable {D I κ P K : Type 1}

open ProductName SymmetricTree
variable [Order D] [Order P]

open DiagramStage.Construction.Setup Material.Evidence
open Tree Name
namespace Grid
variable {N : Type 1} (Z : Grid D (labels N) κ P K) (U : Tests P (· ≤ ·))
    (T : Shelf (Node D (labels N) κ)) (A : Dictionary) (B : Roster D N)
    {F : labels N → κ → Bool} {d : Cone D}

open Ground (Above FibreInventory)
variable (L₀ : Schedule D (· ≤ ·))
variable {q t : D} {W J J' : Type 1}

variable (E : Schedule K (grows Z.bit))

variable {Z T A B} {x y : Point D N κ} {j : labels N} {p : D} {k : K}

namespace Program
variable {s : Program Z T A B} {E L₀}

theorem next (a : s.Written E) (u : E.met (CountableGround.compatible Z.bit F))
    (r : s.Run L₀ F) : Next Z T A B L₀ F := by
  constructor
  · intro x y h m
    refine ⟨_,r.localEnd x y h m,?_⟩
    rintro t ⟨p,k,v,rfl⟩
    obtain ⟨H,C,b,w⟩ := r.localResult x y h m p k v (Jobs.questions (a.localTest x y h m) u p k)
    exact ⟨_,_,_,_,_,H,C,(s.pairs x y h m p k).old,b,w⟩
  intro j h
  refine ⟨_,r.parentEnd j h,?_⟩
  rintro q ⟨p,k,v,rfl⟩
  let b := s.fibres j h p k
  have l := r.parentResult j h p k v (Jobs.questions (a.parentTest j h) u p k)
  exact ⟨_,b.data,l,b.area,b.forward,b.backward,b.square⟩

variable (s : Program Z T A B) (E : Tests K (grows Z.bit))

def computed :=
  ∀ F, E.met (CountableGround.compatible Z.bit F) →
    ∃ L₁ : Tests D (· ≤ ·), s.Run L₁.toSchedule F

variable {s E U} {L : Tests D (· ≤ ·)}

theorem model (c : Small D) (u : T.Adequate Z.basis Z.mark)
    (h : Fixed Z U.toSchedule T A B L.toSchedule) (e : separates Z E.toSchedule)
    (m : s.Written E.toSchedule) (r : s.computed E) : wellFoundedExample := by
  apply obtainModel c u h e
  intro F a
  obtain ⟨L₁,w⟩ := r F a
  exact ⟨L₁,next m a w⟩

end Program
end Grid
end
end CountableGround

#print axioms CountableGround.Grid.Program.model
