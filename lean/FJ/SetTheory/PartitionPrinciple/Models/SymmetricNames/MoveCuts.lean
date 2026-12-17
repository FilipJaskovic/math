import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.WorldPower

/-! Equivariance on the original branch and condition lists.
No bijection between the lists of two equivalent tree
presentations is required. -/
namespace SymmetricTree
open Tree Name
noncomputable section
variable {C : Type 1}
namespace Shelf
variable {S : Shelf C} {on : C → Prop}

open DiagramForcing LocalClasses
open LiftedProbe (Order)
variable {P ι α : Type 1} [Order P] {R : Basis P C} {d : Cone P} {m : P → C}
  {s : ι → Option C} {x : ι → Name C} {t : α → Option C} {y : α → Name C}

open DiagramSelection
variable {G : Type 1} [Group G] [Action G C] [Action G P] [OrderedAction G P]
  {g : G} (mv : R.covariance G)
  (mk : ∀ (g : G) p, m (g • p) = g • m p)

include mv mk

omit [OrderedAction G P] in
theorem cut_moves {U : ι → P → Prop} {V : α → P → Prop}
    (h : move g (node ι s x) ≈ₜ node α t y)
    (f : ∀ i j, move g (x i) ≈ₜ y j → ∀ p, V j (g • p) ↔ U i p) :
    move g (cut R m s x U) ≈ₜ cut R m t y V := by
  have a := R.aligned mv h
  apply matching.mpr
  constructor
  · rintro ⟨⟨i,p⟩,l,u⟩
    obtain ⟨j,v⟩ := a.1 i
    refine ⟨⟨(j,g • p),(a.2.2 i j v p).mpr l,(f i j v.2 p).mpr u⟩,?_,v.2⟩
    exact congrArg some (mk g p).symm
  rintro ⟨⟨j,p⟩,l,u⟩
  obtain ⟨i,v⟩ := a.2.1 j
  let q := Inv.inv g • p
  have e : g • q = p := undoAct g p
  refine ⟨⟨(i,q),(a.2.2 i j v q).mp (e.symm ▸ l),(f i j v.2 q).mp (e.symm ▸ u)⟩,?_,v.2⟩
  exact congrArg some ((mk g q).symm.trans (congrArg m e))

theorem trace_moves {v w : Name C} (h : move g (node ι s x) ≈ₜ node α t y)
    (k : move g v ≈ₜ w) :
    move g (cut R m s x (trace R x v)) ≈ₜ cut R m t y (trace R y w) :=
  cut_moves mv mk h (fun _ _ z _ => R.mem_move mv z k)

end Shelf
end
end SymmetricTree

#print axioms SymmetricTree.Shelf.trace_moves
