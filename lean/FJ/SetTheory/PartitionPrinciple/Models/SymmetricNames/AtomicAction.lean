import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.AtomicMatch

/-! Atomic values respect both the permutation action and
extensional equality of names. -/
namespace SymmetricTree
open DiagramForcing DiagramSelection LocalClasses
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open Tree
noncomputable section

variable {P C G ι α : Type 1} [Order P]

namespace Basis
variable (R : Basis P C) {a : ι → Option C} {b : α → Option C}
  {x : ι → Name C} {y : α → Name C} {w z : Name C}
  {p q r : P} {A : P → Prop} {e : ι → α → Value P}

variable {d : Cone P} {on : C → Prop}

variable [Group G] [Action G C] [Action G P] [OrderedAction G P]
  {β γ : Type 1} {a' : β → Option C} {b' : γ → Option C} {x' : β → Name C}
  {y' : γ → Name C} {e' : β → γ → Value P} {g : G} {w' z' : Name C}


theorem eq_move (mov : R.covariance G)
    (h : Name.move g w ≈ₜ w') (k : Name.move g z ≈ₜ z') :
    (R.eq w' z').holds (g • p) ↔ (R.eq w z).holds p := by
  induction w generalizing w' z z' p with
  | node ι a x ih =>
    cases w' with | node β a' x' =>
      cases z with | node α b y =>
        cases z' with | node γ b' y' =>
          have f := R.aligned mov h
          have l := R.aligned mov k
          rw [eq_def,eq_def]
          apply forbid_move
          intro t
          apply or_congr
          · exact R.fault_move f l (fun i _ u _ _ v _ => ih i u.2 v.2)
          exact R.fault_move l f (fun _ _ u i _ v _ => ih i v.2 u.2)

theorem mem_move (mov : R.covariance G)
    (h : Name.move g w ≈ₜ w') (k : Name.move g z ≈ₜ z') :
    (R.mem w' z').holds (g • p) ↔ (R.mem w z).holds p := by
  cases z with | node α b y =>
    cases z' with | node γ b' y' =>
      have f := R.aligned mov k
      rw [mem_def,mem_def,DenseHere.move]
      have u : (fun q => R.find b' (fun j => R.eq w' (y' j)) (g • q)) =
          R.find b (fun i => R.eq w (y i)) :=
        funext fun _ => propext (R.find_move f (fun _ _ e _ => R.eq_move mov h e.2))
      rw [u]

theorem congr_mem (mov : R.covariance G) (h : w ≈ₜ w') (k : z ≈ₜ z') :
    R.mem w z = R.mem w' z' := by
  apply Value.ext
  intro p
  have e := R.mem_move (g:=(1:G)) (w:=w) (z:=z) (w':=w') (z':=z') (p:=p) mov
    (by rwa [Name.move_one]) (by rwa [Name.move_one])
  rw [Action.ident] at e
  exact e.symm

end Basis
end
end SymmetricTree
#print axioms SymmetricTree.Basis.eq_move
#print axioms SymmetricTree.Basis.mem_move
