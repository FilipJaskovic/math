import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.TermSupport
import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.WorldSeparation
import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.PairingGround

/-! The existential step transports a possible witness using
the symmetry and conversely its inverse. Hence the guards for
a formula can be chosen independently of all such witnesses. -/

namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable {M N κ : Type 1} [Capacity M]


open SymmetricTree Tree
namespace Setup
variable {C : Type 1} [Action (permutations N) C]

open ProductName SymmetricTree.Name
namespace Families

open SymmetricTree.Shelf (Old Expr Ask push)
variable {n : Nat}

variable {P : Type 1} [Order P] [Action (permutations N) P] [OrderedAction (permutations N) P]
    {R : SymmetricTree.Basis P C}

def invariant (R : SymmetricTree.Basis P C) (f : Ask (scope M N C) n)
    (g : permutations N) :=
  ∀ v w, related g v w → ∀ p, f.force R w (g • p) ↔ f.force R v p

theorem formulaGuards (m : R.covariance (permutations N))
    (f : Ask (scope M N C) n) : guards M (invariant R f) := by
  induction f with
  | mem x y =>
    exact guardBoth (termGuards x) (termGuards y) fun _ a b v w k _ =>
      R.mem_move m (a v w k) (b v w k)
  | eq x y =>
    exact guardBoth (termGuards x) (termGuards y) fun _ a b v w k _ =>
      R.eq_move m (a v w k) (b v w k)
  | both _ _ u v =>
    exact guardBoth u v fun _ a b _ _ k _ => and_congr (a _ _ k _) (b _ _ k _)
  | neg _ h =>
    obtain ⟨U,p,a⟩ := h
    exact ⟨U,p,fun g t v w c _ => SymmetricTree.Basis.forbid_move
      (g:=g) (a g t v w c)⟩
  | ex _ h =>
    obtain ⟨U,p,a⟩ := h
    refine ⟨U,p,?_⟩
    intro g t v w c r
    constructor
    · rintro ⟨y,b⟩
      let x : (scope M N C).Old := ⟨move (Inv.inv g) y.val,translated _ y.property⟩
      have eq : move g x.val ≈ₜ y.val := by dsimp only [x]; rw [move_undo]
      exact ⟨x,(a g t _ _ (more (x:=x) (y:=y) c eq) r).mp b⟩
    rintro ⟨x,b⟩
    let y : (scope M N C).Old := ⟨move g x.val,translated _ x.property⟩
    exact ⟨y,(a g t _ _ (more (x:=x) (y:=y) c (Eqv.refl _)) r).mpr b⟩

theorem selects (m : R.covariance (permutations N))
    {l : P → C} (k : ∀ (g : permutations N) p, l (g • p) = g • l p) :
    (scope M N C).Selections R l := by
  intro ι s x h f
  obtain ⟨U,p,a⟩ := fixed_of h
  obtain ⟨V,q,b⟩ := formulaGuards m f
  constructor
  · refine ⟨_,p.either q,?_⟩
    intro g t
    apply Shelf.cut_moves m k (a g (fun i r => t i (.inl r)))
    intro i j v
    exact b g (fun i r => t i (.inr r)) _ _ (fun _ => v)
  exact fun r => h.2 r.val.1

theorem closure [Index M] (S : Setup M N) (κ : Type 1) :
    (scope M N (S.Forcing κ)).Closed (atoms S.ground κ) mark :=
  ⟨merges _ _ _,bounded S κ,selects atoms_move (fun _ _ => rfl)⟩
end Families
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Families

#print axioms closure
