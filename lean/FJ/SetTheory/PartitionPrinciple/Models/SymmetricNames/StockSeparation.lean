import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.StockSupports

/-! Finite lists of supports for the old predicates in Separation. -/
namespace SymmetricTree
open Tree Name DiagramForcing LocalClasses DiagramSelection
open LiftedProbe (Order)
noncomputable section
namespace Stock
variable {D I G C P ι α : Type 1} [Order D] [Group G] [Action G D]
  [OrderedAction G D] [Action G I] [Action G C]
  {J : Ground D I G} {x y : Name C}
open Shelf (Old Expr Ask push)
variable {n : Nat}
variable [Order P] [Action G P] [OrderedAction G P]
    {R : SymmetricTree.Basis P C}

def invariant (R : SymmetricTree.Basis P C) (f : Ask (stock J C) n)
    (g : G) :=
  ∀ v w, related g v w → ∀ p, f.force R w (g • p) ↔ f.force R v p

theorem formulaGuards (m : R.covariance G)
    (f : Ask (stock J C) n) : guards J (invariant R f) := by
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
    obtain ⟨U,a⟩ := h
    exact ⟨U,fun g t v w c _ => SymmetricTree.Basis.forbid_move
      (g:=g) (a g t v w c)⟩
  | ex _ h =>
    obtain ⟨U,a⟩ := h
    refine ⟨U,?_⟩
    intro g t v w c r
    constructor
    · rintro ⟨y,b⟩
      let x : (stock J C).Old := ⟨move (Inv.inv g) y.val,translated _ y.property⟩
      have eq : move g x.val ≈ₜ y.val := by dsimp only [x]; rw [move_undo]
      exact ⟨x,(a g t _ _ (more (x:=x) (y:=y) c eq) r).mp b⟩
    rintro ⟨x,b⟩
    let y : (stock J C).Old := ⟨move g x.val,translated _ x.property⟩
    exact ⟨y,(a g t _ _ (more (x:=x) (y:=y) c (Eqv.refl _)) r).mpr b⟩

theorem selects (m : R.covariance G)
    {l : P → C} (k : ∀ (g : G) p, l (g • p) = g • l p) :
    (stock J C).Selections R l := by
  intro ι s x h f
  obtain ⟨U,a⟩ := fixed_of h
  obtain ⟨V,b⟩ := formulaGuards m f
  constructor
  · refine ⟨U ++ V,?_⟩
    intro g t
    apply Shelf.cut_moves m k (a g (fun i r => t i (List.mem_append.mpr (.inl r))))
    intro i j v
    exact b g (fun i r => t i (List.mem_append.mpr (.inr r))) _ _ (fun _ => v)
  exact fun r => h.2 r.val.1


end Stock
end
end SymmetricTree
#print axioms SymmetricTree.Stock.selects
