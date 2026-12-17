import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.StockSupports

/-! Power sets over a stock supported by lists of diagrams. -/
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

variable [Order P] [Action G P] [OrderedAction G P] {R : Basis P C} {mark : P → C}
  {s : ι → Option C} {x : ι → Name C} (mv : R.covariance G)
  (mk : ∀ (g : G) p, mark (g • p) = g • mark p)

def traces (J : Ground D I G) (R : Basis P C) (x : ι → Name C) (e : ι → P → Prop) :=
  ∃ u : Name C, (stock J C).old u ∧ e = Shelf.trace (R) x u

def sectionOf (J : Ground D I G) (R : Basis P C) (mark : P → C) (s : ι → Option C) (x : ι → Name C)
    (w : Subtype (traces J R x)) : Name C :=
  Shelf.cut (R) mark s x w.val

include mv mk

theorem symmetricCut (h : (stock J C).old (node ι s x)) (w : Subtype (traces J R x)) :
    (stock J C).old (sectionOf J R mark s x w) := by
  rcases w with ⟨_,z,k,rfl⟩
  obtain ⟨U,a⟩ := fixed_of h
  obtain ⟨V,b⟩ := fixed_of k
  constructor
  · refine ⟨U ++ V,?_⟩
    intro g l
    exact Shelf.trace_moves mv mk
      (a g (fun i t => l i (List.mem_append.mpr (.inl t)))) (b g (fun i t => l i (List.mem_append.mpr (.inr t))))
  exact fun j => h.2 j.val.1

theorem bounded :
    (stock J C).Bounded (R) mark := by
  intro ι s x h
  let z := sectionOf J R mark s x
  refine ⟨Subtype (traces J R x),Subtype.val,?_,fun u k => ⟨⟨_,u,k,rfl⟩,rfl⟩⟩
  change (stock J C).old (Name.all z)
  obtain ⟨U,a⟩ := fixed_of h
  refine ⟨⟨U,?_⟩,symmetricCut mv mk h⟩
  intro g l
  apply matching.mpr
  constructor
  · rintro ⟨_,v,k,rfl⟩
    exact ⟨⟨_,move g v,translated g k,rfl⟩,rfl,
      Shelf.trace_moves mv mk (a g l) (Eqv.refl _)⟩
  rintro ⟨_,v,k,rfl⟩
  exact ⟨⟨_,move (Inv.inv g) v,translated _ k,rfl⟩,rfl,
    Shelf.trace_moves mv mk (a g l) (by rw [move_undo])⟩

end Stock
end
end SymmetricTree
#print axioms SymmetricTree.Stock.bounded
