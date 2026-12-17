import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.StockPower
import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.StockSeparation

/-! List supports give all ground closure requirements. The last
statement applies them to the actual marked basis. -/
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
variable [Order P]

def turn (x : (stock J C).Old) (g : G) : (stock J C).Old :=
  ⟨move g x.val,translated g x.property⟩

theorem circulate (x : ι → (stock J C).Old) :
    (stock J C).old
      (Name.all (fun j : ι × G => (turn (x j.1) j.2).val)) := by
  constructor
  · refine ⟨[],?_⟩
    intro g _
    apply matching.mpr
    constructor
    · rintro ⟨i,l⟩
      refine ⟨(i,g*l),rfl,?_⟩
      change move g (move l (x i).val) ≈ₜ move (g*l) (x i).val
      rw [move_mul]
    rintro ⟨i,l⟩
    refine ⟨(i,Inv.inv g * l),rfl,?_⟩
    change move g (move (Inv.inv g * l) (x i).val) ≈ₜ move l (x i).val
    rw [move_mul,move_undo]
  exact fun j => (turn (x j.1) j.2).property

omit [Order P] in
/-- Bound one set-sized family of witness requests by adding the
translates of one choice for each successful request. -/
theorem witnessList (admit : ι → P → (stock J C).Old → Prop) :
    ∃ (K : Type 1) (u : K → (stock J C).Old),
      (stock J C).old (Name.all (fun j => (u j).val)) ∧
      ∀ i p, (∃ y, admit i p y) → ∃ j, admit i p (u j) := by
  let test (i : ι × P) := admit i.1 i.2
  let U := {i : ι × P // ∃ v, test i v}
  let y : U → (stock J C).Old := fun j => Classical.choose j.property
  refine ⟨U × G,fun j => turn (y j.1) j.2,circulate y,?_⟩
  intro i t l
  let j : U := ⟨(i,t),l⟩
  have b : turn (y j) 1 = y j := Subtype.ext (move_one _)
  refine ⟨(j,1),?_⟩
  change test j.val (turn (y j) 1)
  rw [b]
  exact Classical.choose_spec j.property

theorem supplies (R : SymmetricTree.Basis P C) :
    (stock J C).Supply R := by
  intro ι s x h f
  exact witnessList (fun i p v =>
    f.force R (Shelf.twoArgs ⟨x i,(stock J C).below h i⟩ v) p)

theorem grand : (stock J C).Grand := by
  intro ι s x h
  let U := (i : ι) × Shelf.branches (x i)
  let y : U → (stock J C).Old := fun j =>
    ⟨_,Shelf.desc ((stock J C).below h j.1) j.2⟩
  refine ⟨U × G,fun j => turn (y j.1) j.2,circulate y,?_⟩
  exact fun i k => ⟨(⟨i,k⟩,1),move_one _⟩

theorem merges : (stock J C).Merges := by
  intro ι α s x t y h k
  obtain ⟨u,a⟩ := fixed_of h
  obtain ⟨v,b⟩ := fixed_of k
  constructor
  · refine ⟨u ++ v,?_⟩
    intro g l
    exact Shelf.join_moves (a g (fun i r => l i (List.mem_append.mpr (.inl r))))
      (b g (fun i r => l i (List.mem_append.mpr (.inr r))))
  rintro (i|j)
  · exact h.2 i
  exact k.2 j

open ProductName
theorem adequate (J : Ground D I G) (κ : Type 1) :
    (stock J (Node D I κ)).Adequate (atoms J κ) mark :=
  ⟨⟨merges,bounded atoms_move (fun _ _ => rfl),selects atoms_move (fun _ _ => rfl)⟩,
    grand,supplies _,HS_constant _ _⟩

end Stock
end
end SymmetricTree
#print axioms SymmetricTree.Stock.adequate
