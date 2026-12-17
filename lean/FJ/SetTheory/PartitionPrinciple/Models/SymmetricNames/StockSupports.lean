import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.WorldZF

/-! Use finite lists of diagram supports even when the group and
condition set themselves have been restricted. -/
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

def stock (J : Ground D I G) (C : Type 1) [Action G C] : Shelf C where
  old := HS (G:=G) J.Fix
  below h := h.2
  fork := HS_both _

def guards (J : Ground D I G) (f : G → Prop) :=
  ∃ s : List D, ∀ g, (∀ r ∈ s, J.Fix r g) → f g

theorem guardBoth {X Y Z : G → Prop}
    (a : guards J X) (b : guards J Y) (h : ∀ g, X g → Y g → Z g) : guards J Z := by
  obtain ⟨s,u⟩ := a
  obtain ⟨t,v⟩ := b
  exact ⟨s ++ t,fun g k => h g (u g (fun i r => k i (List.mem_append.mpr (.inl r))))
    (v g (fun i r => k i (List.mem_append.mpr (.inr r))))⟩

theorem fixed_of (h : (stock J C).old x) :
    guards J (fun g => move g x ≈ₜ x) := supported J.Fix h

theorem transport (g : G) (s : Supported (G:=G) J.Fix x) :
    Supported (G:=G) J.Fix (move g x) := by
  obtain ⟨t,a⟩ := s
  refine ⟨t.map (g • ·),?_⟩
  intro l h
  rw [← move_mul]
  apply move_by _ _
  apply a
  intro r b i u
  rw [Action.compose,Action.compose,
    h _ (List.mem_map.mpr ⟨r,b,rfl⟩) _ ((J.moved g r i).mpr u),cancelAct]

theorem translated (g : G) (h : (stock J C).old x) : (stock J C).old (move g x) := by
  induction x with
  | node ι a u ih =>
    exact ⟨transport (J:=J) g (fixed_of h),fun i => ih i (h.2 i)⟩

def related (g : G)
    (v w : Fin n → (stock J C).Old) :=
  ∀ i, move g (v i).val ≈ₜ (w i).val

theorem more {g : G} {v w : Fin n → (stock J C).Old}
    (h : related g v w) {x y : (stock J C).Old}
    (e : move g x.val ≈ₜ y.val) :
    related g (push v x) (push w y) := by
  intro i
  cases i using Fin.cases with
  | zero => exact e
  | succ i => simpa only [push,Fin.cases_succ] using h i

def accepts (a : Expr (stock J C) n) (g : G) :=
  ∀ v w, related g v w → move g (a.name v).val ≈ₜ (a.name w).val

theorem termGuards (a : Expr (stock J C) n) : guards J (accepts a) := by
  induction a with
  | lit u =>
    obtain ⟨V,k⟩ := fixed_of u.property
    exact ⟨V,fun g h _ _ _ => k g h⟩
  | var i => exact ⟨[],fun _ _ _ _ k => k i⟩
  | tuple x y a b =>
    apply guardBoth a b
    intro g j k v w h
    change move g (Tree.pair none (x.name v).val (y.name v).val) ≈ₜ
      Tree.pair none (x.name w).val (y.name w).val
    rw [move_pair]
    exact pair_match (j v w h) (k v w h)


end Stock
end
end SymmetricTree
#print axioms SymmetricTree.Stock.termGuards
#print axioms SymmetricTree.Stock.translated
