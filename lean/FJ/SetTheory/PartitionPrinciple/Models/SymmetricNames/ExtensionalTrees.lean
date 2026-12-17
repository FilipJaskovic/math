import FJ.SetTheory.PartitionPrinciple.Forcing.Names.FiniteNames

/-! Well-founded trees whose branches have labels. PUnit.{2} gives
ordinary sets and condition labels give forcing names. Equal trees
may enumerate their children in different ways or repeat them. -/
namespace SymmetricTree
open DiagramSelection
noncomputable section

inductive Tree (C : Type 1) : Type 2
  | node (ι : Type 1) (atC : ι → C) (child : ι → Tree C)

namespace Tree
variable {C L M : Type 1}

/-- Mutual matching with equal labels. -/
def Eqv : Tree C → Tree C → Prop
  | .node _ e x, .node _ f y =>
    (∀ i, ∃ j, e i = f j ∧ Eqv (x i) (y j)) ∧ (∀ j, ∃ i, e i = f j ∧ Eqv (x i) (y j))
termination_by structural a _ => a

infix:50 " ≈ₜ " => Eqv

variable {x y z : Tree C} {ι α : Type 1} {e : ι → C} {f : α → C}
  {u : ι → Tree C} {v : α → Tree C}

theorem matching : node ι e u ≈ₜ node α f v ↔
    (∀ i, ∃ j, e i = f j ∧ u i ≈ₜ v j) ∧ (∀ j, ∃ i, e i = f j ∧ u i ≈ₜ v j) := by
  rw [Eqv]

@[refl] theorem Eqv.refl (x : Tree C) : x ≈ₜ x := by
  induction x with
  | node ι e a ih =>
    exact matching.mpr ⟨fun i => ⟨i,rfl,ih i⟩,fun i => ⟨i,rfl,ih i⟩⟩

@[symm] theorem Eqv.symm (h : x ≈ₜ y) : y ≈ₜ x := by
  induction x generalizing y with
  | node ι e a ih =>
    cases y with
    | node α f b =>
      obtain ⟨c,d⟩ := matching.mp h
      apply matching.mpr
      constructor
      · intro j
        obtain ⟨i,s,k⟩ := d j
        exact ⟨i,s.symm,ih i k⟩
      intro i
      obtain ⟨j,s,k⟩ := c i
      exact ⟨j,s.symm,ih i k⟩

theorem Eqv.trans (h : x ≈ₜ y) (k : y ≈ₜ z) : x ≈ₜ z := by
  induction x generalizing y z with
  | node ι e a ih =>
    cases y with
    | node α f b =>
      cases z with
      | node β g c =>
        obtain ⟨h₁,h₂⟩ := matching.mp h
        obtain ⟨k₁,k₂⟩ := matching.mp k
        apply matching.mpr
        constructor
        · intro i
          obtain ⟨j,l,u⟩ := h₁ i
          obtain ⟨r,m,v⟩ := k₁ j
          exact ⟨r,l.trans m,ih i u v⟩
        intro r
        obtain ⟨j,l,u⟩ := k₂ r
        obtain ⟨i,m,v⟩ := h₂ j
        exact ⟨i,m.trans l,ih i v u⟩

theorem same {a b : ι → Tree C} {g : ι → C} (h : ∀ i, a i ≈ₜ b i) :
    node ι g a ≈ₜ node ι g b :=
  matching.mpr ⟨fun i => ⟨i,rfl,h i⟩,fun i => ⟨i,rfl,h i⟩⟩

def map (s : C → L) : Tree C → Tree L
  | node ι f a => node ι (fun i => s (f i)) (fun i => (a i).map s)

theorem map_eq (s : C → L) (h : x ≈ₜ y) : x.map s ≈ₜ y.map s := by
  induction x generalizing y with
  | node ι e a ih =>
    cases y with
    | node α f b =>
      obtain ⟨c,d⟩ := matching.mp h
      apply matching.mpr
      constructor
      · intro i
        obtain ⟨j,t,u⟩ := c i
        exact ⟨j,congrArg s t,ih i u⟩
      intro j
      obtain ⟨i,t,u⟩ := d j
      exact ⟨i,congrArg s t,ih i u⟩


/-- Unordered and Kuratowski pairs with a fixed label at every
new branch. Use the unconditional label when assembling names. -/
def both (c : C) (x y : Tree C) := node DiagramForcing.Two (fun _ => c)
  (fun b => match b with | .hi => y | .lo => x)
def pair (c : C) (x y : Tree C) := both c (both c x x) (both c x y)

variable {a b : Tree C} {c : C}

theorem both_match (u : x ≈ₜ a) (v : y ≈ₜ b) : both c x y ≈ₜ both c a b := by
  apply same
  intro i
  cases i
  · exact u
  exact v

theorem pair_match (u : x ≈ₜ a) (v : y ≈ₜ b) : pair c x y ≈ₜ pair c a b :=
  both_match (both_match u u) (both_match u v)

theorem both_cases (h : both c x y ≈ₜ both c a b) :
    (x ≈ₜ a ∨ x ≈ₜ b) ∧ (y ≈ₜ a ∨ y ≈ₜ b) := by
  constructor
  · obtain ⟨j,_,k⟩ := (matching.mp h).1 .lo
    cases j
    · exact .inl k
    exact .inr k
  obtain ⟨j,_,k⟩ := (matching.mp h).1 .hi
  cases j
  · exact .inl k
  exact .inr k

theorem pair_left (h : pair c x y ≈ₜ pair c a b) : x ≈ₜ a := by
  rcases (both_cases h).1 with r|r <;> exact ((both_cases r.symm).1.elim id id).symm

theorem pair_options (h : pair c x y ≈ₜ pair c a b) : y ≈ₜ a ∨ y ≈ₜ b := by
  rcases (both_cases h).2 with r|r
  · exact .inl ((both_cases r).2.elim id id)
  exact (both_cases r).2

theorem pair_inj (h : pair c x y ≈ₜ pair c a b) : x ≈ₜ a ∧ y ≈ₜ b := by
  refine ⟨pair_left h,?_⟩
  rcases pair_options h with e|e
  · rcases pair_options h.symm with f|f
    · exact (e.trans (pair_left h).symm).trans f.symm
    exact f.symm
  exact e

theorem map_both (s : C → L) (c : C) (x y : Tree C) :
    (both c x y).map s = both (s c) (x.map s) (y.map s) := by
  unfold both
  rw [map]
  congr 1
  funext i
  cases i <;> rfl

theorem map_pair (s : C → L) (c : C) (x y : Tree C) :
    (pair c x y).map s = pair (s c) (x.map s) (y.map s) := by
  simp only [pair,map_both]

end Tree

abbrev Pure := Tree PUnit.{2}
abbrev Name (C : Type 1) := Tree (Option C)
end
end SymmetricTree

#print axioms SymmetricTree.Tree.Eqv.trans
#print axioms SymmetricTree.Tree.pair_inj
