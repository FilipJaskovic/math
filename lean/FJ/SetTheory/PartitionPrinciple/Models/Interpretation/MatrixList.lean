import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.WorldZF

/-! The version for finite fragments. Record the requested
Collection and Replacement matrices *before* choosing a model.
All their parameters still range over the entire resulting model. -/
namespace Material
open Language SymmetricTree.Shelf
variable {V Γ : Type 2} [Language V] {n : Nat}

/-- A formula of pure set theory. Index 0 is the variable
introduced by the innermost quantifier. -/
inductive Matrix : Nat → Type 1 where
  | mem {n : Nat} : Fin n → Fin n → Matrix n
  | eq {n : Nat} : Fin n → Fin n → Matrix n
  | both {n : Nat} : Matrix n → Matrix n → Matrix n
  | neg {n : Nat} : Matrix n → Matrix n
  | ex {n : Nat} : Matrix (n+1) → Matrix n

namespace Matrix
def eval : {n : Nat} → Matrix n → (Fin n → V) → Prop
  | _,mem i j,v => v i ∈ v j
  | _,eq i j,v => v i = v j
  | _,both f g,v => eval f v ∧ eval g v
  | _,neg f,v => ¬eval f v
  | _,ex f,v => ∃ a, eval f (push v a)

theorem definable (f : Matrix n) {ρ : Vars V Γ} {v : Γ → Fin n → V}
    (h : ∀ i, Term ρ (fun z => v z i)) : Formula ρ (fun z => f.eval (v z)) := by
  induction f generalizing Γ with
  | mem i j => exact .mem (h i) (h j)
  | eq i j => exact .eq (h i) (h j)
  | both f g a b => exact .and (a h) (b h)
  | neg f a => exact .neg (a h)
  | ex f a =>
    simp only [eval]
    apply Formula.ex
    apply a (ρ:=bind ρ) (v:=fun z => push (v z.1) z.2)
    intro i
    cases i using Fin.cases with
    | zero => exact .last
    | succ i =>
      simp only [push,Fin.cases_succ]
      exact (h i).prev
end Matrix

structure Task where
  arity : Nat
  matrix : Matrix (arity+2)

namespace Task

def instanceOf (f : Task) (v : Fin f.arity → V) (x y : V) :=
  f.matrix.eval (push (push v x) y)

theorem definable (f : Task) (v : Fin f.arity → V) : Binary (f.instanceOf v) := by
  unfold Binary instanceOf
  apply Matrix.definable
  intro i
  cases i using Fin.cases with
  | zero => exact .last
  | succ i =>
    simp only [push,Fin.cases_succ]
    cases i using Fin.cases with
    | zero => exact Term.start.prev
    | succ i =>
      simp only [Fin.cases_succ]
      exact .param _


def collection (f : Task) (V : Type 2) [Language V] :=
  ∀ (v : Fin f.arity → V) (a : V), ∃ b : V,
    ∀ u, u ∈ a → (∃ w, f.instanceOf v u w) → ∃ w, w ∈ b ∧ f.instanceOf v u w

def replacement (f : Task) (V : Type 2) [Language V] :=
  ∀ (v : Fin f.arity → V) (a : V),
    (∀ z, z ∈ a → ∀ r t, f.instanceOf v z r → f.instanceOf v z t → r = t) →
      ∃ b : V, ∀ t, t ∈ b ↔ ∃ z, z ∈ a ∧ f.instanceOf v z t

theorem replace {f : Task} (s : Separates V) (k : f.collection V) : f.replacement V := by
  intro v x h
  obtain ⟨b,c⟩ := k v x
  obtain ⟨y,j⟩ := s (rangeFormula (f.definable v) x) b
  refine ⟨y,fun w => (j w).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨z,a,u⟩
  obtain ⟨r,l,t⟩ := c z a ⟨w,u⟩
  exact h z a r w t u ▸ l

end Task

/-- All of Separation, but only the finitely many requested instances
of the rank-unbounded schemes. -/
structure Fragment (L : List Task) (V : Type 2) [Language V] : Prop where
  ext : ∀ {a b : V}, (∀ z, z ∈ a ↔ z ∈ b) → a = b
  empty : ∃ e : V, ∀ x, x ∉ e
  pair : ∀ x y : V, ∃ w : V, ∀ z, z ∈ w ↔ z = x ∨ z = y
  union : Unions V
  power : Powers V
  infinity : Infinity V
  foundation : Foundation V
  separation : Separates V
  collection : ∀ f ∈ L, f.collection V
  replacement : ∀ f ∈ L, f.replacement V
end Material

#print axioms Material.Task.replace
