import Init

/-!
The comparison language for the two countable models. E is the only
relation on the domain. Every ordered pair and graph below is internal.
A formula with n free variables uses indices 0 through n − 1.
-/
namespace ChoiceProofs

abbrev Relation := Nat → Nat → Prop

inductive Formula : Nat → Type where
  | mem {n} : Fin n → Fin n → Formula n
  | eq {n} : Fin n → Fin n → Formula n
  | and {n} : Formula n → Formula n → Formula n
  | neg {n} : Formula n → Formula n
  | ex {n} : Formula (n + 1) → Formula n

variable (E : Relation)

def extend {n : Nat} (v : Fin n → Nat) (x : Nat) : Fin (n+1) → Nat := Fin.cases x v

def holds : {n : Nat} → Formula n → (Fin n → Nat) → Prop
  | _, .mem i j, v => E (v i) (v j)
  | _, .eq i j, v => v i = v j
  | _, .and p q, v => holds p v ∧ holds q v
  | _, .neg p, v => ¬holds p v
  | _, .ex p, v => ∃ x, holds p (extend v x)

def unordered (z x y : Nat) := ∀ t, E t z ↔ t = x ∨ t = y

def ordered (z x y : Nat) :=
  ∀ t, E t z ↔ unordered E t x x ∨ unordered E t x y

def edge (f x y : Nat) := ∃ z, E z f ∧ ordered E z x y

def maps (f A B : Nat) :=
  (∀ z, E z f → ∃ x y, E x A ∧ E y B ∧ ordered E z x y) ∧
  (∀ x, E x A → ∃ y, edge E f x y) ∧
  ∀ x y z, edge E f x y → edge E f x z → y = z

structure wellorders (l W : Nat) : Prop where
  graph : ∀ z, E z l → ∃ x y, E x W ∧ E y W ∧ ordered E z x y
  total : ∀ x y, E x W → E y W → edge E l x y ∨ edge E l y x
  antisymm : ∀ x y, E x W → E y W → edge E l x y → edge E l y x → x = y
  trans : ∀ x y z, edge E l x y → edge E l y z → edge E l x z
  least : ∀ U, (∀ x, E x U → E x W) → (∃ x, E x U) →
    ∃ x, E x U ∧ ∀ y, E y U → edge E l x y

/-- The index is wellordered. The sets in the family can be arbitrary. -/
def ACWO : Prop := ∀ I l f B, wellorders E l I → maps E f I B →
  (∀ i A, E i I → edge E f i A → ∃ x, E x A) →
    ∃ g C, maps E g I C ∧ ∀ i A x, edge E f i A → edge E g i x → E x A

end ChoiceProofs
