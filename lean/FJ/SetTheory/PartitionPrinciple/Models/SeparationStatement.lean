import Init

/-!
The statement of the model theorem, independent of the construction.
The only nonlogical symbol of the structure on ℕ is the membership
relation E. Each graph, even a single fibre bijection, must be a set
in that structure.
-/
namespace ChoiceProofs

abbrev Relation := Nat → Nat → Prop

/-- First-order syntax with n free variables. A new binder introduces
variable zero and shifts the existing variables up by one. -/
inductive Formula : Nat → Type where
  | mem {n} : Fin n → Fin n → Formula n
  | eq {n} : Fin n → Fin n → Formula n
  | and {n} : Formula n → Formula n → Formula n
  | neg {n} : Formula n → Formula n
  | ex {n} : Formula (n + 1) → Formula n

variable (E : Relation)

def extend {n : Nat} (v : Fin n → Nat) (x : Nat) : Fin (n+1) → Nat :=
  Fin.cases x v

def holds : {n : Nat} → Formula n → (Fin n → Nat) → Prop
  | _, .mem i j, v => E (v i) (v j)
  | _, .eq i j, v => v i = v j
  | _, .and p q, v => holds p v ∧ holds q v
  | _, .neg p, v => ¬holds p v
  | _, .ex p, v => ∃ x, holds p (extend v x)

def unordered (z x y : Nat) := ∀ t, E t z ↔ t = x ∨ t = y

structure ZF : Prop where
  extensionality : ∀ a b, (∀ x, E x a ↔ E x b) → a = b
  empty : ∃ a, ∀ x, ¬E x a
  pairing : ∀ a b, ∃ z, unordered E z a b
  union : ∀ a, ∃ b, ∀ x, E x b ↔ ∃ y, E y a ∧ E x y
  power : ∀ a, ∃ b, ∀ x, E x b ↔ ∀ y, E y x → E y a
  infinity : ∃ a, (∃ e, E e a ∧ ∀ x, ¬E x e) ∧
    ∀ x, E x a → ∃ y, E y a ∧ ∀ z, E z y ↔ E z x ∨ z = x
  foundation : ∀ a, (∃ x, E x a) → ∃ x, E x a ∧ ∀ y, E y x → ¬E y a
  separation : ∀ n (p : Formula (n+1)) (v : Fin n → Nat) a, ∃ b,
    ∀ x, E x b ↔ E x a ∧ holds E p (extend v x)
  replacement : ∀ n (p : Formula (n+2)) (v : Fin n → Nat) a,
    (∀ x, E x a → ∀ y z, holds E p (extend (extend v x) y) →
      holds E p (extend (extend v x) z) → y = z) →
    ∃ b, ∀ y, E y b ↔ ∃ x, E x a ∧ holds E p (extend (extend v x) y)

/-- z is the Kuratowski pair ⟨x,y⟩. -/
def ordered (z x y : Nat) :=
  ∀ t, E t z ↔ unordered E t x x ∨ unordered E t x y

def edge (f x y : Nat) := ∃ z, E z f ∧ ordered E z x y

def maps (f A B : Nat) :=
  (∀ z, E z f → ∃ x y, E x A ∧ E y B ∧ ordered E z x y) ∧
  (∀ x, E x A → ∃ y, edge E f x y) ∧
  ∀ x y z, edge E f x y → edge E f x z → y = z

def injective (f : Nat) := ∀ x y z, edge E f x z → edge E f y z → x = y

def onto (f B : Nat) := ∀ y, E y B → ∃ x, edge E f x y

def equinumerous (A B : Nat) :=
  ∃ f, maps E f A B ∧ injective E f ∧ onto E f B

def PP : Prop := ∀ A B, (∃ f, maps E f A B ∧ onto E f B) →
    ∃ g, maps E g B A ∧ injective E g

def sum (I f X : Nat) := ∀ z, E z X ↔
  ∃ i A x, E i I ∧ edge E f i A ∧ E x A ∧ ordered E z i x

/-- The bijection of the two tagged sums need not preserve any index. -/
def FB : Prop := ∀ I f g X Y,
  (∃ B, maps E f I B) → (∃ C, maps E g I C) →
  (∀ i A B, E i I → edge E f i A → edge E g i B → equinumerous E A B) →
  sum E I f X → sum E I g Y → equinumerous E X Y

def Countermodel : Prop := ∃ E : Relation, WellFounded E ∧ ZF E ∧ PP E ∧ ¬ FB E

/-- A non-strict wellorder. Least elements are required for all
nonempty subsets that belong to the structure. -/
structure wellorders (l W : Nat) : Prop where
  graph : ∀ z, E z l → ∃ x y, E x W ∧ E y W ∧ ordered E z x y
  total : ∀ x y, E x W → E y W → edge E l x y ∨ edge E l y x
  antisymm : ∀ x y, E x W → E y W → edge E l x y → edge E l y x → x = y
  trans : ∀ x y z, edge E l x y → edge E l y z → edge E l x z
  least : ∀ U, (∀ x, E x U → E x W) → (∃ x, E x U) →
    ∃ x, E x U ∧ ∀ y, E y U → edge E l x y

/-- Every family of nonempty sets with a wellordered index has a
choice function. There is no order assumption on its members. -/
def ACWO : Prop := ∀ I l f B, wellorders E l I → maps E f I B →
  (∀ i A, E i I → edge E f i A → ∃ x, E x A) →
    ∃ g C, maps E g I C ∧ ∀ i A x, edge E f i A → edge E g i x → E x A

def NoTags (B H : Nat) := ∀ W l P, wellorders E l W →
  (∀ z, E z P ↔ ∃ x y, E x W ∧ E y H ∧ ordered E z x y) →
  ¬∃ g, maps E g B P ∧ injective E g

/-- There is a surjection B → H, all of whose fibres have size H.
Even though H × H has size H, the set B does not inject into H × H
or any wellordered multiple of H. -/
def Witness : Prop := ∃ B H P f,
  (∀ z, E z P ↔ ∃ x y, E x H ∧ E y H ∧ ordered E z x y) ∧
  equinumerous E P H ∧ maps E f B H ∧ onto E f H ∧
  (∀ i, E i H → ∃ U, (∀ z, E z U ↔ edge E f z i) ∧ equinumerous E U H) ∧
  (¬∃ g, maps E g B P ∧ injective E g) ∧ NoTags E B H

end ChoiceProofs
