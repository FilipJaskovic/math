import ComparatorChallenges.PartitionPrinciple.Language

/-! The two separations over ZF, for both versions of the sum principle.
The last four declarations are statement holes for Comparator. -/
namespace ChoiceProofs

variable (E : Relation)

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

def injective (f : Nat) := ∀ x y z, edge E f x z → edge E f y z → x = y
def onto (f B : Nat) := ∀ y, E y B → ∃ x, edge E f x y

def equinumerous (A B : Nat) := ∃ f, maps E f A B ∧ injective E f ∧ onto E f B

def PP : Prop := ∀ A B, (∃ f, maps E f A B ∧ onto E f B) →
  ∃ g, maps E g B A ∧ injective E g

def AC (E : Relation) : Prop :=
  ∀ I, (∀ A, E A I → ∃ x, E x A) → ∃ f B, maps E f I B ∧ ∀ A x, edge E f A x → E x A

def sum (I f X : Nat) := ∀ z, E z X ↔
  ∃ i A x, E i I ∧ edge E f i A ∧ E x A ∧ ordered E z i x

def FB : Prop := ∀ I f g X Y,
  (∃ B, maps E f I B) → (∃ C, maps E g I C) →
  (∀ i A B, E i I → edge E f i A → edge E g i B → equinumerous E A B) →
  sum E I f X → sum E I g Y → equinumerous E X Y

def ProductFormula (E : Relation) : Prop :=
  ∀ I f A X P, (∃ D, maps E f I D) →
    (∀ i U, E i I → edge E f i U → equinumerous E U A) →
    sum E I f X →
    (∀ z, E z P ↔ ∃ i x, E i I ∧ E x A ∧ ordered E z i x) →
    equinumerous E X P

def NoTags (B H : Nat) := ∀ W l P, wellorders E l W →
  (∀ z, E z P ↔ ∃ x y, E x W ∧ E y H ∧ ordered E z x y) →
  ¬∃ g, maps E g B P ∧ injective E g

/-- The fibres of B → H all have size H. The last two clauses compare
the entire domain with H² and every wellordered multiple of H. -/
def Witness : Prop := ∃ B H P f,
  (∀ z, E z P ↔ ∃ x y, E x H ∧ E y H ∧ ordered E z x y) ∧
  equinumerous E P H ∧ maps E f B H ∧ onto E f H ∧
  (∀ i, E i H → ∃ U, (∀ z, E z U ↔ edge E f z i) ∧ equinumerous E U H) ∧
  (¬∃ g, maps E g B P ∧ injective E g) ∧ NoTags E B H

theorem separationWithWitness :
    ∃ E : Relation, WellFounded E ∧ ZF E ∧ PP E ∧ ¬FB E ∧ ACWO E ∧ Witness E := by
  sorry

theorem strict :
    ∃ E : Relation, WellFounded E ∧ ZF E ∧ PP E ∧ ACWO E ∧ FB E ∧ ¬AC E := by
  sorry

theorem productFailure :
    ∃ E : Relation, WellFounded E ∧ ZF E ∧ PP E ∧ ACWO E ∧ Witness E ∧ ¬ProductFormula E := by
  sorry

theorem productsWithoutChoice :
    ∃ E : Relation, WellFounded E ∧ ZF E ∧ FB E ∧ ProductFormula E ∧ ¬AC E := by
  sorry

end ChoiceProofs
