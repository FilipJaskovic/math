import FJ.Lattices.LongShadows.CyclesCircle

/-!
# Paths of labels

Subgroups of the label group are represented by their inverse images in
`IntVec m`. A path remembers one pivot per step, in reverse order, keeping
the singleton pivots separate from the balanced ones.
-/

namespace FJ.Lattices.LongShadows

open Classical

variable {m : Nat}

/-- The two cosets after a pivot whose double lies in the preceding subgroup. -/
def labelJoin (J : IntVec m → Prop) (i : Fin m) (x : IntVec m) : Prop :=
  J x ∨ J (subInt x (unitInt i))

/-- The coset of the pivot contains just one label. -/
def labelSingle (J : IntVec m → Prop) (i : Fin m) : Prop :=
  ∀ j, J (subInt (unitInt j) (unitInt i)) → j = i

/-- All paths are allowed, including incomplete ones. -/
inductive LabelPath (H : IntVec m → Prop) :
    (IntVec m → Prop) → List (Fin m) → List (Fin m) → Prop where
  | start : LabelPath H H [] []
  | single {J I B i} (path : LabelPath H J I B) (fresh : ¬J (unitInt i))
      (double : J (smulInt 2 (unitInt i))) (one : labelSingle J i) :
      LabelPath H (labelJoin J i) (i :: I) B
  | balanced {J I B i} (path : LabelPath H J I B) (fresh : ¬J (unitInt i))
      (double : J (smulInt 2 (unitInt i))) (many : ¬labelSingle J i) :
      LabelPath H (labelJoin J i) I (i :: B)

/-- A sign character, written additively with `true` for the minus sign. -/
structure LabelSign (H : IntVec m → Prop) (χ : IntVec m → Bool) : Prop where
  add : ∀ x y, χ (addInt x y) = (χ x ^^ χ y)
  vanish : ∀ x, H x → χ x = false

/-- The consequences of equality in the projection argument for label paths. -/
structure LabelPaths (H : IntVec m → Prop) (k : Nat) : Prop where
  subgroup : IsIntSubgroup H
  no_zero : ∀ i, ¬ H (unitInt i)
  distinct : ∀ i j, H (smulInt 2 (unitInt i)) → H (subInt (unitInt j) (unitInt i)) → j = i
  next : ∀ {J I B}, LabelPath H J I B → ¬(∀ i, J (unitInt i)) →
    ∃ i, ¬J (unitInt i) ∧ J (smulInt 2 (unitInt i))
  count : ∀ {J I B}, LabelPath H J I B → (∀ i, J (unitInt i)) → I.length = k
  signs : ∀ {J I B}, LabelPath H J I B → (∀ i, J (unitInt i)) →
    ∀ f : Fin m → Bool, ∃ χ : IntVec m → Bool, LabelSign H χ ∧
      (∀ i ∈ I, χ (unitInt i) = true) ∧ (∀ i ∈ B, χ (unitInt i) = f i)

/-- The support inequality for rational phases, taken modulo one. -/
def LabelSupportBound (H : IntVec m → Prop) (k : Nat) : Prop :=
  ∀ ψ : IntVec m → Circle, (∀ x y, ψ (addInt x y) = ψ x + ψ y) →
    (∀ x, H x → ψ x = 0) →
    ((List.finRange m).filter fun i => decide (ψ (unitInt i) ≠ 0)).length ≤ 2*k

variable {H J : IntVec m → Prop} {I B : List (Fin m)} {i : Fin m}

theorem labelJoin_pivot (hJ : IsIntSubgroup J) (i : Fin m) : labelJoin J i (unitInt i) := by
  right
  have eq : subInt (unitInt i) (unitInt i) = zeroInt m := by funext j; simp [subInt, zeroInt]
  rw [eq]
  exact hJ.zero_mem

theorem labelJoin_subgroup (hJ : IsIntSubgroup J) (h2 : J (smulInt 2 (unitInt i))) :
    IsIntSubgroup (labelJoin J i) where
  zero_mem := Or.inl hJ.zero_mem
  add_mem := by
    intro x y hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Or.inl (hJ.add_mem hx hy)
    · right
      have eq : subInt (addInt x y) (unitInt i) = addInt x (subInt y (unitInt i)) := by
        funext j; simp only [addInt, subInt]; omega
      rw [eq]
      exact hJ.add_mem hx hy
    · right
      have eq : subInt (addInt x y) (unitInt i) = addInt (subInt x (unitInt i)) y := by
        funext j; simp only [addInt, subInt]; omega
      rw [eq]
      exact hJ.add_mem hx hy
    · left
      have eq : addInt x y = addInt (addInt (subInt x (unitInt i)) (subInt y (unitInt i)))
          (smulInt 2 (unitInt i)) := by funext j; simp only [addInt, subInt, smulInt]; omega
      rw [eq]
      exact hJ.add_mem (hJ.add_mem hx hy) h2
  neg_mem := by
    intro x hx
    rcases hx with hx | hx
    · exact Or.inl (hJ.neg_mem hx)
    · right
      have eq : subInt (negInt x) (unitInt i) =
          subInt (negInt (subInt x (unitInt i))) (smulInt 2 (unitInt i)) := by
        funext j; simp only [negInt, subInt, smulInt]; omega
      rw [eq]
      exact hJ.sub_mem (hJ.neg_mem hx) h2

theorem LabelPath.subgroup (p : LabelPath H J I B) (hH : IsIntSubgroup H) :
    IsIntSubgroup J := by
  induction p with
  | start => exact hH
  | single _ _ h2 _ ih | balanced _ _ h2 _ ih => exact labelJoin_subgroup ih h2

theorem LabelPath.contains (p : LabelPath H J I B) {x : IntVec m} (hx : H x) :
    J x := by
  induction p with
  | start => exact hx
  | single _ _ _ _ ih | balanced _ _ _ _ ih => exact Or.inl ih

end FJ.Lattices.LongShadows
