import FJ.Lattices.LongShadows.Algebra
import FJ.CodingTheory.BinaryShadows.Linear

/-!
# Binary labels and the selector inequalities

The label of position `i` is the class of `unitInt i` modulo `H`. We keep
all masks indexed by the original positions, extending them by zero away
from the chosen list. This makes the relation test independent of order.
-/
namespace FJ.Lattices.LongShadows.Circuits

open FJ.BinaryShadows

variable {m : Nat}

/-- The label at this position is killed by two. -/
abbrev Two (H : IntVec m → Prop) (i : Fin m) : Prop :=
  H (smulInt 2 (unitInt i))

/-- Lift a binary word using the entries zero and one. -/
def bits (x : Word m) : IntVec m := fun i => if x i then 1 else 0

def On (P : List (Fin m)) (x : Word m) : Prop :=
  ∀ i, x i = true → i ∈ P

/-- An evaluation word of a functional on the span of the labels in `P`. -/
def Functional (H : IntVec m → Prop) (P : List (Fin m)) (c : Word m) : Prop :=
  On P c ∧ ∀ x, On P x → H (bits x) → dot c x = false

/-- Every label in the binary span of `P` occurs at a position in `P`. -/
def Closed (H : IntVec m → Prop) (P : List (Fin m)) : Prop :=
  ∀ (i : Fin m) (x : Word m), On P x → H (subInt (unitInt i) (bits x)) → i ∈ P

/-- It suffices to bound the number of distinct surviving nonzero weights
by exhibiting a list containing them. -/
def Selector (H : IntVec m → Prop) : Prop :=
  ∀ (P : List (Fin m)) (c : Word m) (ws : List Nat), P.Nodup →
    (∀ i ∈ P, Two H i) → Functional H P c →
    (∀ x, Functional H P x → (∀ i, x i = true → c i = true) →
      weight x = 0 ∨ weight x ∈ ws) →
    weight c ≤ 2 * ws.length ∧ (Closed H P → 2 * weight c ≤ P.length + ws.length)

abbrev Triple (m : Nat) := Fin m × Fin m × Fin m

def row (t : Triple m) : List (Fin m) := [t.1, t.2.1, t.2.2]

/-- A partition of the binary labels into independent lines and planes.
The kernel consists exactly of the unions of whole triangles. -/
structure BinaryBlocks (H : IntVec m → Prop) where
  subgroup : IsIntSubgroup H
  singles : List (Fin m)
  triangles : List (Triple m)
  nodup : (singles ++ triangles.flatMap row).Nodup
  cover : ∀ i, i ∈ singles ++ triangles.flatMap row ↔ Two H i
  rel : ∀ x : Word m, (∀ i, x i = true → Two H i) →
    (H (bits x) ↔ (∀ i ∈ singles, x i = false) ∧
      ∀ t ∈ triangles, x t.1 = x t.2.1 ∧ x t.2.1 = x t.2.2)

/-- The form of the decomposition after every label is known to be
binary and the singleton list is empty. -/
structure Triangles (H : IntVec m → Prop) (k : Nat) where
  t : Fin k → Fin 3 → Fin m
  perm : (List.finRange m).Perm ((List.finRange k).flatMap fun i => [t i 0, t i 1, t i 2])
  two : ∀ i, Two H i
  rel : ∀ x : Word m, H (bits x) ↔ ∀ i j j', x (t i j) = x (t i j')
  rel_int : ∀ x : IntVec m, H x ↔ ∀ i j j', x (t i j) % 2 = x (t i j') % 2

variable {H : IntVec m → Prop}

theorem bits_zero : bits (zero m) = zeroInt m := rfl

theorem bits_unit (i : Fin m) : bits (unit i) = unitInt i := by
  funext j
  simp [bits, unit, unitInt, eq_comm]

/-- A vector supported on binary positions has double in the kernel. -/
theorem double_mem (hH : IsIntSubgroup H) (x : IntVec m)
    (hx : ∀ i, x i ≠ 0 → Two H i) : H (smulInt 2 x) := by
  let b := fun i => smulInt (x i) (smulInt 2 (unitInt i))
  have hb : ∀ i, H (b i) := by
    intro i
    by_cases hz : x i = 0
    · have he : b i = zeroInt m := by funext j; simp [b, hz, smulInt, zeroInt]
      rw [he]; exact hH.zero_mem
    · exact hH.smul_mem _ (hx i hz)
  have he : smulInt 2 x = linCombInt (fun _ => 1) b := by
    funext j
    rw [linCombInt, smulInt, ← sumFinInt_single j (fun i => 2 * x i)]
    apply sumFinInt_congr
    intro i
    by_cases hij : i = j
    · subst i; simp [b, smulInt, unitInt, Int.mul_comm]
    · simp [b, smulInt, unitInt, hij, Ne.symm hij]
  rw [he]
  exact hH.linComb_mem _ _ hb

/-- Parity reduction on the binary positions. -/
def residues (x : IntVec m) : Word m := fun i => decide (x i % 2 = 1)

theorem bits_residues (x : IntVec m) (i : Fin m) :
    bits (residues x) i = x i % 2 := by
  simp only [bits, residues, decide_eq_true_eq]
  split <;> omega

theorem mem_iff_residues (hH : IsIntSubgroup H) (x : IntVec m)
    (hx : ∀ i, x i ≠ 0 → Two H i) : H x ↔ H (bits (residues x)) := by
  let q := fun i => x i / 2
  have hq := double_mem hH q (fun i hi => hx i (by unfold q at hi; omega))
  constructor
  · intro h
    have e : bits (residues x) = subInt x (smulInt 2 q) := by
      funext i; rw [bits_residues]; unfold subInt smulInt q; omega
    rw [e]
    exact hH.sub_mem h hq
  · intro h
    have e : x = addInt (bits (residues x)) (smulInt 2 q) := by
      funext i; unfold addInt smulInt q; rw [bits_residues]; omega
    rw [e]
    exact hH.add_mem h hq

theorem BinaryBlocks.rel_int (B : BinaryBlocks H) (x : IntVec m)
    (hx : ∀ i, x i ≠ 0 → Two H i) :
    H x ↔ (∀ i ∈ B.singles, x i % 2 = 0) ∧
      ∀ t ∈ B.triangles, x t.1 % 2 = x t.2.1 % 2 ∧ x t.2.1 % 2 = x t.2.2 % 2 := by
  have hr : ∀ i, residues x i = true → Two H i := by
    intro i hi
    apply hx
    simp [residues] at hi
    omega
  have hz : ∀ i, residues x i = false ↔ x i % 2 = 0 := by
    intro i; simp [residues]; omega
  have he : ∀ i j, residues x i = residues x j ↔ x i % 2 = x j % 2 := by
    intro i j; simp [residues]; omega
  rw [mem_iff_residues B.subgroup x hx, B.rel _ hr]
  simp only [hz, he]

end FJ.Lattices.LongShadows.Circuits
