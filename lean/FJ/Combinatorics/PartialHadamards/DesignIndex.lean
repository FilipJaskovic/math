import FJ.Lattices.LongShadows.Algebra

/-!
# Block coordinates for outer designs

Coordinates in a block of width `q` run consecutively. Reindexing a sum
works for arbitrary finite sizes, including empty index sets.
-/
namespace FJ.Combinatorics.PartialHadamards

open FJ.Lattices.LongShadows

variable {N q : Nat}

/-- The coordinate in block `i` at offset `j`. -/
def pairIndex (i : Fin N) (j : Fin q) : Fin (N*q) :=
  ⟨i.val * q + j.val, by
    have h := Nat.mul_le_mul_right q i.isLt
    rw [Nat.succ_mul] at h
    omega⟩

private theorem width_pos (k : Fin (N*q)) : 0 < q := by
  by_cases h : q = 0
  · subst q
    exact False.elim ((Nat.ne_of_gt (Nat.zero_lt_of_lt k.isLt)) (Nat.mul_zero _))
  · omega

def outerIndex (k : Fin (N*q)) : Fin N :=
  ⟨k.val / q, (Nat.div_lt_iff_lt_mul (width_pos k)).mpr k.isLt⟩

def innerIndex (k : Fin (N*q)) : Fin q :=
  ⟨k.val % q, Nat.mod_lt _ (width_pos k)⟩

@[simp] theorem outerIndex_pairIndex (i : Fin N) (j : Fin q) :
    outerIndex (pairIndex i j) = i := by
  apply Fin.ext
  change (i.val * q + j.val) / q = i.val
  rw [Nat.mul_comm, Nat.mul_add_div (Nat.zero_lt_of_lt j.isLt),
    Nat.div_eq_of_lt j.isLt, Nat.add_zero]

@[simp] theorem innerIndex_pairIndex (i : Fin N) (j : Fin q) :
    innerIndex (pairIndex i j) = j := by
  apply Fin.ext
  exact (Nat.mul_add_mod_self_right _ _ _).trans (Nat.mod_eq_of_lt j.isLt)

@[simp] theorem pairIndex_outer_inner (k : Fin (N*q)) :
    pairIndex (outerIndex k) (innerIndex k) = k := by
  apply Fin.ext
  change k.val / q * q + k.val % q = k.val
  rw [Nat.mul_comm, Nat.div_add_mod]

@[simp] theorem pairIndex_inj {i j : Fin N} {a b : Fin q} :
    pairIndex i a = pairIndex j b ↔ i = j ∧ a = b := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg outerIndex h, by simpa using congrArg innerIndex h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem sumFinRat_prod (f : Fin (N*q) → Rat) :
    sumFinRat f = sumFinRat (fun i : Fin N => sumFinRat fun j : Fin q => f (pairIndex i j)) := by
  let g (k : Fin (N*q)) (i : Fin N) (j : Fin q) := if k = pairIndex i j then f k else 0
  have single (a : Fin N) (b : Fin q) :
      sumFinRat (fun i => sumFinRat (g (pairIndex a b) i)) = f (pairIndex a b) := by
    refine Eq.trans ?_ (sumFinRat_single_eq a (fun _ => f (pairIndex a b)))
    apply sumFinRat_congr
    intro i
    by_cases h : a = i
    · simp only [g, pairIndex_inj, h, true_and, ↓reduceIte]
      exact sumFinRat_single_eq b (fun _ => f (pairIndex i b))
    · rw [if_neg h]
      apply sumFinRat_zero
      intro j
      simp [g, h]
  calc
    sumFinRat f = sumFinRat (fun k => sumFinRat fun i => sumFinRat (g k i)) := by
      apply sumFinRat_congr
      intro k
      simpa only [pairIndex_outer_inner] using (single (outerIndex k) (innerIndex k)).symm
    _ = _ := by
      rw [sumFinRat_swap]
      apply sumFinRat_congr
      intro i
      rw [sumFinRat_swap]
      apply sumFinRat_congr
      intro j
      exact sumFinRat_single (pairIndex i j) f

theorem sumFinInt_prod (f : Fin (N*q) → Int) :
    sumFinInt f = sumFinInt (fun i : Fin N => sumFinInt fun j : Fin q => f (pairIndex i j)) := by
  apply Rat.intCast_inj.mp
  simp only [sumFinInt_cast_rat]
  exact sumFinRat_prod _

end FJ.Combinatorics.PartialHadamards
