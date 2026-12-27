import FJ.Lattices.LongShadows.TransferRows

/-!
# Coordinates on orthogonal sums

The Gram matrix of an orthogonal sum acts block by block. The same
concatenation works for the integral lattices and their rational spans.
-/

namespace FJ.Lattices.LongShadows.IntLattice

open Transfer

variable {n m : Nat} {α : Type}

/-- Coordinates of a pair in the orthogonal sum. -/
abbrev joinVec (x : Fin n → α) (y : Fin m → α) : Fin (n + m) → α :=
  join x y

/-- Coordinates of a vector repeated on all `k` summands. -/
def powVec (w : IntVec n) : (k : Nat) → IntVec (n * k)
  | 0 => zeroInt 0
  | k + 1 => joinVec (powVec w k) w

variable (L : IntLattice n) (M : IntLattice m)

theorem dotQ_orthSum (x y : RatVec (n + m)) :
    (orthSum L M).dotQ x y =
      L.dotQ (left x) (left y) + M.dotQ (right x) (right y) := by
  unfold dotQ SymBilin.dot dotRatGram
  rw [sumRat_split]
  congr 1
  · apply sumFinRat_congr
    intro i
    dsimp only [left]
    rw [sumRat_split]
    have hz : ∀ j : Fin m, ¬n + j.val < n := fun j => by omega
    unfold left right
    simp only [bilin, SymBilin.ofIntGram, orthSum, Fin.val_castAdd,
      Fin.val_natAdd, Fin.isLt, hz, dite_true, dite_false,
      Rat.intCast_zero, Rat.zero_mul]
    rw [sumFinRat_zero (fun _ : Fin m => 0) (fun _ => rfl), Rat.add_zero]
  · apply sumFinRat_congr
    intro i
    dsimp only [right]
    rw [sumRat_split]
    have hz : ∀ j : Fin m, ¬n + j.val < n := fun j => by omega
    unfold left right
    simp only [bilin, SymBilin.ofIntGram, orthSum, Fin.val_castAdd,
      Fin.val_natAdd, Fin.isLt, hz, dite_true, dite_false,
      Rat.intCast_zero, Rat.zero_mul]
    rw [sumFinRat_zero (fun _ : Fin n => 0) (fun _ => rfl), Rat.zero_add]
    apply sumFinRat_congr
    intro j
    have e : ∀ r : Fin m, (⟨n + r.val - n, by omega⟩ : Fin m) = r :=
      fun r => Fin.ext (by simp)
    rw [e i, e j]

theorem dotQ_join (x : RatVec n) (y : RatVec m) (x' : RatVec n) (y' : RatVec m) :
    (orthSum L M).dotQ (joinVec x y) (joinVec x' y') =
      L.dotQ x x' + M.dotQ y y' := by
  rw [dotQ_orthSum, left_join, left_join, right_join, right_join]

theorem dotI_orthSum (x y : IntVec (n + m)) :
    (orthSum L M).dotI x y =
      L.dotI (left x) (left y) + M.dotI (right x) (right y) := by
  apply Rat.intCast_inj.mp
  rw [Rat.intCast_add, ← dotQ_ofInt, ← dotQ_ofInt, ← dotQ_ofInt, dotQ_orthSum]
  rfl

theorem dotI_join (x : IntVec n) (y : IntVec m) (x' : IntVec n) (y' : IntVec m) :
    (orthSum L M).dotI (joinVec x y) (joinVec x' y') =
      L.dotI x x' + M.dotI y y' := by
  rw [dotI_orthSum, left_join, left_join, right_join, right_join]

end FJ.Lattices.LongShadows.IntLattice
