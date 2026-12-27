import FJ.Combinatorics.PartialHadamards.CodeBasic
import FJ.Lattices.LongShadows.Lattice

/-!
# Signs, missing lines, and the minimum odd lift

A row line is represented by its unique sign with first entry positive.
We keep the list of lines and the minimum over odd lifts independent of
the lattice construction.
-/

namespace FJ.Combinatorics.PartialHadamards

open FJ.Lattices.LongShadows Classical

variable {m n : Nat} {E : ModCode m n} {x y : IntVec n}

def IsSign (x : IntVec n) : Prop := ∀ i, x i = 1 ∨ x i = -1

/-- Only the all-ones line and balanced signs are counted. -/
def IsRow (E : ModCode m n) (x : IntVec n) : Prop :=
  x ∈ E ∧ IsSign x ∧ (sumFinInt x = 0 ∨ x = ones n ∨ x = negInt (ones n))

def Normalized (x : IntVec n) : Prop := ∀ i : Fin n, i.val = 0 → x i = 1

noncomputable def rows (E : ModCode m n) : List (IntVec n) :=
  (intBox n 1).filter fun x => decide (IsRow E x ∧ Normalized x)

theorem mem_rows : x ∈ rows E ↔ IsRow E x ∧ Normalized x := by
  simp only [rows, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨mem_intBox (fun i => by have := h.1.2.1 i; omega), h⟩⟩

theorem rows_nodup (E : ModCode m n) : (rows E).Nodup := (intBox_nodup n 1).filter _

theorem sum_ones (n : Nat) : sumFinInt (ones n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumFinInt_succ]
    change 1 + sumFinInt (ones n) = _
    omega

theorem sum_unit (i : Fin n) : sumFinInt (unitInt i) = 1 :=
  sumFinInt_single i (fun _ => 1)

theorem IsSign.dot_self (hx : IsSign x) : dotI x x = n := by
  refine Eq.trans ?_ (sum_ones n)
  apply sumFinInt_congr
  intro i
  rcases hx i with h | h <;> simp [h, ones]

theorem IsSign.neg (hx : IsSign x) : IsSign (negInt x) := by
  intro i
  have := hx i
  unfold negInt
  omega

theorem IsRow.neg (hx : IsRow E x) : IsRow E (negInt x) := by
  refine ⟨E.neg_mem hx.1, hx.2.1.neg, ?_⟩
  rcases hx.2.2 with h | rfl | rfl
  · exact Or.inl (by unfold negInt; rw [sumFinInt_neg, h]; rfl)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl (by funext i; simp [negInt]))

theorem IsSign.normalized_or_neg (hx : IsSign x) : Normalized x ∨ Normalized (negInt x) := by
  by_cases h : Normalized x
  · exact Or.inl h
  · right
    intro i hi
    rcases hx i with hpos | hneg
    · exact (h (fun j hj => by rw [show j = i from Fin.ext (hj.trans hi.symm), hpos])).elim
    · simp [negInt, hneg]

theorem IsRow.mem_rows_or_neg (hx : IsRow E x) : x ∈ rows E ∨ negInt x ∈ rows E := by
  rcases hx.2.1.normalized_or_neg with h | h
  · exact Or.inl (mem_rows.mpr ⟨hx, h⟩)
  · exact Or.inr (mem_rows.mpr ⟨hx.neg, h⟩)

theorem Normalized.ne_neg (hx : Normalized x) (hy : Normalized y) (hn : 0 < n) :
    x ≠ negInt y := by
  intro he
  let i : Fin n := ⟨0, hn⟩
  have h := hx i rfl
  rw [he] at h
  unfold negInt at h
  have := hy i rfl
  omega

theorem ModCode.IsCode.ones_mem_rows (hE : E.IsCode) : ones n ∈ rows E :=
  mem_rows.mpr ⟨⟨hE.ones_mem, fun _ => Or.inl rfl, Or.inr (Or.inl rfl)⟩, fun _ _ => rfl⟩

/-- The number of counted lines. -/
noncomputable def ModCode.t (E : ModCode m n) : Nat := (rows E).length

/-- The number of missing lines. -/
noncomputable def ModCode.r (E : ModCode m n) : Nat := n - E.t

def ModCode.IsOddLift (E : ModCode m n) (x : IntVec n) : Prop :=
  x ∈ E ∧ sumFinInt x % 2 = 1

private def ModCode.OddNorm (E : ModCode m n) (k : Nat) : Prop :=
  ∃ x, E.IsOddLift x ∧ dotI x x = (k : Int)

/-- Minimum squared length among odd-sum lifts, with zero for an empty set. -/
noncomputable def ModCode.mu (E : ModCode m n) : Nat :=
  if h : ∃ k, E.OddNorm k then choose (exists_min_nat E.OddNorm h) else 0

/-- Odd-norm deficit. -/
noncomputable def ModCode.d (E : ModCode m n) : Nat := (m*m - E.mu) / (2*m)

theorem ModCode.oddNorm_square (E : ModCode m n) (hn : n = 4*m) (hm : 3 ≤ m)
    (hodd : m%2 = 1) :
    ∃ x, E.IsOddLift x ∧ dotI x x = ((m*m : Nat) : Int) := by
  let i : Fin n := ⟨0, by omega⟩
  refine ⟨smulInt (m : Int) (unitInt i), ⟨E.multiple_mem _, ?_⟩, ?_⟩
  · unfold smulInt
    rw [sumFinInt_mul_left, sum_unit]
    omega
  · rw [dotI_smul_left, dotI_smul_right, dotI_unit_left]
    simp [unitInt]

theorem ModCode.mu_spec (E : ModCode m n) (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) :
    (∃ x, E.IsOddLift x ∧ dotI x x = (E.mu : Int)) ∧
      ∀ x, E.IsOddLift x → (E.mu : Int) ≤ dotI x x := by
  have h : ∃ k, E.OddNorm k := ⟨_, E.oddNorm_square hn hm hodd⟩
  have hmin := choose_spec (exists_min_nat E.OddNorm h)
  unfold mu
  rw [dif_pos h]
  refine ⟨hmin.1, fun x hx => ?_⟩
  have hnneg : 0 ≤ dotI x x := by rw [dotI_std]; exact (IntLattice.stdLattice n).normI_nonneg x
  have hval := Int.toNat_of_nonneg hnneg
  have hge := Nat.le_of_not_gt fun hlt => hmin.2 (dotI x x).toNat hlt ⟨x, hx, hval.symm⟩
  omega

/-- Congruence condition common to the two scaled lattices. -/
def ConstParity (x : IntVec n) : Prop := ∀ i j, x i % 2 = x j % 2

def ModCode.L (E : ModCode m n) (x : IntVec n) : Prop :=
  x ∈ E ∧ (n : Int) ∣ sumFinInt x ∧ ConstParity x

def ModCode.K (E : ModCode m n) (x : IntVec n) : Prop :=
  x ∈ E ∧ sumFinInt x = 0 ∧ ConstParity x

end FJ.Combinatorics.PartialHadamards
