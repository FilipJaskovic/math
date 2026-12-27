/-!
## Balanced partitions

The line through two consecutive values of `2^d - 1` lies strictly below
the other integer values. Summing this inequality minimizes the support
cost for any number of parts, including zero-dimensional ones.
-/
namespace FJ.BinaryShadows

/-- Minus the intercept of the line through dimensions `q` and `q+1`. -/
def simplexPenalty : Nat → Nat
  | 0 => 0
  | q + 1 => 2 ^ (q + 1) * q + 1

theorem simplexPenalty_pos {q : Nat} (hq : 0 < q) : 0 < simplexPenalty q := by
  cases q with
  | zero => omega
  | succ q => exact Nat.succ_pos _

theorem simplexPenalty_add (q : Nat) :
    (2 ^ q - 1) + simplexPenalty q = 2 ^ q * q := by
  cases q with
  | zero => rfl
  | succ q =>
    have : 0 < 2 ^ (q + 1) := Nat.two_pow_pos _
    rw [simplexPenalty, Nat.mul_succ]
    omega

/-- Every gap is strict away from the two contact points. -/
theorem simplex_line (q d : Nat) :
    2 ^ q * d ≤ (2 ^ d - 1) + simplexPenalty q ∧
    (2 ^ q * d = (2 ^ d - 1) + simplexPenalty q ↔ d = q ∨ d = q + 1) := by
  induction d generalizing q with
  | zero =>
    cases q with
    | zero => decide
    | succ q => simp [simplexPenalty]
  | succ d ih =>
    have hpos := Nat.two_pow_pos d
    cases q with
    | zero =>
      have h := (ih 0).1
      simp only [simplexPenalty, Nat.pow_zero, Nat.one_mul, Nat.pow_succ] at h ⊢
      by_cases hd : d = 0
      · subst d; decide
      have : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    | succ q =>
      have h := ih q
      have hc := simplexPenalty_add q
      have hp := Nat.two_pow_pos q
      have hstep : simplexPenalty (q + 1) + 1 = 2 * simplexPenalty q + 2 * 2 ^ q := by
        rw [simplexPenalty, Nat.pow_succ, Nat.mul_comm (2 ^ q) 2, Nat.mul_assoc]
        omega
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_succ, Nat.mul_comm (2 ^ q) 2, Nat.mul_assoc]
      omega

/-- The classical 3,4 line. -/
theorem pow2_linear_bound (d : Nat) : 8 * d ≤ (2 ^ d - 1) + 17 :=
  (simplex_line 3 d).1

theorem pow2_linear_eq {d : Nat} (h : 8 * d = (2 ^ d - 1) + 17) : d = 3 ∨ d = 4 :=
  (simplex_line 3 d).2.mp h

/-- Summing the line gives an exact test for equality. -/
theorem simplex_line_sum (q : Nat) (ds : List Nat) :
    2 ^ q * ds.sum ≤ (ds.map fun d => 2 ^ d - 1).sum + simplexPenalty q * ds.length ∧
    (2 ^ q * ds.sum = (ds.map fun d => 2 ^ d - 1).sum + simplexPenalty q * ds.length ↔
      ∀ d ∈ ds, d = q ∨ d = q + 1) := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have h := simplex_line q d
    simp only [List.sum_cons, Nat.mul_add, List.map_cons, List.length_cons,
      Nat.mul_succ, List.forall_mem_cons]
    rw [← h.2, ← ih.2]; omega

/-- The minimum cost of distributing rank `r` over `E` parts.
For `E = 0` only the case `r = 0` represents a partition. -/
def simplexCost (r E : Nat) : Nat :=
  (2 ^ (r / E) - 1) * E + 2 ^ (r / E) * (r % E)

/-- The optimal line evaluates to the rounded cost. -/
theorem simplexCost_line (r E : Nat) :
    simplexCost r E + simplexPenalty (r / E) * E = 2 ^ (r / E) * r := by
  have h := congrArg (fun x => 2 ^ (r / E) * x) (Nat.div_add_mod r E)
  rw [Nat.mul_add, Nat.mul_comm E, ← Nat.mul_assoc, ← simplexPenalty_add, Nat.add_mul] at h
  unfold simplexCost
  omega

theorem simplexCost_le {ds : List Nat} {E : Nat} (hlen : ds.length ≤ E) :
    simplexCost ds.sum E ≤ (ds.map fun d => 2 ^ d - 1).sum := by
  have hline := (simplex_line_sum (ds.sum / E) ds).1
  have hcost := simplexCost_line ds.sum E
  have hmul := Nat.mul_le_mul_left (simplexPenalty (ds.sum / E)) hlen
  omega

theorem simplexCost_eq_iff {ds : List Nat} {E : Nat} (hlen : ds.length = E) :
    simplexCost ds.sum E = (ds.map fun d => 2 ^ d - 1).sum ↔
      ∀ d ∈ ds, d = ds.sum / E ∨ d = ds.sum / E + 1 := by
  have h := (simplex_line_sum (ds.sum / E) ds).2
  rw [hlen, ← simplexCost_line] at h
  simpa using h

/-- A partition attaining the lower bound. -/
def balancedParts (r E : Nat) : List Nat :=
  List.replicate (E - r % E) (r / E) ++ List.replicate (r % E) (r / E + 1)

private theorem sum_replicate_nat (n a : Nat) : (List.replicate n a).sum = n * a := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]

theorem balancedParts_spec (r : Nat) {E : Nat} (hE : 0 < E) :
    (balancedParts r E).length = E ∧ (balancedParts r E).sum = r ∧
    (∀ d ∈ balancedParts r E, d = r / E ∨ d = r / E + 1) ∧
    ((balancedParts r E).map fun d => 2 ^ d - 1).sum = simplexCost r E := by
  have hm := Nat.mod_lt r hE
  have hlen : (balancedParts r E).length = E := by
    simp only [balancedParts, List.length_append, List.length_replicate]
    omega
  have hsum : (balancedParts r E).sum = r := by
    rw [balancedParts, List.sum_append, sum_replicate_nat, sum_replicate_nat, Nat.mul_succ,
      ← Nat.add_assoc, ← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hm), Nat.div_add_mod]
  have hmem : ∀ d ∈ balancedParts r E, d = r / E ∨ d = r / E + 1 := by
    intro d hd
    rcases List.mem_append.mp hd with h | h
    · exact Or.inl (List.mem_replicate.mp h).2
    · exact Or.inr (List.mem_replicate.mp h).2
  refine ⟨hlen, hsum, hmem, ?_⟩
  have h := simplexCost_eq_iff hlen
  rw [hsum] at h
  exact (h.mpr hmem).symm

end FJ.BinaryShadows
