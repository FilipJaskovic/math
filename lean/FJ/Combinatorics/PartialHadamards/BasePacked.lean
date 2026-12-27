import FJ.Combinatorics.PartialHadamards.DesignCertificates

/-!
# Verifying finite rank certificates

For a square minor `M`, a right inverse modulo `p` is certified by an
integer identity `M V = I + p W`. We check a row at a time by evaluating
its entries as coefficients at 4096. The explicit bounds below exclude a
carry between coefficients. This replaces a cubic calculation in the
kernel by one matrix-vector product. The witness rows use base `p` for
`V` and signed bytes for `W`.
-/

namespace FJ.Combinatorics.PartialHadamards

open FJ.Lattices.LongShadows

namespace BaseCheck

variable {n p b : Nat}

def pack (b : Nat) (f : IntVec n) : Int :=
  sumFinInt fun j => f j * ((b ^ j.val : Nat) : Int)

private theorem pack_succ (b : Nat) (f : IntVec (n+1)) :
    pack b f = f 0 + pack b (fun j : Fin n => f j.succ) * b := by
  rw [pack, sumFinInt_succ]
  simp only [Fin.val_zero, Nat.pow_zero, Int.natCast_one, Int.mul_one, Fin.val_succ,
    Nat.pow_succ, Int.natCast_mul, ← Int.mul_assoc, sumFinInt_mul_right, pack]

/-- A signed base-`b` expansion of zero with all coefficients of absolute
value strictly less than `b` has only zero coefficients. -/
theorem pack_zero (hb : 0 < b) {f : IntVec n} (he : pack b f = 0)
    (hf : ∀ i, (f i).natAbs < b) : ∀ i, f i = 0 := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    rw [pack_succ] at he
    have hd : (b : Int) ∣ f 0 := by
      refine ⟨-pack b (fun j : Fin n => f j.succ), ?_⟩
      rw [Int.mul_neg, Int.mul_comm]
      omega
    have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simpa using hf 0)
    rw [hz, Int.zero_add] at he
    have hs := (Int.mul_eq_zero.mp he).resolve_right (by omega)
    intro i
    cases i using Fin.cases with
    | zero => exact hz
    | succ i => exact ih hs (fun j => hf j.succ) i

theorem pack_linear (b : Nat) {m : Nat} (x : IntVec m) (V : Fin m → IntVec n) :
    pack b (linCombInt x V) = dotI x (fun j => pack b (V j)) := by
  unfold pack linCombInt dotI
  simp only [← sumFinInt_mul_right, ← sumFinInt_mul_left]
  rw [sumFinInt_swap]
  apply sumFinInt_congr
  intro i
  apply sumFinInt_congr
  intro j
  exact Int.mul_assoc _ _ _

theorem pack_unit (b : Nat) (i : Fin n) : pack b (unitInt i) = ((b ^ i.val : Nat) : Int) := by
  refine Eq.trans ?_ (sumFinInt_single i (fun j => ((b ^ j.val : Nat) : Int)))
  apply sumFinInt_congr
  intro j
  by_cases h : j = i <;> simp [h, unitInt]

theorem pack_sub (b : Nat) (x y : IntVec n) :
    pack b (subInt x y) = pack b x - pack b y := by
  simp only [pack, subInt, Int.sub_mul, sumFinInt_sub]

theorem pack_scale (b : Nat) (k : Int) (x : IntVec n) :
    pack b (smulInt k x) = k * pack b x := by
  simp only [pack, smulInt, Int.mul_assoc, sumFinInt_mul_left]

theorem abs_sum_le {f : IntVec n} (hf : ∀ i, (f i).natAbs ≤ b) :
    (sumFinInt f).natAbs ≤ n * b := by
  induction n with
  | zero => simp [sumFinInt]
  | succ n ih =>
    rw [sumFinInt_succ, Nat.succ_mul, Nat.add_comm (n * b) b]
    exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add (hf 0) (ih fun i => hf i.succ))

/-- The entries of a row of the inverse, read from least to most significant. -/
def digits (n d x : Nat) : IntVec n := fun i => ((x / d ^ i.val % d : Nat) : Int)

/-- Signed errors are stored with an offset of 128. -/
def errors (n y : Nat) : IntVec n := fun i => digits n 256 y i - 128

abbrev Checks (p : Nat) (M : Fin n → IntVec n) (X Y : Fin n → Nat) : Prop :=
  ∀ i : Fin n, dotI (M i) (fun j => pack 4096 (digits n p (X j))) =
    ((4096 ^ i.val : Nat) : Int) + (p : Int) * pack 4096 (errors n (Y i))

private theorem residual_bound {M : Fin n → IntVec n} (hp : 0 < p)
    (hsize : n * (2 * p) + 1 + p * 128 < 4096)
    (hm : ∀ i j, (M i j).natAbs ≤ 2) (X Y : Fin n → Nat) (i k : Fin n) :
    (linCombInt (M i) (fun j => digits n p (X j)) k - unitInt i k -
      p * errors n (Y i) k).natAbs < 4096 := by
  refine Nat.lt_of_le_of_lt (Nat.le_trans (Int.natAbs_sub_le _ _)
    (Nat.add_le_add (Nat.le_trans (Int.natAbs_sub_le _ _) (Nat.add_le_add ?_ ?_)) ?_)) hsize
  · apply abs_sum_le
    intro j
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (hm i j) (Nat.le_of_lt (Nat.mod_lt _ hp))
  · unfold unitInt
    split <;> decide
  · rw [Int.natAbs_mul, Int.natAbs_natCast]
    apply Nat.mul_le_mul_left
    unfold errors digits
    omega

/-- A verified right inverse makes every vector in the left kernel vanish. -/
theorem kernel_of_inverse {M V W : Fin n → IntVec n}
    (h : ∀ i k, linCombInt (M i) V k = unitInt i k + (p : Int) * W i k) :
    RowKernel p M := by
  intro z hz k
  have hd : (p : Int) ∣ sumFinInt (fun j => linCombInt z M j * V j k) :=
    OuterDesign.Separation.sum_dvd fun j => Int.dvd_mul_of_dvd_left (hz j)
  have he : sumFinInt (fun j => linCombInt z M j * V j k) =
      z k + (p : Int) * linCombInt z W k := by
    have hprod : sumFinInt (fun j => linCombInt z M j * V j k) =
        sumFinInt (fun i => z i * linCombInt (M i) V k) := by
      unfold linCombInt
      simp only [← sumFinInt_mul_right, ← sumFinInt_mul_left]
      rw [sumFinInt_swap]
      apply sumFinInt_congr
      intro i
      exact sumFinInt_congr fun j => Int.mul_assoc _ _ _
    rw [hprod]
    simp only [h, Int.mul_add, sumFinInt_add]
    congr 1
    · refine Eq.trans ?_ (sumFinInt_single k z)
      apply sumFinInt_congr
      intro j
      by_cases hj : j = k <;> simp [unitInt, hj, Ne.symm]
    · rw [linCombInt, ← sumFinInt_mul_left]
      exact sumFinInt_congr fun _ => Int.mul_left_comm _ _ _
  rw [he] at hd
  exact (Int.dvd_add_left (Int.dvd_mul_right _ _)).mp hd

theorem kernel {M : Fin n → IntVec n} (X Y : Fin n → Nat)
    (hp : 0 < p) (hsize : n * (2 * p) + 1 + p * 128 < 4096)
    (hm : ∀ i j, (M i j).natAbs ≤ 2) (hc : Checks p M X Y) : RowKernel p M := by
  let V := fun j => digits n p (X j)
  let W := fun i => errors n (Y i)
  apply kernel_of_inverse (V := V) (W := W)
  intro i k
  let f := subInt (subInt (linCombInt (M i) V) (unitInt i)) (smulInt (p : Int) (W i))
  have he : pack 4096 f = 0 := by
    unfold f
    rw [pack_sub, pack_sub, pack_linear, pack_unit, pack_scale]
    have := hc i
    unfold V W
    omega
  have hb : ∀ j, (f j).natAbs < 4096 := residual_bound hp hsize hm X Y i
  have hz := pack_zero (by decide : 0 < 4096) he hb k
  unfold f subInt smulInt at hz
  omega

end BaseCheck
end FJ.Combinatorics.PartialHadamards
