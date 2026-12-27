import FJ.Combinatorics.PartialHadamards.ProductIntervals

/-!
# An isotropic span with two choices of final generator

Start with the first interval and two corrected intervals overlapping
in one coordinate. A third corrected interval or the final uncorrected
interval gives a different number of rows in every extension.
-/

namespace FJ.Combinatorics.PartialHadamards.FewRows
open FJ.Lattices.LongShadows

variable {m n l k : Nat} {e f x : IntVec n} {E : ModCode m n}

/-- A doubled indicator with an initial-block correction. -/
def marked (m l : Nat) (e : IntVec n) : IntVec n :=
  addInt (smulInt 2 (interval n l m)) e

theorem marked_dot (he : Correction m e) (hf : Correction m f) (hl : m ≤ l) (hk : m ≤ k) :
    dotI (marked m l e) (marked m k f) =
      4 * dotI (interval n l m) (interval n k m) + dotI e f := by
  rw [marked, marked, dotI_add_left, dotI_add_right, dotI_add_right, dotI_smul_left,
    dotI_smul_right, dotI_smul_left, dotI_smul_right, dotI_comm (interval _ _ _) f,
    hf.dot_later hl, he.dot_later hk]
  omega

theorem marked_self (he : Correction m e) (hl : m ≤ l) (hn : l+m ≤ n) :
    (m : Int) ∣ dotI (marked m l e) (marked m l e) := by
  rw [marked_dot he he hl hl, (interval_indicator _ _ _).dot_self, interval_sum hn]
  exact Int.dvd_add (Int.dvd_mul_left _ _) he.square

theorem marked_initial (he : Correction m e) (hl : m ≤ l) :
    dotI (marked m l e) (interval n 0 m) = 0 := by
  rw [marked, dotI_add_left, dotI_smul_left, he.dot_initial, dotI_comm, interval_dot_zero (by omega)]
  simp

theorem marked_ones (he : Correction m e) (hn : l+m ≤ n) :
    (m : Int) ∣ dotI (marked m l e) (ones n) := by
  rw [marked, dotI_add_left, dotI_smul_left, dotI_ones_right, dotI_ones_right,
    interval_sum hn, he.sum, Int.add_zero]
  exact Int.dvd_mul_left _ _

theorem marked_next (he : Correction m e) (hf : Correction m f)
    (hcross : (m : Int) ∣ dotI e f + 4)
    (hl : m ≤ l) (heq : l+m = k+1) (hk : l ≤ k) (hm : 0 < m) (hn : k < n) :
    (m : Int) ∣ dotI (marked m l e) (marked m k f) := by
  rw [marked_dot he hf hl (by omega), interval_dot_one heq hk hm hn, Int.mul_one, Int.add_comm]
  exact hcross

/-- Common generators. The fifth generator will be chosen separately. -/
def initial (m : Nat) (e f : IntVec n) : List (IntVec n) :=
  [ones n, interval n 0 m, marked m m e, marked m (2*m-1) f]

private theorem initial_orth (hn : n = 4*m) (hm : 5 ≤ m)
    (he : Correction m e) (hf : Correction m f) (hc : (m : Int) ∣ dotI e f + 4) :
    ∀ x ∈ initial m e f, ∀ y ∈ initial m e f, (m : Int) ∣ dotI x y := by
  have hoo : (m : Int) ∣ dotI (ones n) (ones n) := by
    rw [dotI_ones_left, sum_ones, hn, Int.natCast_mul]
    exact Int.dvd_mul_left _ _
  have hso : (m : Int) ∣ dotI (interval n 0 m) (ones n) := by
    rw [dotI_ones_right, interval_sum (by omega)]
    exact Int.dvd_refl _
  have hss : (m : Int) ∣ dotI (interval n 0 m) (interval n 0 m) := by
    rw [(interval_indicator _ _ _).dot_self, interval_sum (by omega)]
    exact Int.dvd_refl _
  have hpo := marked_ones (l := m) he (by omega)
  have hqo := marked_ones (l := 2*m-1) hf (by omega)
  have hps : (m : Int) ∣ dotI (marked m m e) (interval n 0 m) :=
    by rw [marked_initial he (by omega)]; exact Int.dvd_zero _
  have hqs : (m : Int) ∣ dotI (marked m (2*m-1) f) (interval n 0 m) :=
    by rw [marked_initial hf (by omega)]; exact Int.dvd_zero _
  have hpp := marked_self (l := m) he (by omega) (by omega)
  have hqq := marked_self (l := 2*m-1) hf (by omega) (by omega)
  have hpq := marked_next (l := m) (k := 2*m-1) he hf hc
    (by omega) (by omega) (by omega) (by omega) (by omega)
  simp only [initial, List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl) <;>
    first | assumption | rw [dotI_comm]; assumption

private theorem extend_initial (hn : n = 4*m) (hm : 5 ≤ m) (hodd : m%2=1)
    (he : Correction m e) (hf : Correction m f) (hc : (m : Int) ∣ dotI e f + 4)
    {z : IntVec n} (hz : (m : Int) ∣ dotI z z)
    (horth : ∀ y ∈ initial m e f, (m : Int) ∣ dotI z y) :
    ∃ E : ModCode m n, E.IsCode ∧ (∀ y ∈ initial m e f, y ∈ E) ∧ z ∈ E := by
  let F := z :: initial m e f
  have hiso : (rowSpan m F).IsIsotropic := by
    apply ModCode.span_isIsotropic
    intro x y hx hy
    rcases List.mem_cons.mp hx with rfl | hx' <;>
      rcases List.mem_cons.mp hy with rfl | hy'
    · exact hz
    · exact horth _ hy'
    · rw [dotI_comm]; exact horth _ hx'
    · exact initial_orth hn hm he hf hc _ hx' _ hy'
  have h1 : ones n ∈ F := by simp [F, initial]
  obtain ⟨E, hE, hle⟩ := hiso.exists_isCode hn hodd (mem_rowSpan m h1)
  exact ⟨E, hE, fun _ hy => hle (mem_rowSpan m (List.mem_cons_of_mem _ hy)),
    hle (mem_rowSpan m (List.mem_cons_self))⟩

/-- The extra interval overlaps the second corrected interval in one
position, and is disjoint from the first corrected interval. -/
theorem extend_third (hn : n = 4*m) (hm : 5 ≤ m) (hodd : m%2=1)
    (he : Correction m e) (hf : Correction m f) (hc : (m : Int) ∣ dotI e f + 4) :
    ∃ E : ModCode m n, E.IsCode ∧ (∀ y ∈ initial m e f, y ∈ E) ∧
      marked m (3*m-2) e ∈ E := by
  apply extend_initial hn hm hodd he hf hc (marked_self he (by omega) (by omega))
  simp only [initial, List.mem_cons, List.not_mem_nil, or_false]
  rintro y (rfl | rfl | rfl | rfl)
  · exact marked_ones he (by omega)
  · rw [marked_initial he (by omega)]
    exact Int.dvd_zero _
  · rw [dotI_comm, marked_dot he he (by omega) (by omega), interval_dot_zero (by omega),
      Int.mul_zero, Int.zero_add]
    exact he.square
  · rw [dotI_comm]
    exact marked_next hf he (by rw [dotI_comm]; exact hc)
      (by omega) (by omega) (by omega) (by omega) (by omega)

/-- The extra uncorrected interval is disjoint from both corrected intervals. -/
theorem extend_last (hn : n = 4*m) (hm : 5 ≤ m) (hodd : m%2=1)
    (he : Correction m e) (hf : Correction m f) (hc : (m : Int) ∣ dotI e f + 4) :
    ∃ E : ModCode m n, E.IsCode ∧ (∀ y ∈ initial m e f, y ∈ E) ∧
      interval n (3*m) m ∈ E := by
  apply extend_initial hn hm hodd he hf hc
  · rw [(interval_indicator _ _ _).dot_self, interval_sum (by omega)]
    exact Int.dvd_refl _
  · simp only [initial, List.mem_cons, List.not_mem_nil, or_false]
    rintro y (rfl | rfl | rfl | rfl)
    · rw [dotI_ones_right, interval_sum (by omega)]
      exact Int.dvd_refl _
    · rw [dotI_comm, interval_dot_zero (by omega)]
      exact Int.dvd_zero _
    · rw [dotI_comm, marked, dotI_add_left, dotI_smul_left, interval_dot_zero (by omega),
        he.dot_later (by omega), Int.mul_zero, Int.zero_add]
      exact Int.dvd_zero _
    · rw [dotI_comm, marked, dotI_add_left, dotI_smul_left, interval_dot_zero (by omega),
        hf.dot_later (by omega), Int.mul_zero, Int.zero_add]
      exact Int.dvd_zero _

end FJ.Combinatorics.PartialHadamards.FewRows
