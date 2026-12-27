import FJ.Combinatorics.PartialHadamards.ProductGenerators
import FJ.Combinatorics.PartialHadamards.ProductWalsh

/-!
# Sharp examples one and two lines from the simplest start

At each odd modulus at least five, examples with one, two or four lines
exhaust the possible counts at maximum deficit. The one- and two-line
examples give the two smallest positive gaps in the lower bound.
-/

namespace FJ.Combinatorics.PartialHadamards
open FJ.Lattices.LongShadows

namespace FewRows

variable {m n l : Nat} {e f x : IntVec n} {E : ModCode m n}

theorem shortest (hn : n = 4*m) (hm : 5 ≤ m) (hodd : m%2=1)
    (hE : E.IsCode) (h : ∀ y ∈ initial m e f, y ∈ E) : E.mu = m := by
  apply (hE.mu_eq_iff_indicator hn (by omega) hodd).mpr
  exact ⟨interval n 0 m, h _ (by simp [initial]), interval_indicator _ _ _, interval_sum (by omega)⟩

private theorem constant_marked (hn : n = 4*m) (hodd : m%2=1)
    (hE : E.IsCode) (hS : interval n 0 m ∈ E) (he : Correction m e)
    (hl : l+m ≤ n) (hz : marked m l e ∈ E) (hx : x ∈ E) (hs : IsSign x) :
    ∃ c : Int, (c = 1 ∨ c = -1) ∧ ∀ i, l ≤ i.val → i.val < l+m → x i = c := by
  obtain ⟨a, _, ha⟩ := (interval_indicator _ _ _).constant_on hodd
    (interval_sum (by omega)) hs (hE.orth hx hS)
  have he0 := he.dot_sign (x := x) (c := a) fun i hi => ha i (by simp [interval, hi])
  have hd := hE.orth hx hz
  rw [marked, dotI_add_right, dotI_smul_right, he0, Int.add_zero] at hd
  have hc : Nat.Coprime m 2 := by
    apply Nat.Coprime.symm
    rw [Nat.Coprime, Nat.gcd_rec, hodd, Nat.gcd_one_left]
  rw [Int.ofNat_dvd_left, Int.natAbs_mul] at hd
  have hd' : (m : Int) ∣ dotI x (interval n l m) :=
    Int.ofNat_dvd_left.mpr (hc.dvd_of_dvd_mul_left hd)
  obtain ⟨c, hc, h⟩ :=
    (interval_indicator _ _ _).constant_on hodd (interval_sum hl) hs hd'
  exact ⟨c, hc, fun i h₁ h₂ => h i (by simp [interval, h₁, h₂])⟩

private theorem constant_two (hn : n = 4*m) (hm : 5 ≤ m) (hodd : m%2=1)
    (he : Correction m e) (hf : Correction m f) (hE : E.IsCode)
    (h : ∀ y ∈ initial m e f, y ∈ E) (hx : x ∈ E) (hs : IsSign x) :
    ∃ c : Int, (c = 1 ∨ c = -1) ∧ ∀ i, m ≤ i.val → i.val < 3*m-1 → x i = c := by
  have hS : interval n 0 m ∈ E := h _ (by simp [initial])
  obtain ⟨a, ha, hp⟩ := constant_marked (l := m) hn hodd hE hS he
    (by omega) (h _ (by simp [initial])) hx hs
  obtain ⟨b, _, hq⟩ := constant_marked (l := 2*m-1) hn hodd hE hS hf
    (by omega) (h _ (by simp [initial])) hx hs
  let j : Fin n := ⟨2*m-1, by omega⟩
  have heq : a = b := (hp j (by dsimp [j]; omega) (by dsimp [j]; omega)).symm.trans
    (hq j (by dsimp [j]; omega) (by dsimp [j]; omega))
  refine ⟨a, ha, fun i hi hi' => ?_⟩
  by_cases hi'' : i.val < m+m
  · exact hp i hi hi''
  · exact (hq i (by omega) (by omega)).trans heq.symm

/-- The union of the three overlapping intervals contains `3m-2` coordinates,
so no balanced sign survives. -/
theorem one_line (hn : n = 4*m) (hm : 5 ≤ m) (hodd : m%2=1)
    (he : Correction m e) (hf : Correction m f) (hE : E.IsCode)
    (h : ∀ y ∈ initial m e f, y ∈ E) (hr : marked m (3*m-2) e ∈ E) : E.t = 1 := by
  have hsub : rows E ⊆ [ones n] := by
    intro x hrow
    by_cases hne : x = ones n
    · simp [hne]
    have hx := (mem_rows.mp hrow).1
    have hS : interval n 0 m ∈ E := h _ (by simp [initial])
    obtain ⟨a, ha, hab⟩ := constant_two hn hm hodd he hf hE h hx.1 hx.2.1
    obtain ⟨b, _, hr'⟩ := constant_marked hn hodd hE hS he (by omega) hr hx.1 hx.2.1
    let j : Fin n := ⟨3*m-2, by omega⟩
    have heq : a = b := (hab j (by dsimp [j]; omega) (by dsimp [j]; omega)).symm.trans
      (hr' j (by dsimp [j]; omega) (by dsimp [j]; omega))
    have hconst : ∀ i, interval n m (3*m-2) i = 1 → x i = a := by
      intro i hi
      have hi' : m ≤ i.val ∧ i.val < m+(3*m-2) := by simpa [interval] using hi
      by_cases hj : i.val < 3*m-1
      · exact hab i hi'.1 hj
      · exact (hr' i (by omega) (by omega)).trans heq.symm
    have hzero := hE.rows_orth hn (by omega) hodd hrow hE.ones_mem_rows hne
    exact (dot_ne_zero (show IsIndicator (ones n) from fun _ => Or.inr rfl)
      (interval_indicator n m (3*m-2)) (fun _ _ => rfl)
      (by rw [sum_ones, interval_sum (by omega)]; omega) hx.2.1 ha hconst hzero).elim
  have hle := (rows_nodup E).length_le_of_subset hsub
  have hpos := List.length_pos_iff.mpr (List.ne_nil_of_mem hE.ones_mem_rows)
  unfold ModCode.t
  rw [List.length_singleton] at hle
  omega

/-- The initial and final indicators give a balanced sign. A further
row would have to be balanced on the middle `2m` positions, where it
is constant except possibly at one position. -/
theorem two_lines (hn : n = 4*m) (hm : 5 ≤ m) (hodd : m%2=1)
    (he : Correction m e) (hf : Correction m f) (hE : E.IsCode)
    (h : ∀ y ∈ initial m e f, y ∈ E) (ht : interval n (3*m) m ∈ E) : E.t = 2 := by
  let a := interval n m (2*m)
  have hsum : sumFinInt a = ((2*m : Nat) : Int) := interval_sum (by omega)
  have ha : a ∈ E := by
    have hS : interval n 0 m ∈ E := h _ (by simp [initial])
    have heq : a = subInt (subInt (ones n) (interval n 0 m)) (interval n (3*m) m) := by
      funext i
      simp only [a, subInt, ones, interval]
      split <;> split <;> split <;> omega
    exact heq.symm ▸ E.sub_mem (E.sub_mem hE.ones_mem hS) ht
  let y := negInt (indicatorSign a)
  have hy : sumFinInt y = 0 := by
    unfold y negInt
    rw [sumFinInt_neg, indicatorSign_sum, hsum]
    omega
  have hrow : y ∈ rows E := by
    refine mem_rows.mpr ⟨⟨E.neg_mem (hE.indicatorSign_mem ha),
      (interval_indicator _ _ _).sign.neg, Or.inl hy⟩, ?_⟩
    intro i hi
    have h0 : a i = 0 := by simp [a, interval, hi, show ¬m ≤ 0 by omega]
    simp [y, negInt, indicatorSign, subInt, smulInt, h0, ones]
  have hne : ones n ≠ y := by
    intro h
    have h' := sum_ones n
    rw [h, hy] at h'
    omega
  have hperm : (rows E).Perm [ones n, y] := by
    apply (List.perm_ext_iff_of_nodup (rows_nodup E) (by simp [hne])).mpr
    intro x
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro hx
      by_cases hxo : x = ones n
      · exact Or.inl hxo
      by_cases hxy : x = y
      · exact Or.inr hxy
      have ho := hE.rows_orth hn (by omega) hodd hx hE.ones_mem_rows hxo
      have ht' := hE.rows_orth hn (by omega) hodd hx hrow hxy
      unfold y indicatorSign at ht'
      rw [dotI_neg_right, dotI_sub_right, dotI_smul_right, ho] at ht'
      have hs := (mem_rows.mp hx).1
      obtain ⟨c, hc, hconst⟩ := constant_two hn hm hodd he hf hE h hs.1 hs.2.1
      have hsub : ∀ i, interval n m (2*m-1) i = 1 → a i = 1 := by
        intro i hi
        simp [interval, a] at hi ⊢
        omega
      have heq : ∀ i, interval n m (2*m-1) i = 1 → x i = c := by
        intro i hi
        simp [interval] at hi
        exact hconst i (by omega) (by omega)
      have hd := dot_ne_zero (interval_indicator _ _ _) (interval_indicator _ _ _) hsub
        (by rw [hsum, interval_sum (by omega)]; omega) hs.2.1 hc heq
      exact (hd (by change dotI x a = 0; omega)).elim
    · rintro (rfl | rfl)
      · exact hE.ones_mem_rows
      · exact hrow
  exact hperm.length_eq

end FewRows

open FewRows

/-- The smallest positive slack in the lower bound is realized by a
two-line code of every prescribed deficit at least two. -/
theorem exists_gap_two (d : Nat) (hd : 2 ≤ d) :
    ∃ E : ModCode (2*d+1) (4*(2*d+1)),
      E.IsCode ∧ E.t = 2 ∧ E.mu = 2*d+1 ∧ E.d = d ∧ E.r = 8*d+2 := by
  have hm : 5 ≤ 2*d+1 := by omega
  have hodd : (2*d+1)%2=1 := by omega
  obtain ⟨e, f, he, hf, hc⟩ := exists_corrections rfl hm hodd
  obtain ⟨E, hE, h, ht⟩ := extend_last rfl hm hodd he hf hc
  have ht' := two_lines rfl hm hodd he hf hE h ht
  have hmu := shortest rfl hm hodd hE h
  have := (hE.max_deficit_iff rfl (by omega) hodd).mpr hmu
  have := hE.t_add_r rfl (by omega) hodd
  exact ⟨E, hE, ht', hmu, by omega, by omega⟩

/-- A one-line code of maximum deficit at every odd modulus at least five. -/
theorem exists_gap_three (d : Nat) (hd : 2 ≤ d) :
    ∃ E : ModCode (2*d+1) (4*(2*d+1)),
      E.IsCode ∧ E.t = 1 ∧ E.mu = 2*d+1 ∧ E.d = d ∧ E.r = 8*d+3 := by
  have hm : 5 ≤ 2*d+1 := by omega
  have hodd : (2*d+1)%2=1 := by omega
  obtain ⟨e, f, he, hf, hc⟩ := exists_corrections rfl hm hodd
  obtain ⟨E, hE, h, hr⟩ := extend_third rfl hm hodd he hf hc
  have ht := one_line rfl hm hodd he hf hE h hr
  have hmu := shortest rfl hm hodd hE h
  have := (hE.max_deficit_iff rfl (by omega) hodd).mpr hmu
  have := hE.t_add_r rfl (by omega) hodd
  exact ⟨E, hE, ht, hmu, by omega, by omega⟩

/-- Complete list of attainable row counts at the smallest width for a
fixed deficit `d ≥ 2`. -/
theorem max_deficit_counts (d t : Nat) (hd : 2 ≤ d) :
    (∃ E : ModCode (2*d+1) (4*(2*d+1)), E.IsCode ∧ E.d = d ∧ E.t = t) ↔
      t = 1 ∨ t = 2 ∨ t = 4 := by
  constructor
  · rintro ⟨E, hE, h, rfl⟩
    exact hE.t_at_max_deficit rfl (by omega) (by omega) (by omega)
  · rintro (rfl | rfl | rfl)
    · obtain ⟨E, he, ht, _, hm, _⟩ := exists_gap_three d hd
      exact ⟨E, he, hm, ht⟩
    · obtain ⟨E, he, ht, _, hm, _⟩ := exists_gap_two d hd
      exact ⟨E, he, hm, ht⟩
    · obtain ⟨E, he, ht, _, hm, _⟩ := exists_lower_endpoint d (by omega)
      exact ⟨E, he, hm, ht⟩

end FJ.Combinatorics.PartialHadamards
