import FJ.CodingTheory.BinaryShadows.CharacterReduction
import FJ.CodingTheory.BinaryShadows.SimplexSum

/-!
## Sharp signed support bounds

For `q ≥ 2` equality on the supporting line of slope `2^q` is equivalent
to a direct sum of punctured spaces of dimensions `q` and `q + 1`, with
coefficients given by a single character. In particular this describes
all minima of the balanced bound in rank at least twice the excess.
-/
namespace FJ.BinaryShadows

open Classical
noncomputable section

variable {n : Nat} {V U : Code n} {a : Word n → Int}

/-- A twisted simplex sum with specified allowed dimensions. The dimension
identity expresses directness, and `simplexSigns_iff` gives the support and
the signs separately. -/
def SignedSimplexSum (allowed : Nat → Prop) (E : Nat) (V : Code n) (a : Word n → Int) : Prop :=
  ∃ (Us : List (Code n)) (mu : Word n),
    Us.length = E ∧ (∀ U ∈ Us, Linear U ∧ allowed (dim U)) ∧
    sumSubList Us = V ∧ (Us.map dim).sum = dim V ∧ a = simplexSigns Us mu

theorem SignedSimplexSum.minimum {allowed : Nat → Prop} {E : Nat}
    (h : SignedSimplexSum allowed E V a) (hp : ∀ d, allowed d → 0 < d) :
    (∀ lam, -(E : Int) ≤ charSum a lam) ∧ (∃ lam, charSum a lam = -(E : Int)) := by
  obtain ⟨Us, mu, rfl, hL, rfl, hd, rfl⟩ := h
  exact simplexSigns_min (fun U hU => (hL U hU).1) hd.symm
    (fun U hU => hp _ (hL U hU).2) mu

theorem SignedSimplexSum.empty {allowed : Nat → Prop}
    (hV : Linear V) (ha0 : a (zero n) = 0)
    (hspan : ∀ u, V u ↔ span (fun x => a x ≠ 0) u)
    (hd : dim V = 0) : SignedSimplexSum allowed 0 V a := by
  have h0 := (dim_eq_zero_iff hV).mp hd
  refine ⟨[], zero n, rfl, by simp, ?_, hd.symm, ?_⟩
  · funext u
    exact propext ⟨by rintro rfl; exact hV.zero_mem, h0 u⟩
  · funext u
    have hu : a u = 0 := Classical.byContradiction fun h =>
      h ((h0 u ((hspan u).mpr (.mem h))) ▸ ha0)
    simp [simplexSigns, simplexSupport, hu]

/-- Restrict the coefficients to the complement of a block in the support. -/
def offBlock (a : Word n → Int) (U : Code n) (u : Word n) : Int :=
  if U u then 0 else a u

def onBlock (a : Word n → Int) (U : Code n) (u : Word n) : Int :=
  if U u then a u else 0

def remainingSpace (a : Word n → Int) (U : Code n) : Code n :=
  span (fun u => a u ≠ 0 ∧ ¬U u)

theorem remainingSpace_linear (a : Word n → Int) (U : Code n) :
    Linear (remainingSpace a U) := linear_span _

theorem offBlock_ne_zero (a : Word n → Int) (U : Code n) (u : Word n) :
    offBlock a U u ≠ 0 ↔ a u ≠ 0 ∧ ¬U u := by
  by_cases hu : U u <;> simp [offBlock, hu]

theorem offBlock_span (a : Word n → Int) (U : Code n) (u : Word n) :
    remainingSpace a U u ↔ span (fun x => offBlock a U x ≠ 0) u := by
  simp only [remainingSpace, offBlock_ne_zero]

/-- The nonzero points of `U` occur in the support and span a complement
to the other support points. -/
structure SimplexFactor (a : Word n → Int) (V U : Code n) : Prop where
  linear : Linear U
  full : ∀ u, U u → u ≠ zero n → a u ≠ 0
  disjoint : ∀ u, U u → remainingSpace a U u → u = zero n
  total : addSub U (remainingSpace a U) = V

namespace SimplexFactor

theorem rank (h : SimplexFactor a V U) :
    dim V = dim U + dim (remainingSpace a U) := by
  rw [← h.total, dim_direct h.linear (remainingSpace_linear _ _) h.disjoint]

theorem count (h : SimplexFactor a V U) (ha0 : a (zero n) = 0) :
    card (fun x => a x ≠ 0) =
      (2 ^ dim U - 1) + card (fun x => offBlock a U x ≠ 0) := by
  rw [← card_nonzero h.linear]
  apply card_split
  · intro u
    rw [offBlock_ne_zero]
    by_cases hu : U u
    · simp [hu]
      exact ⟨fun hx he => hx (he ▸ ha0), h.full u hu⟩
    · simp [hu]
  · exact fun u hx hy => ((offBlock_ne_zero _ _ _).mp hy).2 hx.1

theorem split (h : SimplexFactor a V U) (lam mu : Word n) :
    ∃ theta, charSum a theta = charSum (onBlock a U) lam + charSum (offBlock a U) mu := by
  apply charSum_glue h.linear (remainingSpace_linear _ _) h.disjoint
  · intro u
    by_cases hu : U u <;> simp [onBlock, offBlock, hu]
  · intro u hu
    exact Classical.byContradiction fun hnot => hu (by simp [onBlock, hnot])
  · exact fun u hu => .mem ((offBlock_ne_zero _ _ _).mp hu)

theorem bound_tail (h : SimplexFactor a V U) (ha0 : a (zero n) = 0)
    (hd : 0 < dim U) {k : Nat} (hE : ∀ lam, -((k + 1 : Nat) : Int) ≤ charSum a lam) :
    ∀ lam, -(k : Int) ≤ charSum (offBlock a U) lam := by
  obtain ⟨u, hu, hu0⟩ : ∃ u, U u ∧ u ≠ zero n := by
    apply card_pos.mp
    rw [card_nonzero h.linear]
    have : 2 ^ 1 ≤ 2 ^ dim U := Nat.pow_le_pow_right (by decide) hd
    omega
  have hn : onBlock a U u ≠ 0 := by simpa [onBlock, hu] using h.full _ hu hu0
  obtain ⟨x, hx⟩ := charSum_neg (by simp [onBlock, ha0]) hn
  intro lam
  obtain ⟨theta, he⟩ := h.split x lam
  have := hE theta
  omega

/-- The tail attains its minimum, leaving excess at most one on the
split block. Fourier rigidity determines its signs. -/
theorem prepend {allowed : Nat → Prop} {k : Nat} (h : SimplexFactor a V U)
    (ha0 : a (zero n) = 0) (hE : ∀ lam, -((k + 1 : Nat) : Int) ≤ charSum a lam)
    (hp : ∀ d, allowed d → 0 < d) (hd : allowed (dim U))
    (ht : SignedSimplexSum allowed k (remainingSpace a U) (offBlock a U)) :
    SignedSimplexSum allowed (k + 1) V a := by
  obtain ⟨lam, he⟩ := (ht.minimum hp).2
  have hb (x : Word n) : -1 ≤ charSum (onBlock a U) x := by
    obtain ⟨theta, ht'⟩ := h.split x lam
    have := hE theta
    omega
  obtain ⟨mu, hmu⟩ := charSum_one_rigid (by simp [onBlock, ha0]) hb
  obtain ⟨Us, nu, hlen, hL, hsum, hrank, hs⟩ := ht
  obtain ⟨theta, h₁, h₂⟩ := glue_characters h.linear (remainingSpace_linear _ _) h.disjoint mu nu
  refine ⟨U :: Us, theta, by simp [hlen], List.forall_mem_cons.mpr ⟨⟨h.linear, hd⟩, hL⟩,
    by rw [sumSubList, hsum, h.total], by rw [List.map_cons, List.sum_cons, hrank, h.rank], ?_⟩
  obtain ⟨hsupp, hsign⟩ := simplexSigns_iff.mp hs
  apply simplexSigns_iff.mpr
  constructor
  · intro u
    rw [simplexSupport_cons, ← hsupp u, offBlock_ne_zero]
    by_cases hu : U u
    · simp [hu]
      exact ⟨fun hx he => hx (he ▸ ha0), h.full u hu⟩
    · simp [hu]
  · intro u hu
    by_cases huU : U u
    · rw [h₁ u huU]
      simpa [onBlock, huU] using hmu u (by simpa [onBlock, huU] using hu)
    · rw [h₂ u (.mem ⟨hu, huU⟩)]
      simpa [offBlock, huU] using hsign u ((offBlock_ne_zero _ _ _).mpr ⟨hu, huU⟩)

end SimplexFactor

/-- Signed equality on every line of slope `2^q` for `q ≥ 2`, in both
directions. The excess can be given as an upper bound. -/
theorem excess_line_eq_iff (hV : Linear V) (a : Word n → Int) (ha0 : a (zero n) = 0)
    (hspan : ∀ u, V u ↔ span (fun x => a x ≠ 0) u)
    {q E : Nat} (hq : 2 ≤ q) :
    ((∀ lam, -(E : Int) ≤ charSum a lam) ∧
      2 ^ q * dim V = card (fun x => a x ≠ 0) + simplexPenalty q * E) ↔
      SignedSimplexSum (fun d => d = q ∨ d = q + 1) E V a := by
  have hp : ∀ d, d = q ∨ d = q + 1 → 0 < d := by omega
  constructor
  · rintro ⟨hE, heq⟩
    induction E generalizing V a with
    | zero =>
      have hd : dim V = 0 := by
        obtain ⟨ds, hlen, hsum, _⟩ :=
          excess_partition hV a ha0 (fun u hu => (hspan u).mpr (.mem hu)) hspan hE
        have hnil := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
        simpa [hnil] using hsum.symm
      exact SignedSimplexSum.empty hV ha0 hspan hd
    | succ k ih =>
      obtain ⟨U, hU, hd, hfull, hdisj, hsum⟩ := excess_pivot hV a ha0 hspan hq hE heq
      have h : SimplexFactor a V U := ⟨hU, hfull, hdisj, hsum⟩
      apply h.prepend ha0 hE hp hd
      apply ih (remainingSpace_linear _ _) _ (by simp [offBlock, ha0]) (offBlock_span _ _)
        (h.bound_tail ha0 (hp _ hd) hE)
      have := (simplex_line q (dim U)).2.mpr hd
      rw [h.rank, Nat.mul_add, h.count ha0, Nat.mul_succ] at heq
      omega
  · intro h
    refine ⟨(h.minimum hp).1, ?_⟩
    obtain ⟨Us, mu, rfl, hL, rfl, hd, rfl⟩ := h
    have hline := (simplex_line_sum q (Us.map dim)).2.mpr (by
      intro d hmem
      obtain ⟨U, hu, rfl⟩ := List.mem_map.mp hmem
      exact (hL U hu).2)
    rw [card_eq (simplexSigns_ne_zero Us mu), card_simplexSupport (fun U hU => (hL U hU).1) hd.symm]
    rwa [hd, List.length_map] at hline

/-- Classification of all support minima in the balanced high-rank range. -/
theorem excess_cost_eq_iff (hV : Linear V) (a : Word n → Int) (ha0 : a (zero n) = 0)
    (hspan : ∀ u, V u ↔ span (fun x => a x ≠ 0) u)
    {E : Nat} (hE : 0 < E) (hr : 2 * E ≤ dim V) :
    ((∀ lam, -(E : Int) ≤ charSum a lam) ∧ simplexCost (dim V) E = card (fun x => a x ≠ 0)) ↔
      SignedSimplexSum (fun d => d = dim V / E ∨ d = dim V / E + 1) E V a := by
  have hq := (Nat.le_div_iff_mul_le hE).mpr hr
  rw [← excess_line_eq_iff hV a ha0 hspan hq, ← simplexCost_line]
  simp

/-- Lemma 3.1 (equality part): when `dim V = 4k`, `|A| = 15k`, `E ≤ k`, and `a = 1` on `A`,
`V` decomposes as a direct sum of `k` four-dimensional subspaces whose nonzero vectors are `A`. -/
theorem excess_equality {r : Nat} : ∀ (k : Nat) {V : Code r}, Linear V →
    ∀ (a : Word r → Int), a (zero r) = 0 →
    (∀ u, a u ≠ 0 → V u) →
    (∀ u, V u ↔ span (fun x => a x ≠ 0) u) →
    (∀ u, a u ≠ 0 → a u = 1) →
    dim V = 4 * k →
    card (fun u => a u ≠ 0) = 15 * k →
    (∀ lam : Word r, -(k : Int) ≤ charSum a lam) →
    ∃ Us : List (Code r),
      Us.length = k ∧
      (∀ U ∈ Us, Linear U ∧ dim U = 4 ∧ ∀ u, U u → V u) ∧
      (∀ u, a u ≠ 0 ↔ ∃ U ∈ Us, U u ∧ u ≠ zero r) ∧
      (∀ u, sumSubList Us u ↔ V u) ∧
      dim (sumSubList Us) = 4 * k := by
  intro k V hV a ha0 _ hspan _ hdim hcard hE
  have he : 2 ^ 3 * dim V = card (fun x => a x ≠ 0) + simplexPenalty 3 * k := by
    change 8 * dim V = _ + 17 * k
    omega
  obtain ⟨Us, mu, hlen, hL, hsum, hd, hs⟩ :=
    (excess_line_eq_iff hV a ha0 hspan (by decide : 2 ≤ 3)).mp ⟨hE, he⟩
  have all₄ (ds : List Nat) (hle : ∀ d ∈ ds, d ≤ 4) :
      ds.sum ≤ 4 * ds.length ∧ (ds.sum = 4 * ds.length → ∀ d ∈ ds, d = 4) := by
    induction ds with
    | nil => simp
    | cons d ds ih =>
      obtain ⟨hd, ht⟩ := List.forall_mem_cons.mp hle
      obtain ⟨h₁, h₂⟩ := ih ht
      simp only [List.sum_cons, List.length_cons, List.forall_mem_cons]
      exact ⟨by omega, fun h => ⟨by omega, h₂ (by omega)⟩⟩
  have hall := (all₄ (Us.map dim) (by
    intro d hmem
    obtain ⟨U, hu, rfl⟩ := List.mem_map.mp hmem
    have := (hL U hu).2
    omega)).2 (by rw [hd, hdim, List.length_map, hlen])
  refine ⟨Us, hlen, ?_, (simplexSigns_iff.mp hs).1, by rw [hsum]; simp, by rw [hsum, hdim]⟩
  intro U hU
  refine ⟨(hL U hU).1, hall _ (List.mem_map.mpr ⟨U, hU, rfl⟩), ?_⟩
  rw [← hsum]
  exact fun _ hu => mem_sumSubList (fun W hW => (hL W hW).1) hU hu

end
end FJ.BinaryShadows
