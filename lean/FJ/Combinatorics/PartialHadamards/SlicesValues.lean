import FJ.Combinatorics.PartialHadamards.SlicesFactor

/-!
# Resolving the two possible column values

One balanced row gives weights of sum 28 annihilating the local
coordinates. Evaluating the same relation at a fixed outside column
shows that both signs have equal weight. Thus two possible values of
the local vector must be opposite.
-/
namespace FJ.Combinatorics.PartialHadamards.Slices

open FJ.Lattices.LongShadows OuterDesign.Separation

variable {N u c : Nat} {D : OuterDesign 27 u N} {δ x : IntVec (N*27)}
  {B : Fin N → ModCode 7 28} {R : D.Lift δ B x c} {P : Fin N → Prop}

theorem weighted_zero (R : D.Lift δ B x c) (hcomp : ∀ i, ¬P i → (B i).t = 28)
    {y : IntVec 28} (hy : y 0 = 1) (hm : ∀ i, P i → IsRow (B i) y) (i : Fin N) :
    sumFinInt (fun z => (1 - y z.succ) * R.g z i) = 0 := by
  by_cases hi : P i
  · have ho := R.orth i y (hm i hi)
    rw [dotI, sumFinInt_succ, hy, Int.mul_one] at ho
    have hg := R.gamma_sum i
    change R.f i 0 = _ at hg
    rw [hg, ← sumFinInt_add] at ho
    refine Eq.trans (sumFinInt_congr ?_) ho
    intro z
    unfold OuterDesign.Lift.g
    grind
  · apply sumFinInt_zero
    intro z
    simp [OuterDesign.Lift.g, R.support hcomp i hi, zeroInt]

private theorem weighted_column (R : D.Lift δ B x c) (j : Fin N)
    (hx : linCombInt R.gamma D.X j = 0) {t : IntVec 27}
    (ht : ∀ i, sumFinInt (fun z => t z * R.g z i) = 0) :
    sumFinInt (fun z => t z * R.slice z j) = 0 := by
  apply Int.eq_of_mul_eq_mul_left (show (c : Int) ≠ 0 by have := R.hc; omega)
  rw [Int.mul_zero, ← sumFinInt_mul_left]
  have he (z : Fin 27) : c * (t z * R.slice z j) =
      sumFinInt (fun i => (t z * R.g z i) * D.Y i j) := by
    have h := congrFun (R.coordinates z) j
    rw [addInt, hx, Int.zero_add, smulInt] at h
    rw [Int.mul_left_comm, ← h, linCombInt, ← sumFinInt_mul_left]
    exact sumFinInt_congr fun _ => (Int.mul_assoc _ _ _).symm
  rw [sumFinInt_congr he, sumFinInt_swap]
  apply sumFinInt_zero
  intro i
  rw [sumFinInt_mul_right, ht, Int.zero_mul]

private theorem both_values {t ε : IntVec 27} (hs : IsSign ε) (ht : sumFinInt t = 28)
    (hz : sumFinInt (fun z => t z * ε z) = 0) :
    (∃ z, ε z = 1) ∧ ∃ z, ε z = -1 := by
  constructor
  · apply Classical.byContradiction
    intro hn
    have he (z) : ε z = -1 := (hs z).resolve_left fun h => hn ⟨z, h⟩
    simp only [he, sumFinInt_mul_right, ht] at hz
    omega
  · apply Classical.byContradiction
    intro hn
    have he (z) : ε z = 1 := (hs z).resolve_right fun h => hn ⟨z, h⟩
    simp only [he, Int.mul_one] at hz
    exact (by decide : (28 : Int) ≠ 0) (ht.symm.trans hz)

private theorem opposite {t ε : IntVec 27} {g : Fin 27 → IntVec N}
    (hs : IsSign ε) (ht : sumFinInt t = 28)
    (hz : sumFinInt (fun z => t z * ε z) = 0)
    (hg : ∀ i, sumFinInt (fun z => t z * g z i) = 0)
    (he : ∀ z z', ε z = ε z' → g z = g z')
    {p m} (hp : ε p = 1) (hm : ε m = -1) (i : Fin N) :
    g m i = -g p i := by
  have hh (z) : 2 * (t z * g z i) =
      t z * (g p i + g m i) + t z * ε z * (g p i - g m i) := by
    rcases hs z with h | h
    · rw [he z p (h.trans hp.symm), h]; grind
    · rw [he z m (h.trans hm.symm), h]; grind
  have h := sumFinInt_congr hh
  rw [sumFinInt_mul_left, hg, sumFinInt_add, sumFinInt_mul_right,
    sumFinInt_mul_right, ht, hz] at h
  omega

theorem sign_odd {ε : IntVec 27} (hs : IsSign ε) : sumFinInt ε % 2 = 1 := by
  rw [← dotI_self_mod_two, hs.dot_self]
  decide

theorem sign_lt {ε : IntVec 27} (hs : IsSign ε) {m} (hm : ε m = -1) :
    sumFinInt ε < 27 := by
  have hl (z) : ε z ≤ 1 - 2 * unitInt m z := by
    by_cases hz : z = m
    · simp [hz, hm, unitInt]
    · have h := hs z
      simp only [unitInt, if_neg hz]
      omega
  have h := sum_mono hl
  rw [sumFinInt_sub, sum_const, sumFinInt_mul_left, sum_unit] at h
  omega

/-- Choose the orientation with positive sign sum. -/
private theorem orient {t ε : IntVec 27} {g : Fin 27 → IntVec N}
    (hs : IsSign ε) (ht : sumFinInt t = 28)
    (hz : sumFinInt (fun z => t z * ε z) = 0)
    (hg : ∀ i, sumFinInt (fun z => t z * g z i) = 0)
    (he : ∀ z z', ε z = ε z' → g z = g z') :
    ∃ e : IntVec 27, IsSign e ∧ 0 < sumFinInt e ∧
      ∃ p m, e p = 1 ∧ e m = -1 ∧ ∀ z, g z = smulInt (e z) (g p) := by
  obtain ⟨⟨p, hp⟩, ⟨m, hm⟩⟩ := both_values hs ht hz
  have ho := opposite hs ht hz hg he hp hm
  by_cases h : 0 < sumFinInt ε
  · refine ⟨ε, hs, h, p, m, hp, hm, ?_⟩
    intro z
    funext i
    rcases hs z with hz | hz
    · rw [he z p (hz.trans hp.symm), smulInt, hz, Int.one_mul]
    · rw [he z m (hz.trans hm.symm), smulInt, hz, ho]
      simp
  · have he' : 0 < sumFinInt (negInt ε) := by
      unfold negInt
      rw [sumFinInt_neg]
      have := sign_odd hs
      omega
    refine ⟨_, hs.neg, he', m, p, by simp [negInt, hm], by simp [negInt, hp], ?_⟩
    intro z
    funext i
    rcases hs z with hz | hz
    · rw [he z p (hz.trans hp.symm), smulInt, negInt, hz, ho]
      grind
    · rw [he z m (hz.trans hm.symm), smulInt, negInt, hz]
      simp

theorem signed_values (R : D.Lift δ B x c) (hcomp : ∀ i, ¬P i → (B i).t = 28)
    (hy : ∃ y : IntVec 28, y 0 = 1 ∧ sumFinInt y = 0 ∧ ∀ i, P i → IsRow (B i) y)
    (j : Fin N) (hx : linCombInt R.gamma D.X j = 0)
    (he : ∀ z z', R.slice z j = R.slice z' j → R.g z = R.g z') :
    ∃ e : IntVec 27, IsSign e ∧ 0 < sumFinInt e ∧
      ∃ p m, e p = 1 ∧ e m = -1 ∧ ∀ z, R.g z = smulInt (e z) (R.g p) := by
  obtain ⟨y, hy, hz, hm⟩ := hy
  let t : IntVec 27 := fun z => 1 - y z.succ
  have ht : sumFinInt t = 28 := by
    rw [sumFinInt_succ, hy] at hz
    unfold t
    rw [sumFinInt_sub, sum_const]
    omega
  have hg : ∀ i, sumFinInt (fun z => t z * R.g z i) = 0 :=
    weighted_zero R hcomp hy hm
  exact orient (ε := fun z => R.slice z j) (fun z => R.slice_sign z j)
    ht (weighted_column R j hx hg) hg he

end FJ.Combinatorics.PartialHadamards.Slices
