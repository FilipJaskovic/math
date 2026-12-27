import FJ.Combinatorics.PartialHadamards.DesignCertificates

/-!
# Row independence under column growth

Projection away from the constants kills the first summand in a block.
This gives a general propagation theorem, both for the fixed core at
width 20 and for primes coprime to the core order at width 28.
-/
namespace FJ.Combinatorics.PartialHadamards

open FJ.Lattices.LongShadows

variable {N q u r s p : Nat}

namespace RowSelection

def prod (I : RowSelection N r) (J : RowSelection q s) : RowSelection (N*q) (r*s) where
  rows x := pairIndex (I.rows (outerIndex x)) (J.rows (innerIndex x))
  inj i j h := by
    obtain ⟨ho, hi⟩ := pairIndex_inj.mp h
    have e : pairIndex (outerIndex i) (innerIndex i) = pairIndex (outerIndex j) (innerIndex j) :=
      pairIndex_inj.mpr ⟨I.inj _ _ ho, J.inj _ _ hi⟩
    simpa only [pairIndex_outer_inner] using e

@[simp] theorem prod_rows (I : RowSelection N r) (J : RowSelection q s)
    (i : Fin r) (a : Fin s) :
    (I.prod J).rows (pairIndex i a) = pairIndex (I.rows i) (J.rows a) := by
  simp [prod]

def dropLast (s : Nat) : RowSelection (s+1) s where
  rows i := i.castSucc
  inj _ _ h := Fin.ext (congrArg (@Fin.val (s+1)) h)

def take (I : RowSelection N r) {d : Nat} (hd : d ≤ r) : RowSelection N d where
  rows i := I.rows (i.castLE hd)
  inj _ _ h := Fin.ext (congrArg (@Fin.val r) (I.inj _ _ h))

theorem sum_support (I : RowSelection N r) (f : IntVec N) (hs : ∀ i, ¬I.pred i → f i = 0) :
    sumFinInt f = sumFinInt (fun i => f (I.rows i)) := by
  have he (j : Fin N) : f j = sumFinInt (fun i => if j = I.rows i then f j else 0) := by
    by_cases h : I.pred j
    · obtain ⟨k, rfl⟩ := h
      symm
      refine Eq.trans ?_ (sumFinInt_single k (fun _ => f (I.rows k)))
      apply sumFinInt_congr
      intro i
      by_cases hi : i = k
      · simp [hi]
      · simp [hi, show I.rows k ≠ I.rows i from fun e => hi (I.inj i k e.symm)]
    · rw [hs j h]
      exact (sumFinInt_zero _ (fun _ => by simp)).symm
  rw [sumFinInt_congr he, sumFinInt_swap]
  exact sumFinInt_congr fun i => sumFinInt_single (I.rows i) f

end RowSelection

theorem OuterDesign.IndexedIndependent.independentMod {D : OuterDesign q u N}
    {I : RowSelection N r} (h : D.IndexedIndependent I p) : D.IndependentMod I.pred p := by
  intro z hz hy i
  by_cases hi : I.pred i
  · obtain ⟨k, rfl⟩ := hi
    apply h (fun t => z (I.rows t)) _ k
    intro j
    have := hy j
    rw [linCombInt, I.sum_support _ (fun a ha => by rw [hz a ha, Int.zero_mul])] at this
    exact this
  · rw [hz i hi]
    exact Int.dvd_zero _

/-- No selected row combination is constant modulo `p`, except the trivial one. -/
def SkewCore.ProjectedIndependent (K : SkewCore q) (J : RowSelection q s) (p : Nat) : Prop :=
  ∀ c : Int, ∀ w : IntVec s, (∀ k, (p : Int) ∣ c + linCombInt w (fun a => K.Q (J.rows a)) k) →
    ∀ a, (p : Int) ∣ w a

theorem ProjectedRows.independent {K : SkewCore q} (C : ProjectedRows K p s) :
    K.ProjectedIndependent C.I p := by
  intro c w h
  apply C.rank w
  intro j
  have hd := Int.dvd_sub (h j) (h C.base)
  rw [show ∀ x y : Int, c + x - (c + y) = x - y from fun x y => by omega] at hd
  simpa only [linCombInt, Int.mul_sub, sumFinInt_sub] using hd

theorem SkewCore.projected_dropLast (K : SkewCore (s+1)) (h : Nat.Coprime p (s+1)) :
    K.ProjectedIndependent (RowSelection.dropLast s) p := by
  intro c w hw
  have hd (i : Fin (s+1)) :
      (p : Int) ∣ sumFinInt (fun a => w a * (if a.castSucc = i then ((s+1 : Nat) : Int) else 0)) -
        sumFinInt w := by
    have he : (p : Int) ∣ dotI (addInt (smulInt c (ones (s+1)))
        (linCombInt w (fun a => K.Q a.castSucc))) (K.Q i) := by
      apply OuterDesign.Separation.sum_dvd
      intro j
      apply Int.dvd_mul_of_dvd_left
      rw [addInt, smulInt, ones, Int.mul_one]
      exact hw j
    simp only [dotI_add_left, dotI_smul_left, dotI_ones_left, K.rowSum, Int.mul_zero,
      Int.zero_add, dotI_linComb_left, K.gram, Int.mul_sub, Int.mul_one, sumFinInt_sub] at he
    exact he
  have hs : (p : Int) ∣ 0 - sumFinInt w := by
    have := hd (Fin.last s)
    rw [sumFinInt_zero _ (fun a => by
      have ha : a.castSucc ≠ Fin.last s := by
        intro e
        have := congrArg Fin.val e
        exact (Nat.ne_of_lt a.isLt) this
      rw [if_neg ha, Int.mul_zero])] at this
    exact this
  intro b
  have hb := Int.dvd_sub (hd b.castSucc) hs
  have he : sumFinInt (fun a => w a * (if a.castSucc = b.castSucc then ((s+1 : Nat) : Int) else 0)) =
      ((s+1 : Nat) : Int) * w b := by
    refine Eq.trans ?_ (sumFinInt_single b (fun a => ((s+1 : Nat) : Int) * w a))
    apply sumFinInt_congr
    intro a
    have ha : a.castSucc = b.castSucc ↔ a = b :=
      ⟨fun e => Fin.ext (congrArg (@Fin.val (s+1)) e), congrArg Fin.castSucc⟩
    by_cases e : a = b <;> simp [ha, e, Int.mul_comm]
  rw [he, show ∀ x y : Int, x - y - (0 - y) = x from fun x y => by omega] at hb
  apply Int.natAbs_dvd_natAbs.mp
  apply h.dvd_of_dvd_mul_left
  rw [← Int.natAbs_natCast (s+1), ← Int.natAbs_mul]
  exact Int.natAbs_dvd_natAbs.mpr hb

namespace OuterDesign

/-- Block formula restricted to any product of row selections. -/
theorem growCol_restricted (D : OuterDesign q u N) (K : Fin N → SkewCore q)
    (I : RowSelection N r) (J : RowSelection q s) (v : IntVec (r*s)) (j : Fin N) (k : Fin q) :
    linCombInt v (fun z => (D.growCol K).Y ((I.prod J).rows z)) (pairIndex j k) =
      linCombInt (sliceSum v) (fun i => D.X (I.rows i)) j +
      linCombInt (fun a => linCombInt (slice v a) (fun i => D.Y (I.rows i)) j)
        (fun a => (K j).Q (J.rows a)) k := by
  rw [linCombInt, sumFinInt_prod]
  simp only [RowSelection.prod_rows, growCol_Y, Int.mul_add, sumFinInt_add]
  congr 1
  · simp only [linCombInt, sliceSum, slice, sumFinInt_mul_right]
  · rw [sumFinInt_swap, linCombInt]
    apply sumFinInt_congr
    intro a
    rw [linCombInt, ← sumFinInt_mul_right]
    apply sumFinInt_congr
    intro i
    rw [slice, Int.mul_assoc]

theorem IndexedIndependent.growCol {D : OuterDesign q u N} {I : RowSelection N r}
    (h : D.IndexedIndependent I p) (K : Fin N → SkewCore q) (J : RowSelection q s)
    (hk : ∀ j, (K j).ProjectedIndependent J p) :
    (D.growCol K).IndexedIndependent (I.prod J) p := by
  intro v hv x
  cases x using pairIndex_cases with
  | pair i a =>
    apply h (slice v a) _ i
    intro j
    have he (k : Fin q) := hv (pairIndex j k)
    simp only [growCol_restricted] at he
    exact hk j _ _ he a

theorem IndexedIndependent.fixedCore {D : OuterDesign q u N} {I : RowSelection N r}
    (h : D.IndexedIndependent I p) {K : SkewCore q} (C : ProjectedRows K p s) :
    (D.growCol (fun _ => K)).IndexedIndependent (I.prod C.I) p :=
  h.growCol _ _ fun _ => C.independent

theorem IndexedIndependent.otherPrimes {D : OuterDesign (s+1) u N} {I : RowSelection N r}
    (h : D.IndexedIndependent I p) (K : Fin N → SkewCore (s+1))
    (hc : Nat.Coprime p (s+1)) :
    (D.growCol K).IndexedIndependent (I.prod (RowSelection.dropLast s)) p :=
  h.growCol _ _ fun j => (K j).projected_dropLast hc

end OuterDesign
end FJ.Combinatorics.PartialHadamards
