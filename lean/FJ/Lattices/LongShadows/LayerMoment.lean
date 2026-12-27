import FJ.Lattices.LongShadows.LayerMeasure

/-!
# First moments from the extreme layers

For a linear form vanishing on the external span, the zeroth layer makes no
contribution. A single binomial factor kills layers two through `D-1` and
leaves the first and last. Translation of the last layer then gives the
first moment, including when some of the first-layer weights are negative.
-/

namespace FJ.Lattices.LongShadows.IntLattice

open Classical

/-- Write a sum over a filtered list using a conditional summand. -/
theorem layer_filter_sum {α : Type _} (l : List α) (P : α → Prop) [DecidablePred P]
    (F : α → Rat) :
    sumListRat ((l.filter fun x => decide (P x)).map F) =
      sumListRat (l.map fun x => if P x then F x else 0) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases h : P x <;> simp [h, ih] <;> grind

private theorem binom_neg_one (k : Nat) : binomRat (-1) k = (-1 : Rat) ^ k := by
  have hf : fallingRat (-1) k = (-1 : Rat) ^ k * (factNat k : Rat) := by
    induction k with
    | zero => simp [fallingRat, factNat]
    | succ k ih =>
      rw [fallingRat, ih, Rat.pow_succ, factNat, Rat.natCast_mul, Rat.natCast_add]; grind
  unfold binomRat
  rw [hf, rat_mul_div_cancel (rat_natCast_ne_zero (Nat.ne_of_gt (factNat_pos _)))]

/-- At the nonzero layers the selector has just two nonzero values. -/
private theorem layer_selector {k : Nat} {j : Int} (hj : 0 < j) (hu : j ≤ (k : Int) + 2) :
    binomRat ((k : Rat) + 1 - (j : Rat)) k =
      (if j = 1 then 1 else 0) + (if j = (k : Int) + 2 then (-1 : Rat) ^ (k + 2) else 0) := by
  by_cases h : j = 1
  · rw [if_pos h, if_neg (by omega : j ≠ (k : Int) + 2)]
    rw [show (k : Rat) + 1 - (j : Rat) = (k : Rat) by rw [h]; grind, binomRat_nat, binomNat_self]
    rw [Rat.add_zero]; rfl
  rw [if_neg h]
  by_cases h' : j = (k : Int) + 2
  · rw [if_pos h']
    have hcast : (k : Rat) + 1 - (j : Rat) = -1 := by rw [h', Rat.intCast_add, show ((k : Int) : Rat) = (k : Rat) by rfl]; grind
    rw [hcast, binom_neg_one, rat_pow_add_exp]
    grind
  rw [if_neg h']
  let m := ((k : Int) + 1 - j).toNat
  have hm : (m : Int) = (k : Int) + 1 - j := by unfold m; omega
  have hmk : m < k := by omega
  have hcast : (k : Rat) + 1 - (j : Rat) = (m : Rat) := by
    have := congrArg (fun t : Int => (t : Rat)) hm
    rw [Rat.intCast_sub, Rat.intCast_add] at this
    exact this.symm
  rw [hcast, binomRat_nat, binomNat_gt hmk]
  rw [Rat.add_zero]; rfl

namespace LayerTest

variable {n : Nat} {L : IntLattice n} {a w p : IntVec n}
variable (t : L.LayerTest a)

theorem weight_top (ha : L.ExternalFor a w) (hp : L.IsPart a p) :
    (-1 : Rat) ^ L.normNat w * t.weight (addInt p w) = t.weight p := by
  have hnorm : L.normNat (addInt p w) = L.normNat p + L.normNat w := by
    have hn := L.normNat_cast (addInt p w)
    rw [L.normI_add, L.dotI_part_orth ha.1 ha.2.1 hp] at hn
    have := L.normNat_cast p
    have := L.normNat_cast w
    omega
  have hshift : t.Q (ofInt (subInt a (smulInt 2 (addInt p w)))) = t.Q (ofInt (subInt a (smulInt 2 p))) := by
    have he : subInt a (smulInt 2 (addInt p w)) =
        addInt (subInt a (smulInt 2 p)) (smulInt (-2) w) := by
      funext i; simp only [subInt, smulInt, addInt]; omega
    rw [he, ofInt_add]
    apply t.invariant
    intro u hu
    have h := L.U_orth ha.1 ha.2.1 hu (L.U_self w)
    unfold dotQ at *
    rw [ofInt_smul, L.bilin.dot_smul_left, L.bilin.dot_comm, h, Rat.mul_zero]
  have hsq : (-1 : Rat) ^ L.normNat w * (-1 : Rat) ^ L.normNat w = 1 := by
    induction L.normNat w with
    | zero => simp
    | succ k ih => rw [Rat.pow_succ]; grind
  rw [weight, weight, hshift, hnorm, rat_pow_add_exp]
  grind

/-- The signed linear moment on the top layer is the negative of its
value at the reference. -/
private theorem top_moment (ha : L.ExternalFor a w) {v : RatVec n}
    (hv : ∀ u, L.U a u → L.dotQ u v = 0) :
    sumListRat ((L.partsOf (addInt a w)).map fun p =>
      if L.dotI p w = L.normI w then
        (-1 : Rat) ^ L.normNat w * (t.weight p * L.dotQ (ofInt p) v) else 0) =
      -L.dotQ (ofInt w) v := by
  rw [← layer_filter_sum]
  let top := (L.partsOf (addInt a w)).filter fun p => decide (L.dotI p w = L.normI w)
  have htop : ∀ p : IntVec n, p ∈ top ↔ L.IsPart a (subInt p w) := by
    intro p
    simp only [top, List.mem_filter, L.mem_partsOf, decide_eq_true_eq]
    exact L.part_top_layer_iff ha.1 ha.2.1
  have hsub : ∀ p : IntVec n, subInt (addInt p w) w = p := by
    intro p; funext i; simp [addInt, subInt]
  have hadd : ∀ p : IntVec n, addInt (subInt p w) w = p := by
    intro p; funext i; simp [addInt, subInt]
  calc
    _ = sumListRat ((L.partsOf a).map fun p => t.weight p * L.dotQ (ofInt w) v) := by
      symm
      apply sumListRat_map_bij _ top (L.partsOf_nodup _) ((L.partsOf_nodup _).filter _)
        (fun p => addInt p w) (fun p => subInt p w)
      · intro p hp; rw [htop, hsub]; exact L.mem_partsOf.mp hp
      · intro p hp; exact L.mem_partsOf.mpr ((htop p).mp hp)
      · exact fun p _ => hsub p
      · exact fun p _ => hadd p
      · intro p hp
        have h₀ := hv _ (L.U_of_part (L.mem_partsOf.mp hp))
        have hd : L.dotQ (ofInt (addInt p w)) v = L.dotQ (ofInt w) v := by
          unfold dotQ at *
          rw [ofInt_add, L.bilin.dot_add_left, h₀, Rat.zero_add]
        rw [hd, ← Rat.mul_assoc, t.weight_top ha (L.mem_partsOf.mp hp)]
    _ = _ := by rw [sumListRat_map_mul_right, t.mass_parts]; grind

private theorem selector_moment (ha : L.ExternalFor a w) {v : RatVec n}
    (hv : ∀ u, L.U a u → L.dotQ u v = 0) :
    sumListRat ((L.partsOf (addInt a w)).map fun p =>
      (if L.dotI p w = 1 then t.weight p * L.dotQ (ofInt p) v else 0) +
      (if L.dotI p w = L.normI w then
        (-1 : Rat) ^ L.normNat w * (t.weight p * L.dotQ (ofInt p) v) else 0)) = 0 := by
  have hzero : ∀ p, L.IsPart (addInt a w) p → L.dotI p w = 0 → L.dotQ (ofInt p) v = 0 :=
    fun p hp h => hv _ (L.U_of_part ((L.part_zero_layer_iff ha.1 ha.2.1).mp ⟨hp, h⟩))
  have hn := L.normNat_cast w
  by_cases hsmall : L.normNat w ≤ 1
  · apply sumListRat_map_zero
    intro p hp
    have hpart := L.mem_partsOf.mp hp
    have hb := L.layer_bounds ha.1 ha.2.1 hpart
    by_cases h0 : L.dotI p w = 0
    · simp [Rat.zero_add, hzero p hpart h0]
    · rw [if_pos (by omega : L.dotI p w = 1), if_pos (by omega : L.dotI p w = L.normI w),
        show L.normNat w = 1 by omega]
      grind
  let k := L.normNat w - 2
  have hd : L.normNat w = k + 2 := by unfold k; omega
  have hd' : L.normI w = (k : Int) + 2 := by omega
  have hpoly := PolyFun.mul (PolyFun.dot_form L.bilin v)
    (PolyFun.binom_comp (PolyFun.sub (PolyFun.const 1 ((k : Rat) + 1))
      (PolyFun.dot_form L.bilin (ofInt w))) k)
  refine Eq.trans (sumListRat_map_congr _ ?_) (t.vanishes ha (by omega : 1 + k < L.normNat w) hpoly)
  intro p hp
  have hpart := L.mem_partsOf.mp hp
  have hb := L.layer_bounds ha.1 ha.2.1 hpart
  change _ = t.weight p * (L.dotQ (ofInt p) v * binomRat ((k : Rat) + 1 - L.dotQ (ofInt p) (ofInt w)) k)
  by_cases h0 : L.dotI p w = 0
  · simp [Rat.zero_add, hzero p hpart h0]
  rw [L.dotQ_ofInt, layer_selector (by omega : 0 < L.dotI p w) (by omega : L.dotI p w ≤ (k : Int) + 2)]
  rw [hd', hd]
  split <;> split <;> grind

/-- First moment modulo the external span. -/
theorem first_moment (ha : L.ExternalFor a w) {v : RatVec n}
    (hv : ∀ u, L.U a u → L.dotQ u v = 0) :
    sumListRat ((L.firstLayer a w).map fun p => t.weight p * L.dotQ (ofInt p) v) =
      L.dotQ (ofInt w) v := by
  have h := t.selector_moment ha hv
  rw [sumListRat_map_add, t.top_moment ha hv] at h
  rw [firstLayer, layer_filter_sum]
  grind

theorem first_mass (ha : L.ExternalFor a w) :
    sumListRat ((L.firstLayer a w).map t.weight) = (L.normNat w : Rat) := by
  have h := t.first_moment ha (v := ofInt w)
    (fun _ hu => L.U_orth ha.1 ha.2.1 hu (L.U_self w))
  have hd : L.dotQ (ofInt w) (ofInt w) = (L.normNat w : Rat) := by
    rw [L.dotQ_ofInt]
    change (L.normI w : Rat) = _
    rw [← L.normNat_cast]; rfl
  rw [hd] at h
  refine Eq.trans (sumListRat_map_congr _ ?_) h
  intro p hp
  rw [L.dotQ_ofInt, (L.mem_firstLayer.mp hp).2]
  grind

end LayerTest
end FJ.Lattices.LongShadows.IntLattice
