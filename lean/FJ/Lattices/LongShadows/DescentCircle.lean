import FJ.Lattices.LongShadows.CyclesCircle
import FJ.Lattices.LongShadows.Poly

/-!
# Evaluating rational circle characters at roots of unity

An additive map on an integral lattice has a common denominator on the
standard basis. Double that denominator to include the nontrivial sign,
then evaluate all phases in one cyclotomic quotient.
-/

namespace FJ.Lattices.LongShadows

/-- All values have the form k/N for a common positive even N. -/
private theorem circle_common_denominator {m : Nat} (φ : IntVec m → Circle)
    (ha : ∀ x y, φ (addInt x y) = φ x + φ y) :
    ∃ d : Nat, 0 < d ∧ ∀ x, ∃ k : Int, φ x = Circle.ofRat ((k : Rat) / ((2 * d : Nat) : Rat)) := by
  obtain ⟨d, u, hd, hu⟩ := clear_denoms (fun i : Fin m => Circle.rep (φ (unitInt i)))
  let N := 2 * d
  have hn : (N : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
  let H : IntVec m → Prop := fun x => ∃ k : Int, φ x = Circle.ofRat ((k : Rat) / (N : Rat))
  have hz : φ (zeroInt m) = 0 := by
    have h := ha (zeroInt m) (zeroInt m)
    rw [show addInt (zeroInt m) (zeroInt m) = zeroInt m by funext i; simp [zeroInt, addInt]] at h
    exact Circle.add_left_cancel (z := φ (zeroInt m)) (by rw [Circle.add_zero, ← h])
  have hH : IsIntSubgroup H := by
    constructor
    · exact ⟨0, by rw [hz, Rat.intCast_zero, Rat.div_def 0, Rat.zero_mul, Circle.ofRat_zero]⟩
    · rintro x y ⟨k, hk⟩ ⟨l, hl⟩
      refine ⟨k + l, ?_⟩
      rw [ha, hk, hl, ← Circle.ofRat_add, Rat.intCast_add]
      congr 1
      simp only [Rat.div_def]
      grind
    · rintro x ⟨k, hk⟩
      have h := ha x (negInt x)
      rw [show addInt x (negInt x) = zeroInt m by funext i; simp [zeroInt, addInt, negInt]; omega, hz] at h
      have he : φ (negInt x) = -φ x :=
        Circle.add_left_cancel (z := φ x) (by rw [Circle.add_neg, ← h])
      refine ⟨-k, ?_⟩
      rw [he, hk, ← Circle.ofRat_neg, Rat.intCast_neg]
      congr 1
      simp only [Rat.div_def]
      grind
  have hb : ∀ i, H (unitInt i) := by
    intro i
    refine ⟨2 * u i, ?_⟩
    have hi := congrFun hu i
    change (d : Rat) * Circle.rep (φ (unitInt i)) = (u i : Rat) at hi
    have he : ((2 * u i : Int) : Rat) = Circle.rep (φ (unitInt i)) * (N : Rat) := by
      unfold N
      rw [Rat.intCast_mul, Rat.intCast_ofNat, ← hi, Rat.natCast_mul]
      grind
    rw [he, Rat.mul_div_cancel hn, Circle.ofRat_rep]
  refine ⟨d, hd, fun x => ?_⟩
  have hx : linCombInt x unitInt = x := by
    funext j
    unfold linCombInt
    rw [← sumFinInt_single j x]
    apply sumFinInt_congr
    intro i
    by_cases h : i = j
    · subst h; simp [unitInt]
    · simp [unitInt, h, Ne.symm h]
  exact hx ▸ hH.linComb_mem x unitInt hb

/-- Phases with a fixed denominator agree exactly when their numerators
have the same integer remainder. -/
private theorem circle_div_eq_iff {N : Nat} (hN : 0 < N) (u v : Int) :
    Circle.ofRat ((u : Rat) / (N : Rat)) = Circle.ofRat ((v : Rat) / (N : Rat)) ↔
      u % (N : Int) = v % (N : Int) := by
  have hn : (N : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
  rw [Circle.ofRat_eq_iff]
  constructor
  · rintro ⟨k, hk⟩
    have h := congrArg (fun z : Rat => z * (N : Rat)) hk
    have hu := Rat.div_mul_cancel (a := (u : Rat)) hn
    have hv := Rat.div_mul_cancel (a := (v : Rat)) hn
    have he : u = v + k * (N : Int) := by
      apply Rat.intCast_inj.mp
      rw [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_natCast]
      grind
    rw [he, Int.add_mul_emod_self_right]
  · intro h
    have hdiv : (N : Int) ∣ u - v := by
      apply Int.dvd_of_emod_eq_zero
      rw [Int.sub_emod, h, Int.sub_self, Int.zero_emod]
    obtain ⟨k, hk⟩ := hdiv
    refine ⟨k, ?_⟩
    have he : (u : Rat) / (N : Rat) - (v : Rat) / (N : Rat) =
        ((u - v : Int) : Rat) / (N : Rat) := by
      simp only [Rat.intCast_sub, Rat.div_def]
      grind
    rw [he, hk, Rat.intCast_mul, Rat.intCast_natCast, Rat.mul_comm, Rat.mul_div_cancel hn]

private theorem zeta_pow_mod {N : Nat} (F : RootField N) (k : Nat) :
    F.pow F.zeta (k % N) = F.pow F.zeta k := by
  have hone : ∀ j, F.pow F.one j = F.one := by
    intro j
    induction j with
    | zero => exact F.pow_zero _
    | succ j ih => rw [F.pow_succ, ih, F.one_mul]
  calc
    _ = F.pow F.zeta (k % N + N * (k / N)) := by
      rw [F.pow_add, F.pow_mul, F.zeta_pow_N, hone, F.mul_one]
    _ = _ := by rw [Nat.mod_add_div]

/-- A multiplicative root-of-unity evaluation of a rational circle
character, preserving its kernel and sending the half turn to minus one. -/
theorem exists_root_eval {m : Nat} (φ : IntVec m → Circle)
    (ha : ∀ x y, φ (addInt x y) = φ x + φ y) :
    ∃ (N : Nat) (F : RootField N) (g : IntVec m → F.Carrier),
      g (zeroInt m) = F.one ∧
      (∀ x y, g (addInt x y) = F.mul (g x) (g y)) ∧
      (∀ x, g x = F.one ↔ φ x = 0) ∧
      (∀ x, φ x = Circle.half → g x = F.neg F.one) := by
  obtain ⟨d, hd, hval⟩ := circle_common_denominator φ ha
  let N := 2 * d
  have hN : 0 < N := by omega
  let F := mkRootField N hN
  let s (x : IntVec m) := Classical.choose (hval x)
  have hs : ∀ x, φ x = Circle.ofRat ((s x : Rat) / (N : Rat)) :=
    fun x => Classical.choose_spec (hval x)
  let e (x : IntVec m) := (s x % (N : Int)).toNat
  have he : ∀ x, (e x : Int) = s x % (N : Int) :=
    fun x => Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  let g (x : IntVec m) := F.pow F.zeta (e x)
  have hker : ∀ x, g x = F.one ↔ φ x = 0 := by
    intro x
    have hφ : φ x = 0 ↔ s x % (N : Int) = 0 := by
      have h := circle_div_eq_iff hN (s x) 0
      rw [← hs, Rat.intCast_zero, Rat.div_def 0, Rat.zero_mul, Circle.ofRat_zero, Int.zero_emod] at h
      exact h
    rw [hφ, ← he]
    constructor
    · intro hg
      have hlt : e x < N := by
        have := Int.emod_lt_of_pos (s x) (show (0 : Int) < (N : Int) by omega)
        rw [← he] at this
        omega
      by_cases h : e x = 0
      · omega
      · exact (F.zeta_order (e x) (by omega) hlt hg).elim
    · intro h
      unfold g
      rw [show e x = 0 by omega, F.pow_zero]
  refine ⟨N, F, g, ?_, ?_, hker, ?_⟩
  · apply (hker _).mpr
    have h := ha (zeroInt m) (zeroInt m)
    rw [show addInt (zeroInt m) (zeroInt m) = zeroInt m by funext i; simp [addInt, zeroInt]] at h
    exact Circle.add_left_cancel (z := φ (zeroInt m)) (by rw [Circle.add_zero, ← h])
  · intro x y
    have hr : s (addInt x y) % (N : Int) = (s x + s y) % (N : Int) := by
      apply (circle_div_eq_iff hN _ _).mp
      rw [← hs, ha, hs x, hs y, ← Circle.ofRat_add, Rat.intCast_add]
      congr 1
      simp only [Rat.div_def]
      grind
    have heq : e (addInt x y) = (e x + e y) % N := by
      apply Int.ofNat_inj.mp
      rw [he, hr, Int.natCast_emod, Int.natCast_add, he, he, ← Int.add_emod]
    unfold g
    rw [heq, zeta_pow_mod, F.pow_add]
  · intro x hx
    have hhalf : ((d : Int) : Rat) / (N : Rat) = 1 / 2 := by
      have hn : (N : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
      have hd' : ((d : Int) : Rat) = (1 / 2) * (N : Rat) := by
        unfold N
        rw [Rat.intCast_natCast, Rat.natCast_mul]
        grind
      rw [hd', Rat.mul_div_cancel hn]
    have hr : s x % (N : Int) = (d : Int) % (N : Int) := by
      apply (circle_div_eq_iff hN _ _).mp
      rw [← hs, hx, hhalf]
      rfl
    rw [Int.emod_eq_of_lt (by omega : (0 : Int) ≤ d) (by omega : (d : Int) < N)] at hr
    have heq : e x = N / 2 := by have := he x; omega
    unfold g
    rw [heq]
    exact F.zeta_half_eq_negOne hN ⟨d, rfl⟩

end FJ.Lattices.LongShadows
