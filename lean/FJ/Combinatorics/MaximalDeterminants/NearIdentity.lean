import FJ.Combinatorics.MaximalDeterminants.Energy
import FJ.Combinatorics.MaximalDeterminants.Pivots

/-! A dimension-free determinant estimate for arbitrary rational perturbations. -/

namespace FJ.MaxDet

variable {α : Type}

def spike (x y : α → Rat) (p : Rat) : Matrix α α :=
  fun i j => p⁻¹*x i*y j

theorem spike_trace (I : List α) (x y : α → Rat) (p : Rat) :
    tr I (spike x y p) = p⁻¹*dot I x y := by
  simp only [spike,tr,dot,Rat.mul_assoc,mul_total]

theorem spike_energy (I : List α) (x y : α → Rat) (p : Rat) :
    energy I I (spike x y p) = p⁻¹*p⁻¹*(dot I x x*dot I y y) :=
  energy_pair I I x y p⁻¹

theorem tr_sub (I : List α) (A B : Matrix α α) :
    tr I (subM A B) = tr I A - tr I B := total_sub _ _ _

theorem spike_bounds (I : List α) (x y : α → Rat) {p : Rat} (hp : 3/4 ≤ p) :
    let r := dot I x x + dot I y y
    let C := spike x y p;
    -(2*r/3) ≤ tr I C ∧ tr I C ≤ 2*r/3 ∧ energy I I C ≤ (2*r/3)*(2*r/3) := by
  intro r C
  have t := dot_twice I x y
  have a := dot_nonneg I x
  have b := dot_nonneg I y
  have pp : 0 < p := by grind
  have z : 0 < p⁻¹ := Rat.inv_pos.mpr pp
  have l : p⁻¹ ≤ 4/3 := by
    apply Rat.le_of_mul_le_mul_right _ pp
    rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt pp)]; grind
  have c := Rat.mul_le_mul_of_nonneg_left t.1 (Rat.le_of_lt z)
  have d := Rat.mul_le_mul_of_nonneg_left t.2 (Rat.le_of_lt z)
  have e := Rat.mul_le_mul_of_nonneg_right l (show 0 ≤ r by unfold r; grind)
  unfold C
  rw [spike_trace,spike_energy]
  have f : dot I x x*dot I y y ≤ r*r/4 := by
    have := sq_nonneg (dot I x x-dot I y y)
    unfold r
    rw [show (dot I x x-dot I y y)*(dot I x x-dot I y y) =
      (dot I x x+dot I y y)*(dot I x x+dot I y y) - 4*(dot I x x*dot I y y) by grind] at this
    grind
  have u := mul_mono (Rat.le_of_lt z) (Rat.le_of_lt z) l l
  have v := mul_mono (sq_nonneg _) (Rat.mul_nonneg a b) u f
  refine ⟨?_,?_,?_⟩
  · unfold r at *; grind
  · unfold r at *; grind
  · rw [show (2*r/3)*(2*r/3) = (4/3)*(4/3)*(r*r/4) by grind]; exact v

theorem spike_drop {I : List α} {E : Matrix α α} (x y : α → Rat) {p : Rat}
    (hp : 3/4 ≤ p) (h : energy I I E + (dot I x x + dot I y y) ≤ 1/16) :
    energy I I (subM E (spike x y p)) + (dot I x x + dot I y y)/2 ≤ energy I I E +
      (dot I x x + dot I y y) := by
  let r := dot I x x + dot I y y
  have a := dot_nonneg I x
  have b := dot_nonneg I y
  have c := energy_nonneg I I E
  have u : 0 ≤ r := by unfold r; grind
  have v : r ≤ 1/16 := by unfold r; grind
  have t := energy_triangle (I := I) (J := I) (a := 1/4) (b := 2*r/3) (by grind) (by grind)
    (A := E) (by grind) (spike_bounds I x y hp).2.2
  have z := (spike_bounds I x y hp).2.2
  have s := Rat.mul_le_mul_of_nonneg_left (show 2*r/3 ≤ 1/24 by grind) (show 0 ≤ 2*r/3 by grind)
  change energy I I (spike x y p) ≤ (2*r/3)*(2*r/3) at z
  change energy I I (subM E (spike x y p)) + r/2 ≤ energy I I E + r
  have t' := t.2
  grind

theorem pivot_scalar {a : Rat} (p : 3/4 ≤ 1+a) : a - 2*(a*a) ≤ 1-(1+a)⁻¹ := by
  have w := Rat.mul_nonneg (show 0 ≤ 1+2*a by grind) (sq_nonneg a)
  have v : 0 < 1+a := by grind
  apply Rat.le_of_mul_le_mul_right _ v
  rw [show (1-(1+a)⁻¹)*(1+a) = (a-2*(a*a))*(1+a)+(1+2*a)*(a*a) by grind]
  grind

variable [DecidableEq α]

def addId (E : Matrix α α) := addM δ E

theorem addId_schur {i : α} {I : List α} (hi : i ∉ I) (E : Matrix α α) :
    ∀ j ∈ I, ∀ k ∈ I, schur (addId E) i i j k =
    addId (subM E (spike (transpose E i) (E i) (1+E i i))) j k := by
  intro j hj k hk
  unfold addId schur addM subM spike transpose
  rw [δ_self,δ_zero (show j ≠ i by grind),δ_zero (show i ≠ k by grind)]
  grind

omit [DecidableEq α] in
theorem pivot_congr {I : List α} {A B : Matrix α α}
    (e : ∀ i ∈ I, ∀ j ∈ I, A i j = B i j) : pivots A I = pivots B I := by
  induction I generalizing A B with
  | nil => rfl
  | cons i I ih =>
    rw [pivots,pivots,e i (by simp) i (by simp)]
    exact congrArg (_ :: ·) (ih (by
      intro j hj k hk
      unfold schur
      rw [e j (by simp [hj]) k (by simp [hk]),e j (by simp [hj]) i (by simp),
        e i (by simp) i (by simp),e i (by simp) k (by simp [hk])]))

theorem small_pivots {I : List α} (d : I.Nodup) {E : Matrix α α}
    (h : energy I I E ≤ 1/16) :
    PD (addId E) I ∧
    tr I E - 2*energy I I E ≤ lowerSum I (addId E) ∧
    upperSum I (addId E) ≤ tr I E + 2*energy I I E := by
  induction I generalizing E with
  | nil =>
    simp only [lowerSum,upperSum,pivots,tr,energy,total_nil,pd_nil]
    decide +kernel
  | cons i I ih =>
    obtain ⟨hi,d⟩ := List.nodup_cons.mp d
    let a := E i i
    let x := transpose E i
    let y := E i
    let C := spike x y (1+a)
    let r := dot I x x + dot I y y
    have r0 : 0 ≤ r := by
      have := dot_nonneg I x; have := dot_nonneg I y; unfold r; grind
    have eq : energy (i::I) (i::I) E = a*a + r + energy I I E := by
      rw [energy_cons]; unfold a r x y; grind
    rw [eq] at h
    have z := sq_nonneg a
    have z' := energy_nonneg I I E
    have pa : 3/4 ≤ 1+a := by
      have t := sq_le (a := -a) (b := 1/4) (by rw [show -a * -a = a*a by grind]; grind) (by grind)
      grind
    have t : energy I I (subM E C) + r/2 ≤ energy I I E + r :=
      spike_drop x y pa (by change energy I I E + r ≤ _; grind)
    obtain ⟨pos,lo,up⟩ := ih d (show energy I I (subM E C) ≤ 1/16 by grind)
    have g : addId E i i = 1+a := by simp [addId,addM,a]
    have f : tr (i::I) E = a + tr I E := rfl
    have ct : -(2*r/3) ≤ tr I C ∧ tr I C ≤ 2*r/3 :=
      ⟨(spike_bounds I x y pa).1,(spike_bounds I x y pa).2.1⟩
    have q := pivot_scalar pa
    rw [pd_cons,g]
    refine ⟨⟨by grind,pos.congr (fun _ hj _ hk => (addId_schur hi E _ hj _ hk).symm)⟩,?_⟩
    rw [eq,f]
    rw [tr_sub] at lo up
    simp only [lowerSum,upperSum,pivots,g,pivot_congr (addId_schur hi E),total_cons]
    change tr I E - tr I C - 2*energy I I (subM E C) ≤
      total (pivots (addId (subM E C)) I) (fun p => 1-p⁻¹) at lo
    unfold upperSum at up
    change a + tr I E - 2*(a*a+r+energy I I E) ≤
      1-(1+a)⁻¹ + total (pivots (addId (subM E C)) I) (fun p => 1-p⁻¹) ∧
      1+a-1 + total (pivots (addId (subM E C)) I) (fun p => p-1) ≤ a + tr I E + 2*(a*a+r+energy I I E)
    grind

theorem determinant_step {I : List α} (d : I.Nodup) {E : Matrix α α}
    (h : energy I I E ≤ 1/16) :
    0 < det (addId E) I ∧ 1 + tr I E - 2*energy I I E ≤ det (addId E) I ∧
    1 - tr I E - 2*energy I I E ≤ (det (addId E) I)⁻¹ := by
  obtain ⟨p,a,b⟩ := small_pivots d h
  obtain ⟨u,v⟩ := p.tangent
  exact ⟨p.det_pos,by grind⟩

end FJ.MaxDet
