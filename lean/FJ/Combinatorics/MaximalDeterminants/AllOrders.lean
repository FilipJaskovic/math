import FJ.Combinatorics.MaximalDeterminants.Upper

/-!
The four upper bounds for the same determinant, with no asymptotic or
external input. The equality theorem for the relaxed class-three problem
identifies the blocks as equal columns of the residual kernel.
-/

namespace FJ.MaxDet

variable {α β : Type}

theorem correction_pos {n : Nat} (p : 0 < n) (j : Nat) : 0 < correction n j := by
  have a := base_pos p
  have b := div_pos (show 0 < base n + 1 by grind) a
  have c := div_pos (show 0 < base n + 2 by grind) a
  have z := (three_peak p).2.1
  unfold correction
  split
  · decide
  split
  · unfold ratio; grind
  split
  · apply Rat.pow_pos; unfold ratio; grind
  grind

/-- Both odd residues can be treated after multiplying each row by its product. -/
theorem upper_sign {A : Matrix α β} {I : List α} {J : List β} {n j : Nat}
    (p : 0 < n) (hj : j < 4) (d : I.Nodup) (e : J.Nodup) (len : I.length = J.length)
    (size : J.length = 4*n+j) (h : Signs A I J) :
    minor A I J * minor A I J ≤ base n ^ I.length * correction n j := by
  classical
  by_cases z : minor A I J = 0
  · rw [z,Rat.zero_mul]
    exact Rat.le_of_lt (Rat.mul_pos (Rat.pow_pos (base_pos p)) (correction_pos p j))
  have pos := sq_pos z
  have ln := len.trans size
  have t : ∀ i ∈ I, gram J A i i = base n + (j : Rat) :=
    fun i hi => (h.diag hi).trans (size_cast size)
  have f : ∀ i ∈ I, gram J (normalize J A) i i = base n + (j : Rat) :=
    fun i hi => (h.normalized.diag hi).trans (size_cast size)
  have gs := gram_det e (normalize J A) I len
  rw [h.det_normalized] at gs
  have pd := gram_PD (show det (gram J (normalize J A)) I ≠ 0 by rw [gs]; exact Rat.ne_of_gt pos)
  have odd : j % 2 = 1 → ∀ i ∈ I, ∀ k ∈ I, i ≠ k →
      ModFour (gram J (normalize J A) i k) j := by
    intro o i hi k hk _
    have oj : J.length%2 = 1 := by omega
    exact gram_mod_four h.normalized size hi hk
      ((h.row_normalized oj hi).trans (h.row_normalized oj hk).symm)
  have opt : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases opt with rfl|rfl|rfl|rfl
  · have u := hadamard_bound h e len
    rw [size_cast size] at u
    simpa [correction,Rat.add_zero] using u
  · rw [← gs]
    exact barba_gram p d ln (gram_symm _ _) pd f (odd rfl)
  · let c := fun i => decide (rowSign J A i = 1)
    have cg : ∀ i ∈ I, ∀ k ∈ I, i ≠ k → c i = c k → ModFour (gram J A i k) 2 := by
      intro i hi k hk _ b
      have u := h.row hi
      have v := h.row hk
      unfold Sign at u v
      have ce : rowSign J A i = rowSign J A k := by
        unfold c at b
        simp at b
        grind
      exact gram_mod_four h size hi hk ce
    have ag := gram_det e A I len
    have ap := gram_PD (show det (gram J A) I ≠ 0 by rw [ag]; exact Rat.ne_of_gt pos)
    rw [← ag]
    exact wojtas_gram p d ln (gram_symm _ _) ap t c cg
  · rw [← gs]
    exact ehlich_gram p d ln (gram_symm _ _) pd f (odd rfl)

theorem upper_order {v : Nat} (hv : 4 ≤ v) (A : Matrix (Fin v) (Fin v))
    (h : Signs A (List.finRange v) (List.finRange v)) :
    det A (List.finRange v) ^ 2 ≤ base (v/4) ^ v * correction (v/4) (v%4) := by
  have e := upper_sign (n := v/4) (j := v%4) (by omega) (by omega)
    (List.nodup_finRange v) (List.nodup_finRange v) rfl (by rw [List.length_finRange]; omega) h
  simpa only [det,Rat.pow_succ (n := 1),Rat.pow_one,List.length_finRange] using e

def EqualBlocks (I : List α) (C : Matrix α α) (k : Nat) :=
  ∃ (J : List (List Rat)) (m : Nat), J.Nodup ∧ J.length = k ∧
    I.length = k * m ∧ (∀ b, b ∈ J ↔ b ∈ I.map (label C I)) ∧
    (∀ i ∈ I, ∀ j ∈ I, C i j = kernel (label C I) i j) ∧
    ∀ b ∈ J, I.countP (fun i => decide (label C I i = b)) = m

variable [DecidableEq α] {I : List α} {G : Matrix α α} {n : Nat}

theorem ehlich_eq (p : 0 < n) (d : I.Nodup) (len : I.length = 4*n+3)
    (s : Symmetric G) (pd : PD G I) (diagG : ∀ i ∈ I, G i i = base n + 3)
    (g : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ModFour (G i j) 3)
    (eq : det G I = base n ^ I.length * level (ratio n 3) (classes n)) :
    EqualBlocks I (remainder n G) (classes n) := by
  let C := remainder n G
  let u := (base n)⁻¹
  let k := classes n
  let r := ratio n 3
  have pk : 0 < k := by unfold k classes; split <;> first | decide | split <;> decide
  have ku := Rat.ne_of_gt (Rat.natCast_pos.mpr pk)
  have bp := base_pos p
  have up : 0 < u := Rat.inv_pos.mpr bp
  have b := Rat.ne_of_gt (Rat.pow_pos (n := I.length) bp)
  have v := valid_residual bp d pd
  have t := ratio_total (a := 3) (n := n) (I := I) (by simpa using size_cast len)
  have tr : (I.length : Rat) * u = r := (total_const I u).symm.trans t
  obtain ⟨a,peak⟩ := three_peak p
  obtain ⟨hc,ex⟩ := ehlich_kernel diagG g
  rw [residual_det G (base n) bp I] at eq
  have w : weighted (fun _ => u) C I = level r k := by
    change base n ^ I.length * weighted (fun _ => u) C I = base n ^ I.length * level r k at eq
    grind
  obtain ⟨J,dj,lj,cj,f,m⟩ := three_eq a peak (remainder_symm n s) v hc ex
    (Rat.le_iff_lt_or_eq.mpr (Or.inr t)) w
  let ct (b : List Rat) := I.countP (fun i => decide (label C I i = b))
  have uniform (b : List Rat) (hb : b ∈ J) : (ct b : Rat) * u = r / k := by
    have z := m b hb
    rw [spread_const] at z
    exact z
  have lj' : J.length = k := lj
  obtain ⟨b0,h0⟩ := List.exists_mem_of_ne_nil J (by intro h; rw [h] at lj'; simp at lj'; omega)
  have u0 := uniform b0 h0
  have np := Rat.ne_of_gt up
  have mult : I.length = k * ct b0 := by
    apply Rat.natCast_inj.mp
    rw [Rat.natCast_mul]
    have div : r / k * k = r := Rat.div_mul_cancel ku
    grind
  refine ⟨J,ct b0,dj,lj,mult,cj,f,?_⟩
  intro b hb
  have ub := uniform b hb
  change ct b = ct b0
  exact Rat.natCast_inj.mp (by grind)

theorem ehlich_dvd (p : 0 < n) (d : I.Nodup) (len : I.length = 4*n+3)
    (s : Symmetric G) (pd : PD G I) (diagG : ∀ i ∈ I, G i i = base n + 3)
    (g : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ModFour (G i j) 3)
    (eq : det G I = base n ^ I.length * level (ratio n 3) (classes n)) :
    classes n ∣ I.length := by
  obtain ⟨_,m,_,_,e,_⟩ := ehlich_eq p d len s pd diagG g eq
  exact ⟨m,e⟩

end FJ.MaxDet
