import FJ.Combinatorics.MaximalDeterminants.Maximum

/-! Equality for Hadamard's and Barba's inequalities. -/

namespace FJ.MaxDet

variable {α β : Type} {I : List α} {J : List β} {A : Matrix α β}

theorem scale_columns (I : List α) (J : List β) (A : Matrix α β) (f : β → Rat) :
    minor (fun i j => A i j * f j) I J = prod J f * minor A I J := by
  rw [← minor_transpose,← minor_transpose A,← scale_rows]
  apply minor_congr
  intro i _ j _
  exact Rat.mul_comm _ _

theorem Signs.det_both (h : Signs A I J) :
    minor (normalizeBoth I J A) I J * minor (normalizeBoth I J A) I J = minor A I J * minor A I J := by
  have t := (prod_sign (l := J) (f := rowSign I (transpose A)) (fun _ hi => h.transposed.row hi)).square
  unfold normalizeBoth
  rw [scale_columns I J (normalize J A) (rowSign I (transpose A))]
  have e := h.det_normalized
  grind

theorem PD.hadamard_eq {G : Matrix α α} (h : PD G I) (s : Symmetric G)
    (e : det G I = prod I (fun i => G i i)) {i j : α} (hi : i ∈ I) (hj : j ∈ I) (ne : i ≠ j) :
    G i j = 0 := by
  obtain ⟨P,p⟩ := pair_last hi hj ne
  have pm : I.Perm (i::j::P) := p.trans List.perm_append_comm
  have t := h.perm s pm
  rw [simultaneous_perm pm,prod_perm pm] at e
  obtain ⟨a,b⟩ := (pd_cons _ _ _).mp t
  have sc := s.schur i
  have bp := b.diagonal sc (i := j) (by simp)
  have ub := b.hadamard sc
  let S := schur G i i
  have u : prod P (fun k => S k k) ≤ prod P (fun k => G k k) := by
    exact prod_bound (fun k hk => b.diagonal sc (by simp [hk])) (fun k _ => schur_decrease _ s i a k)
  have g : 0 < prod P (fun k => G k k) := prod_pos fun k hk => t.diagonal s (by simp [hk])
  have y : G j j * prod P (fun k => G k k) ≤ S j j * prod P (fun k => G k k) := by
    have q := Rat.le_trans ub (Rat.mul_le_mul_of_nonneg_left u (Rat.le_of_lt bp))
    rw [det,pivot _ _ _ _ _ (Rat.ne_of_gt a),prod_cons,prod_cons] at e
    apply Rat.le_of_mul_le_mul_left _ a
    rw [← e]
    exact Rat.mul_le_mul_of_nonneg_left q (Rat.le_of_lt a)
  have w := Rat.le_of_mul_le_mul_right y g
  have q := schur_decrease G s i a j
  have z : S j j = G j j := Rat.le_antisymm q w
  unfold S schur at z
  rw [s j i] at z
  have := Rat.ne_of_gt a
  grind

theorem sign_hadamard_iff [DecidableEq α] (h : Signs A I J) (d : I.Nodup) (e : J.Nodup)
    (len : I.length = J.length) (p : 0 < J.length) :
    minor A I J * minor A I J = (J.length : Rat)^I.length ↔ Hadamard I J A := by
  refine ⟨fun z => ⟨h,?_⟩,fun g => g.2.det_sq d e len⟩
  have u := gram_det e A I len
  rw [z] at u
  have t := gram_PD (show det (gram J A) I ≠ 0 by rw [u]; exact Rat.ne_of_gt (Rat.pow_pos (Rat.natCast_pos.mpr p)))
  have eq : det (gram J A) I = prod I (fun i => gram J A i i) := by
    rw [prod_congr (g := fun _ => (J.length : Rat)) (fun _ hi => h.diag hi),prod_const,u]
  intro i hi j hj
  by_cases ne : i = j
  · subst j; rw [h.diag hi,δ_self,Rat.mul_one]
  rw [t.hadamard_eq (gram_symm _ _) eq hi hj ne,δ_zero ne,Rat.mul_zero]

def BarbaValue (n : Nat) := base n ^ (4*n+1) * (1+ratio n 1)

theorem normalized_exact [DecidableEq α] {n : Nat} (p : 0 < n) (h : Signs A I J)
    (d : I.Nodup) (e : J.Nodup) (len : I.length = J.length) (size : J.length = 4*n+1)
    (eq : minor A I J * minor A I J = BarbaValue n) :
    RankOneGram I J (normalizeBoth I J A) (base n) := by
  let U := normalizeBoth I J A
  have a := base_pos p
  have b : 0 < BarbaValue n := by
    have z := div_pos (show 0 < base n+1 by grind) a
    exact Rat.mul_pos (Rat.pow_pos a) (by unfold ratio; grind)
  have g : det (gram J U) I = BarbaValue n :=
    (gram_det e U I len).trans (h.det_both.trans eq)
  have pd := gram_PD (show det (gram J U) I ≠ 0 by rw [g]; exact Rat.ne_of_gt b)
  have hd : ∀ i ∈ I, gram J U i i = base n + 1 := fun i hi =>
    (h.both.diag hi).trans (by simpa using size_cast size)
  have t : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ModFour (gram J U i j) 1 := by
    intro i hi j hj _
    have o : J.length%2 = 1 := by omega
    exact gram_mod_four h.both size hi hj ((h.both_rows o hi).trans (h.both_rows o hj).symm)
  exact barba_eq p d (len.trans size) (gram_symm _ _) pd hd t
    (by rw [g,len,size]; rfl)

theorem exact_regular [DecidableEq α] [DecidableEq β] {n : Nat} (p : 0 < n) (h : Signs A I J)
    (d : I.Nodup) (e : J.Nodup) (len : I.length = J.length) (size : J.length = 4*n+1)
    (eq : minor A I J * minor A I J = BarbaValue n) :
    let U := normalizeBoth I J A
    RankOneGram I J U (base n) ∧ RankOneGram J I (transpose U) (base n) ∧
      ∃ r : Int, r*r = 2*(I.length : Int)-1 ∧
        (∀ i ∈ I, rowSum J U i = r) ∧ (∀ j ∈ J, colSum I U j = r) := by
  intro U
  have x := normalized_exact p h d e len size eq
  have y : RankOneGram J I (transpose U) (base n) := by
    unfold U; rw [both_transpose]
    exact normalized_exact p h.transposed e d len.symm (len.trans size)
      (by rw [minor_transpose,eq])
  refine ⟨x,y,?_⟩
  obtain ⟨s,a,f,g⟩ := x.margins y d e (by omega) (by omega)
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil I (by intro u; simp [u] at len; omega)
  have u : Integral (rowSum J U i) := integral_sum fun j hj => (h.both i hi j hj).integral
  rw [f i hi] at u
  obtain ⟨r,rfl⟩ := u
  refine ⟨r,?_,f,g⟩
  apply Rat.intCast_inj.mp
  rw [Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_natCast]
  have z : (I.length : Rat) = base n+1 := by simpa using size_cast (len.trans size)
  simp only [Rat.intCast_ofNat]; grind

end FJ.MaxDet
