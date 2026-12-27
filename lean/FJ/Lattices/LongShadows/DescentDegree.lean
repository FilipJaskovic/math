import FJ.Lattices.LongShadows.DescentCounting

/-!
# Section 2. Degree bounds for four-part counting

After fixing the total sum, the homogeneous piece in two variables has
degree at most three times the loss. Two divisibilities of its univariate
specialization give this bound.
-/

namespace FJ.Lattices.LongShadows

open Classical

namespace IntLattice

variable {n : Nat} (L : IntLattice n)

/-- Coefficient of `V^b X^c` in `A4_eval w (Z - V - X - Y) V X Y`. -/
noncomputable def A4_coeffZY (w : IntVec n) (Z Y : Rat) (b c : Nat) : Rat :=
  sumListRat ((L.quadTuples w).map fun t =>
    let np := L.normNat t.1; let nq := L.normNat t.2.1
    let nd := L.normNat t.2.2.1; let nf := L.normNat t.2.2.2
    if nq ≤ b ∧ nd ≤ c ∧ (b - nq) + (c - nd) ≤ np then
      (binomNat np (b - nq) : Rat) * (binomNat (np - (b - nq)) (c - nd) : Rat) *
      (-1 : Rat) ^ ((b - nq) + (c - nd)) * (Z - Y) ^ (np - (b - nq) - (c - nd)) * Y ^ nf
    else 0)

theorem A4_coeffZY_expand (w : IntVec n) (Z Y V X : Rat) :
    L.A4_eval w (Z - V - X - Y) V X Y =
    sumFinRat (fun b : Fin (L.normNat w + 1) =>
      sumFinRat (fun c : Fin (L.normNat w + 1) => L.A4_coeffZY w Z Y b.val c.val * V ^ b.val * X ^ c.val)) := by
  let N := L.normNat w
  unfold A4_eval A4_coeffZY
  have hterm : ∀ t ∈ L.quadTuples w,
      (Z - V - X - Y) ^ L.normNat t.1 * V ^ L.normNat t.2.1 * X ^ L.normNat t.2.2.1 * Y ^ L.normNat t.2.2.2 =
      sumFinRat (fun b : Fin (N + 1) =>
        sumFinRat (fun c : Fin (N + 1) =>
          (if L.normNat t.2.1 ≤ b.val ∧ L.normNat t.2.2.1 ≤ c.val ∧
              (b.val - L.normNat t.2.1) + (c.val - L.normNat t.2.2.1) ≤ L.normNat t.1 then
            (binomNat (L.normNat t.1) (b.val - L.normNat t.2.1) : Rat) *
            (binomNat (L.normNat t.1 - (b.val - L.normNat t.2.1)) (c.val - L.normNat t.2.2.1) : Rat) *
            (-1 : Rat) ^ ((b.val - L.normNat t.2.1) + (c.val - L.normNat t.2.2.1)) *
            (Z - Y) ^ (L.normNat t.1 - (b.val - L.normNat t.2.1) - (c.val - L.normNat t.2.2.1)) *
            Y ^ L.normNat t.2.2.2
          else 0) * V ^ b.val * X ^ c.val)) := by
    intro t ht
    rcases t with ⟨p, q, d, f⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, hm⟩ := L.mem_quadTuples.mp ht
    have htot : L.normNat p + L.normNat q + L.normNat d + L.normNat f = N := by
      have hn := (L.mem_shortestLifts.mp hm).2
      rw [L.normI_add, L.normI_add, L.normI_add, L.dotI_add_left, L.dotI_add_right, L.dotI_add_right,
        h1, h2, h3, h4, h5, h6] at hn
      have hn1 := L.normNat_cast p; have hn2 := L.normNat_cast q
      have hn3 := L.normNat_cast d; have hn4 := L.normNat_cast f; have hn5 := L.normNat_cast w
      dsimp only [N]; omega
    let np := L.normNat p; let nq := L.normNat q; let nd := L.normNat d; let nf := L.normNat f
    have hbin1 : (Z - V - X - Y) ^ np =
        sumFinRat (fun i : Fin (np + 1) =>
          (binomNat np i.val : Rat) * (-1 : Rat) ^ i.val * V ^ i.val *
          sumFinRat (fun j : Fin (np - i.val + 1) =>
            (binomNat (np - i.val) j.val : Rat) * (-1 : Rat) ^ j.val * X ^ j.val * (Z - Y) ^ (np - i.val - j.val))) := by
      have hsub_rev : ∀ (s u : Rat) (m : Nat),
          (s - u) ^ m = sumFinRat (fun i : Fin (m + 1) =>
            (binomNat m i.val : Rat) * (-1 : Rat) ^ i.val * u ^ i.val * s ^ (m - i.val)) := by
        intro s u m
        rw [rat_pow_sub_binomial s u m]
        apply sumFinRat_bij (fun i => ⟨m - i.val, by omega⟩) (fun i => ⟨m - i.val, by omega⟩)
          (fun i => by apply Fin.ext; dsimp only; omega) (fun i => by apply Fin.ext; dsimp only; omega)
        intro i
        have hsub : m - (m - i.val) = i.val := by omega
        have hsym := binomNat_sym (show i.val ≤ m by omega)
        dsimp only; rw [hsub, hsym]
      have heq : Z - V - X - Y = (Z - Y - X) - V := by grind
      rw [heq, hsub_rev (Z - Y - X) V np]
      apply sumFinRat_congr; intro i
      rw [hsub_rev (Z - Y) X (np - i.val)]
    rw [hbin1, ← sumFinRat_mul_right, ← sumFinRat_mul_right, ← sumFinRat_mul_right]
    have hrew_i : sumFinRat (fun i : Fin (np + 1) =>
        (binomNat np i.val : Rat) * (-1 : Rat) ^ i.val * V ^ i.val *
          sumFinRat (fun j : Fin (np - i.val + 1) =>
            (binomNat (np - i.val) j.val : Rat) * (-1 : Rat) ^ j.val * X ^ j.val * (Z - Y) ^ (np - i.val - j.val)) *
          V ^ nq * X ^ nd * Y ^ nf) =
        sumFinRat (fun i : Fin (np + 1) =>
          sumFinRat (fun c : Fin (N + 1) =>
            if nd ≤ c.val ∧ c.val - nd ≤ np - i.val then
              (binomNat np i.val : Rat) * (binomNat (np - i.val) (c.val - nd) : Rat) *
              (-1 : Rat) ^ (i.val + (c.val - nd)) * (Z - Y) ^ (np - i.val - (c.val - nd)) *
              Y ^ nf * V ^ (nq + i.val) * X ^ c.val
            else 0)) := by
      apply sumFinRat_congr; intro i
      rw [← sumFinRat_shift (M := np - i.val) (base := nd) (N := N) (by omega) (fun c =>
        (binomNat np i.val : Rat) * (binomNat (np - i.val) (c - nd) : Rat) *
        (-1 : Rat) ^ (i.val + (c - nd)) * (Z - Y) ^ (np - i.val - (c - nd)) *
        Y ^ nf * V ^ (nq + i.val) * X ^ c)]
      have hpull : (binomNat np i.val : Rat) * (-1 : Rat) ^ i.val * V ^ i.val *
          sumFinRat (fun j : Fin (np - i.val + 1) =>
            (binomNat (np - i.val) j.val : Rat) * (-1 : Rat) ^ j.val * X ^ j.val * (Z - Y) ^ (np - i.val - j.val)) *
          V ^ nq * X ^ nd * Y ^ nf =
          ((binomNat np i.val : Rat) * (-1 : Rat) ^ i.val * V ^ i.val * V ^ nq * X ^ nd * Y ^ nf) *
          sumFinRat (fun j : Fin (np - i.val + 1) =>
            (binomNat (np - i.val) j.val : Rat) * (-1 : Rat) ^ j.val * X ^ j.val * (Z - Y) ^ (np - i.val - j.val)) := by grind
      rw [hpull, ← sumFinRat_mul_left]
      apply sumFinRat_congr; intro j
      have hsub : nd + j.val - nd = j.val := by omega
      rw [hsub, rat_pow_add_exp (-1), rat_pow_add_exp V, rat_pow_add_exp X]; grind
    rw [hrew_i]
    have hrew_b := sumFinRat_shift (M := np) (base := nq) (N := N) (by omega) (fun b =>
      sumFinRat (fun c : Fin (N + 1) =>
        if nd ≤ c.val ∧ c.val - nd ≤ np - (b - nq) then
          (binomNat np (b - nq) : Rat) * (binomNat (np - (b - nq)) (c.val - nd) : Rat) *
          (-1 : Rat) ^ ((b - nq) + (c.val - nd)) * (Z - Y) ^ (np - (b - nq) - (c.val - nd)) *
          Y ^ nf * V ^ b * X ^ c.val
        else 0))
    have heq_b : sumFinRat (fun i : Fin (np + 1) =>
        sumFinRat (fun c : Fin (N + 1) =>
          if nd ≤ c.val ∧ c.val - nd ≤ np - i.val then
            (binomNat np i.val : Rat) * (binomNat (np - i.val) (c.val - nd) : Rat) *
            (-1 : Rat) ^ (i.val + (c.val - nd)) * (Z - Y) ^ (np - i.val - (c.val - nd)) *
            Y ^ nf * V ^ (nq + i.val) * X ^ c.val
          else 0)) =
        sumFinRat (fun b : Fin (N + 1) =>
          if nq ≤ b.val ∧ b.val - nq ≤ np then
            sumFinRat (fun c : Fin (N + 1) =>
              if nd ≤ c.val ∧ c.val - nd ≤ np - (b.val - nq) then
                (binomNat np (b.val - nq) : Rat) * (binomNat (np - (b.val - nq)) (c.val - nd) : Rat) *
                (-1 : Rat) ^ ((b.val - nq) + (c.val - nd)) * (Z - Y) ^ (np - (b.val - nq) - (c.val - nd)) *
                Y ^ nf * V ^ b.val * X ^ c.val
              else 0)
          else 0) := by
      rw [← hrew_b]; apply sumFinRat_congr; intro i
      have hsub : nq + i.val - nq = i.val := by omega
      simp only [hsub]
    rw [heq_b]
    apply sumFinRat_congr; intro b
    by_cases hb : nq ≤ b.val ∧ b.val - nq ≤ np
    · rw [if_pos hb]
      apply sumFinRat_congr; intro c
      by_cases hc : nd ≤ c.val ∧ c.val - nd ≤ np - (b.val - nq)
      · have hall : nq ≤ b.val ∧ nd ≤ c.val ∧ (b.val - nq) + (c.val - nd) ≤ np := by omega
        rw [if_pos hc, if_pos hall]
      · have hnot : ¬(nq ≤ b.val ∧ nd ≤ c.val ∧ (b.val - nq) + (c.val - nd) ≤ np) := by omega
        rw [if_neg hc, if_neg hnot]; grind
    · rw [if_neg hb]
      symm; apply sumFinRat_zero; intro c
      have hnot : ¬(nq ≤ b.val ∧ nd ≤ c.val ∧ (b.val - nq) + (c.val - nd) ≤ np) := by omega
      rw [if_neg hnot]; grind
  rw [sumListRat_map_congr _ hterm]
  unfold sumFinRat
  rw [sumListRat_map_swap]
  apply sumListRat_map_congr; intro b _
  rw [sumListRat_map_swap]
  apply sumListRat_map_congr; intro c _
  rw [← sumListRat_map_mul_right, ← sumListRat_map_mul_right]

/-- Degree bound on `A4_coeffZY`: `coeffZY Z Y b c = 0` whenever `b > 2r`, `c > 2r`, or `b + c > 3r`. -/
theorem A4_coeffZY_sum_gt {w : IntVec n} (hw : L.IsShortest w) (Z Y : Rat) :
    (∀ b c : Nat, 2 * L.loss w < b → b ≤ L.normNat w → c ≤ L.normNat w → L.A4_coeffZY w Z Y b c = 0) ∧
    (∀ b c : Nat, 2 * L.loss w < c → b ≤ L.normNat w → c ≤ L.normNat w → L.A4_coeffZY w Z Y b c = 0) ∧
    (∀ j : Nat, 3 * L.loss w < j → j ≤ L.normNat w → ∀ b : Nat, b ≤ j → L.A4_coeffZY w Z Y b (j - b) = 0) := by
  let r := L.loss w
  let N := L.normNat w
  obtain ⟨classPairs, _, hcp_ok, _, hA4_eq⟩ := L.A4_class_decomp hw
  have hcp_loss : ∀ bf ∈ classPairs, L.IsShortest bf.1 ∧ L.IsShortest bf.2 ∧ L.loss bf.1 ≤ r ∧ L.loss bf.2 ≤ r := by
    intro bf hbf
    obtain ⟨horth, hmem⟩ := hcp_ok bf hbf
    have hsh : L.IsShortest (addInt bf.1 bf.2) :=
      IsShortest.of_sameMod2_eq_norm L hw (L.mem_shortestLifts.mp hmem).1 (L.mem_shortestLifts.mp hmem).2
    have hb1 := L.partition_sub_shortest_left hsh horth
    have hb2 := L.partition_sub_shortest_right hsh horth
    have hloss_eq : L.loss (addInt bf.1 bf.2) = r := L.loss_eq_of_mem_shortestLifts hw hmem
    have hl1 := L.loss_mono hsh horth
    have hl2 : L.loss bf.2 ≤ L.loss (addInt bf.1 bf.2) := by
      have hcomm : addInt bf.1 bf.2 = addInt bf.2 bf.1 := by funext i; simp [addInt]; omega
      rw [hcomm] at hsh ⊢
      exact L.loss_mono hsh (L.dotI_comm _ _ ▸ horth)
    exact ⟨hb1, hb2, by omega, by omega⟩
  have hdegV : ∀ X : Rat, ∀ b : Nat, 2 * r < b → b ≤ N →
      sumFinRat (fun c : Fin (N + 1) => L.A4_coeffZY w Z Y b c.val * X ^ c.val) = 0 := by
    intro X b hb hbN
    let P1 : RatPoly := polyTrunc (N + 1) fun k =>
      sumFinRat (fun c : Fin (N + 1) => L.A4_coeffZY w Z Y k c.val * X ^ c.val)
    let P2 : RatPoly := polyTrunc (2 * r + 1) fun k =>
      sumListRat (classPairs.map fun bf => (L.H_poly bf.1 (Z - X - Y)).coeff k * L.H_eval bf.2 X Y)
    have hPeq : P1 = P2 := by
      apply poly_eq_of_eval_eq; intro V
      have he1 : P1.eval V = L.A4_eval w (Z - V - X - Y) V X Y := by
        rw [L.A4_coeffZY_expand w Z Y V X]; unfold RatPoly.eval
        rw [← sumFinRat_truncate (polyTrunc_len_le _ _) (fun k : Fin (N + 1) => P1.coeff k.val * V ^ k.val)
          (fun k hk => by rw [P1.zero_above k.val hk]; simp)]
        apply sumFinRat_congr; intro k
        simp only [P1, polyTrunc_coeff, k.isLt, ite_true, ← sumFinRat_mul_right]
        apply sumFinRat_congr; intro c; grind
      have he2 : P2.eval V = L.A4_eval w (Z - V - X - Y) V X Y := by
        rw [hA4_eq (Z - V - X - Y) V X Y]; unfold RatPoly.eval
        rw [← sumFinRat_truncate (polyTrunc_len_le _ _) (fun k : Fin (2 * r + 1) => P2.coeff k.val * V ^ k.val)
          (fun k hk => by rw [P2.zero_above k.val hk]; simp)]
        unfold sumFinRat
        rw [sumListRat_map_congr _ (g := fun k : Fin (2 * r + 1) =>
            sumListRat (classPairs.map fun bf => (L.H_poly bf.1 (Z - X - Y)).coeff k.val * L.H_eval bf.2 X Y * V ^ k.val))
          (fun k _ => by
            have hk : P2.coeff k.val = sumListRat (classPairs.map fun bf => (L.H_poly bf.1 (Z - X - Y)).coeff k.val * L.H_eval bf.2 X Y) := by
              simp only [P2, polyTrunc_coeff, k.isLt, ite_true]
            rw [hk, ← sumListRat_map_mul_right])]
        rw [sumListRat_map_swap]
        apply sumListRat_map_congr; intro bf hbf
        have hlenb : (L.H_poly bf.1 (Z - X - Y)).len ≤ 2 * r + 1 :=
          Nat.le_trans (polyTrunc_len_le _ _) (by have := (hcp_loss bf hbf).2.2.1; omega)
        have hcongr : sumListRat ((List.finRange (2 * r + 1)).map fun k =>
            (L.H_poly bf.1 (Z - X - Y)).coeff k.val * L.H_eval bf.2 X Y * V ^ k.val) =
            sumFinRat (fun k : Fin (2 * r + 1) => (L.H_poly bf.1 (Z - X - Y)).coeff k.val * V ^ k.val) *
            L.H_eval bf.2 X Y := by
          rw [← sumFinRat_mul_right]; unfold sumFinRat; apply sumListRat_map_congr; intro k _; grind
        rw [hcongr]
        have hev : sumFinRat (fun k : Fin (2 * r + 1) => (L.H_poly bf.1 (Z - X - Y)).coeff k.val * V ^ k.val) =
            L.H_eval bf.1 (Z - V - X - Y) V := by
          have h1 : sumFinRat (fun k : Fin (2 * r + 1) => (L.H_poly bf.1 (Z - X - Y)).coeff k.val * V ^ k.val) =
              (L.H_poly bf.1 (Z - X - Y)).eval V := by
            unfold RatPoly.eval
            rw [sumFinRat_truncate hlenb (fun k : Fin (2 * r + 1) => (L.H_poly bf.1 (Z - X - Y)).coeff k.val * V ^ k.val)
              (fun k hk => by rw [(L.H_poly bf.1 (Z - X - Y)).zero_above k.val hk]; simp)]
          rw [h1, L.H_poly_eval (hcp_loss bf hbf).1, L.H_eval_symm bf.1]
          have hs : Z - X - Y - V = Z - V - X - Y := by grind
          rw [hs]
        rw [hev]
      rw [he1, he2]
    have hc := congrArg (fun p => p.coeff b) hPeq
    simp only [P1, P2, polyTrunc_coeff, show b < N + 1 by omega, ite_true,
      show ¬(b < 2 * r + 1) by omega, ite_false] at hc
    exact hc
  have hcoeff_b_gt : ∀ b c : Nat, 2 * r < b → b ≤ N → c ≤ N → L.A4_coeffZY w Z Y b c = 0 := by
    intro b c hb hbN hcN
    let P : RatPoly := polyTrunc (N + 1) fun k => L.A4_coeffZY w Z Y b k
    have hP0 : P = 0 := by
      apply RatPoly.eq_zero_of_eval_all; intro X
      unfold RatPoly.eval
      rw [← sumFinRat_truncate (polyTrunc_len_le _ _) (fun k : Fin (N + 1) => P.coeff k.val * X ^ k.val)
        (fun k hk => by rw [P.zero_above k.val hk]; simp)]
      rw [sumFinRat_congr (g := fun k : Fin (N + 1) => L.A4_coeffZY w Z Y b k.val * X ^ k.val)
        (fun k => by simp only [P, polyTrunc_coeff, k.isLt, ite_true])]
      exact hdegV X b hb hbN
    have := congrArg (fun p => p.coeff c) hP0
    simp only [P, polyTrunc_coeff, show c < N + 1 by omega, ite_true, RatPoly.zero_coeff] at this
    exact this
  have hcoeff_symm : ∀ b c : Nat, b ≤ N → c ≤ N → L.A4_coeffZY w Z Y b c = L.A4_coeffZY w Z Y c b := by
    intro b c hbN hcN
    have heq_VX : ∀ V X : Rat,
        sumFinRat (fun b : Fin (N + 1) => sumFinRat (fun c : Fin (N + 1) => L.A4_coeffZY w Z Y b.val c.val * V ^ b.val * X ^ c.val)) =
        sumFinRat (fun b : Fin (N + 1) => sumFinRat (fun c : Fin (N + 1) => L.A4_coeffZY w Z Y c.val b.val * V ^ b.val * X ^ c.val)) := by
      intro V X
      rw [← L.A4_coeffZY_expand w Z Y V X, (L.A4_eval_perm w (Z - V - X - Y) V X Y).1]
      have hs : Z - V - X - Y = Z - X - V - Y := by grind
      rw [hs, L.A4_coeffZY_expand w Z Y X V, sumFinRat_swap]
      apply sumFinRat_congr; intro b; apply sumFinRat_congr; intro c; grind
    have hX : ∀ X : Rat,
        sumFinRat (fun c : Fin (N + 1) => L.A4_coeffZY w Z Y b c.val * X ^ c.val) =
        sumFinRat (fun c : Fin (N + 1) => L.A4_coeffZY w Z Y c.val b * X ^ c.val) := by
      intro X
      let P1 := polyTrunc (N + 1) fun k => sumFinRat (fun c : Fin (N + 1) => L.A4_coeffZY w Z Y k c.val * X ^ c.val)
      let P2 := polyTrunc (N + 1) fun k => sumFinRat (fun c : Fin (N + 1) => L.A4_coeffZY w Z Y c.val k * X ^ c.val)
      have hPeq : P1 = P2 := by
        apply poly_eq_of_eval_eq; intro V
        have he1 : P1.eval V = sumFinRat (fun k : Fin (N + 1) => sumFinRat (fun c : Fin (N + 1) => L.A4_coeffZY w Z Y k.val c.val * V ^ k.val * X ^ c.val)) := by
          unfold RatPoly.eval
          rw [← sumFinRat_truncate (polyTrunc_len_le _ _) (fun k : Fin (N + 1) => P1.coeff k.val * V ^ k.val)
            (fun k hk => by rw [P1.zero_above k.val hk]; simp)]
          apply sumFinRat_congr; intro k
          simp only [P1, polyTrunc_coeff, k.isLt, ite_true, ← sumFinRat_mul_right]
          apply sumFinRat_congr; intro c; grind
        have he2 : P2.eval V = sumFinRat (fun k : Fin (N + 1) => sumFinRat (fun c : Fin (N + 1) => L.A4_coeffZY w Z Y c.val k.val * V ^ k.val * X ^ c.val)) := by
          unfold RatPoly.eval
          rw [← sumFinRat_truncate (polyTrunc_len_le _ _) (fun k : Fin (N + 1) => P2.coeff k.val * V ^ k.val)
            (fun k hk => by rw [P2.zero_above k.val hk]; simp)]
          apply sumFinRat_congr; intro k
          simp only [P2, polyTrunc_coeff, k.isLt, ite_true, ← sumFinRat_mul_right]
          apply sumFinRat_congr; intro c; grind
        rw [he1, he2, heq_VX V X]
      have := congrArg (fun p => p.coeff b) hPeq
      simp only [P1, P2, polyTrunc_coeff, show b < N + 1 by omega, ite_true] at this
      exact this
    let Q1 := polyTrunc (N + 1) fun k => L.A4_coeffZY w Z Y b k
    let Q2 := polyTrunc (N + 1) fun k => L.A4_coeffZY w Z Y k b
    have hQeq : Q1 = Q2 := by
      apply poly_eq_of_eval_eq; intro X
      have he1 : Q1.eval X = sumFinRat (fun k : Fin (N + 1) => L.A4_coeffZY w Z Y b k.val * X ^ k.val) := by
        unfold RatPoly.eval
        rw [← sumFinRat_truncate (polyTrunc_len_le _ _) (fun k : Fin (N + 1) => Q1.coeff k.val * X ^ k.val)
          (fun k hk => by rw [Q1.zero_above k.val hk]; simp)]
        apply sumFinRat_congr; intro k; simp [Q1, polyTrunc_coeff, k.isLt]
      have he2 : Q2.eval X = sumFinRat (fun k : Fin (N + 1) => L.A4_coeffZY w Z Y k.val b * X ^ k.val) := by
        unfold RatPoly.eval
        rw [← sumFinRat_truncate (polyTrunc_len_le _ _) (fun k : Fin (N + 1) => Q2.coeff k.val * X ^ k.val)
          (fun k hk => by rw [Q2.zero_above k.val hk]; simp)]
        apply sumFinRat_congr; intro k; simp [Q2, polyTrunc_coeff, k.isLt]
      rw [he1, he2, hX X]
    have := congrArg (fun p => p.coeff c) hQeq
    simp only [Q1, Q2, polyTrunc_coeff, show c < N + 1 by omega, ite_true] at this
    exact this
  have hcoeff_c_gt : ∀ b c : Nat, 2 * r < c → b ≤ N → c ≤ N → L.A4_coeffZY w Z Y b c = 0 :=
    fun b c hc hbN hcN => by rw [hcoeff_symm b c hbN hcN]; exact hcoeff_b_gt c b hc hcN hbN
  refine ⟨hcoeff_b_gt, hcoeff_c_gt, ?_⟩
  intro j hj hjN
  let pj : RatPoly := polyTrunc (j + 1) fun b => L.A4_coeffZY w Z Y b (j - b)
  have hpj0 : pj = 0 := by
    apply Classical.byContradiction; intro hne
    have hdeg_le : pj.deg ≤ 2 * r := by
      apply Classical.byContradiction; intro hgt
      have hld : pj.coeff pj.deg ≠ 0 := pj.lead_ne_zero hne
      have hlen : pj.len ≤ j + 1 := polyTrunc_len_le _ _
      have hd_le : pj.deg ≤ j := by unfold RatPoly.deg; omega
      have h0 : pj.coeff pj.deg = 0 := by
        simp only [pj, polyTrunc_coeff, show pj.deg < j + 1 by omega, ite_true]
        exact hcoeff_b_gt pj.deg (j - pj.deg) (by omega) (by omega) (by omega)
      exact hld h0
    have hdvd0 : RatPoly.polyDvd (RatPoly.X ^ (j - 2 * r)) pj := by
      rw [RatPoly.dvd_X_pow_iff]; intro b hb
      simp only [pj, polyTrunc_coeff, show b < j + 1 by omega, ite_true]
      exact hcoeff_c_gt b (j - b) (by omega) (by omega) (by omega)
    let qj : RatPoly := polyTrunc (j + 1) fun k =>
      sumFinRat (fun b : Fin (j + 1) =>
        if b.val ≤ k then
          L.A4_coeffZY w Z Y b.val (j - b.val) * (binomNat (j - b.val) (k - b.val) : Rat) * (-1 : Rat) ^ (k - b.val)
        else 0)
    have hqj_eval : ∀ u : Rat, qj.eval u =
        sumFinRat (fun b : Fin (j + 1) => L.A4_coeffZY w Z Y b.val (j - b.val) * u ^ b.val * (1 - u) ^ (j - b.val)) := by
      intro u
      have hterm : ∀ b : Fin (j + 1),
          L.A4_coeffZY w Z Y b.val (j - b.val) * u ^ b.val * (1 - u) ^ (j - b.val) =
          sumFinRat (fun k : Fin (j + 1) =>
            (if b.val ≤ k.val then
              L.A4_coeffZY w Z Y b.val (j - b.val) * (binomNat (j - b.val) (k.val - b.val) : Rat) * (-1 : Rat) ^ (k.val - b.val)
            else 0) * u ^ k.val) := by
        intro b
        have hsub_rev : (1 - u) ^ (j - b.val) = sumFinRat (fun t : Fin (j - b.val + 1) =>
            (binomNat (j - b.val) t.val : Rat) * (-1 : Rat) ^ t.val * u ^ t.val) := by
          rw [rat_pow_sub_binomial 1 u (j - b.val)]
          apply sumFinRat_bij (fun i => ⟨j - b.val - i.val, by omega⟩) (fun t => ⟨j - b.val - t.val, by omega⟩)
            (fun i => by apply Fin.ext; dsimp only; omega) (fun t => by apply Fin.ext; dsimp only; omega)
          intro i
          have hsub : j - b.val - (j - b.val - i.val) = i.val := by omega
          have hsym := binomNat_sym (show i.val ≤ j - b.val by omega)
          have h1p : ∀ m : Nat, (1 : Rat) ^ m = 1 := fun m => by
            induction m with | zero => rfl | succ m ihm => rw [Rat.pow_succ, ihm]; grind
          rw [h1p]; simp only [← hsym]; grind
        rw [hsub_rev, ← sumFinRat_mul_left]
        have hsh := sumFinRat_shift (M := j - b.val) (base := b.val) (N := j) (by omega)
          (fun k => L.A4_coeffZY w Z Y b.val (j - b.val) * (binomNat (j - b.val) (k - b.val) : Rat) * (-1 : Rat) ^ (k - b.val) * u ^ k)
        have hl : sumFinRat (fun t : Fin (j - b.val + 1) =>
            L.A4_coeffZY w Z Y b.val (j - b.val) * u ^ b.val *
            ((binomNat (j - b.val) t.val : Rat) * (-1 : Rat) ^ t.val * u ^ t.val)) =
            sumFinRat (fun t : Fin (j - b.val + 1) =>
              L.A4_coeffZY w Z Y b.val (j - b.val) * (binomNat (j - b.val) (b.val + t.val - b.val) : Rat) *
              (-1 : Rat) ^ (b.val + t.val - b.val) * u ^ (b.val + t.val)) := by
          apply sumFinRat_congr; intro t
          have hsub : b.val + t.val - b.val = t.val := by omega
          rw [hsub, rat_pow_add_exp u]; grind
        rw [hl, hsh]
        apply sumFinRat_congr; intro k
        by_cases hk : b.val ≤ k.val
        · have hk2 : k.val - b.val ≤ j - b.val := by omega
          rw [if_pos ⟨hk, hk2⟩, if_pos hk]
        · have hnot : ¬(b.val ≤ k.val ∧ k.val - b.val ≤ j - b.val) := fun h => hk h.1
          rw [if_neg hnot, if_neg hk]; grind
      rw [sumFinRat_congr hterm, sumFinRat_swap]
      unfold RatPoly.eval
      rw [← sumFinRat_truncate (polyTrunc_len_le _ _) (fun k : Fin (j + 1) => qj.coeff k.val * u ^ k.val)
        (fun k hk => by rw [qj.zero_above k.val hk]; simp)]
      apply sumFinRat_congr; intro k
      simp only [qj, polyTrunc_coeff, k.isLt, ite_true, ← sumFinRat_mul_right]
    have hqj_zero_gt : ∀ k : Nat, 2 * r < k → qj.coeff k = 0 := by
      intro k hk
      let P_S (u : Rat) : RatPoly := polyTrunc (2 * N + 1) fun m =>
        sumFinRat (fun b : Fin (N + 1) =>
          if b.val ≤ m ∧ m - b.val ≤ N then L.A4_coeffZY w Z Y b.val (m - b.val) * u ^ b.val * (1 - u) ^ (m - b.val) else 0)
      let H2_coeff (bf2 : IntVec n) (m : Nat) : Rat :=
        sumListRat ((L.shortestLifts bf2).map fun x =>
          sumListRat ((L.shortestLifts bf2).map fun y =>
            let a := L.halfDiffNorm x y; let d' := L.halfSumNorm x y
            if m ≤ a then (binomNat a m : Rat) * (-1 : Rat) ^ m * (Z - Y) ^ (a - m) * Y ^ d' else 0))
      have hH2_eval : ∀ bf2 : IntVec n, ∀ S : Rat,
          L.H_eval bf2 (Z - S - Y) Y =
          sumFinRat (fun m : Fin (L.normNat bf2 + 1) => H2_coeff bf2 m.val * S ^ m.val) := by
        intro bf2 S; unfold H_eval H2_coeff
        have hterm : ∀ x ∈ L.shortestLifts bf2, ∀ y ∈ L.shortestLifts bf2,
            (Z - S - Y) ^ L.halfDiffNorm x y * Y ^ L.halfSumNorm x y =
            sumFinRat (fun m : Fin (L.normNat bf2 + 1) =>
              (if m.val ≤ L.halfDiffNorm x y then
                (binomNat (L.halfDiffNorm x y) m.val : Rat) * (-1 : Rat) ^ m.val *
                (Z - Y) ^ (L.halfDiffNorm x y - m.val) * Y ^ L.halfSumNorm x y
              else 0) * S ^ m.val) := by
          intro x hx y hy
          have hab := (L.halfDiff_add_halfSum hx hy).1
          have heq : Z - S - Y = (Z - Y) - S := by grind
          rw [heq, rat_pow_sub_binomial (Z - Y) S (L.halfDiffNorm x y)]
          have hbij : sumFinRat (fun i : Fin (L.halfDiffNorm x y + 1) =>
              (binomNat (L.halfDiffNorm x y) i.val : Rat) * (-1 : Rat) ^ (L.halfDiffNorm x y - i.val) *
              S ^ (L.halfDiffNorm x y - i.val) * (Z - Y) ^ i.val) =
              sumFinRat (fun m : Fin (L.halfDiffNorm x y + 1) =>
                (binomNat (L.halfDiffNorm x y) m.val : Rat) * (-1 : Rat) ^ m.val *
                (Z - Y) ^ (L.halfDiffNorm x y - m.val) * S ^ m.val) := by
            apply sumFinRat_bij (fun i => ⟨L.halfDiffNorm x y - i.val, by omega⟩)
              (fun m => ⟨L.halfDiffNorm x y - m.val, by omega⟩)
              (fun i => by apply Fin.ext; dsimp only; omega) (fun m => by apply Fin.ext; dsimp only; omega)
            intro i
            have hsub : L.halfDiffNorm x y - (L.halfDiffNorm x y - i.val) = i.val := by omega
            have hsym := binomNat_sym (show i.val ≤ L.halfDiffNorm x y by omega)
            dsimp only; rw [hsub, hsym]; grind
          rw [hbij, ← sumFinRat_mul_right]
          rw [sumFinRat_truncate (A := L.halfDiffNorm x y + 1) (B := L.normNat bf2 + 1) (by omega)
            (fun m => (if m.val ≤ L.halfDiffNorm x y then
                (binomNat (L.halfDiffNorm x y) m.val : Rat) * (-1 : Rat) ^ m.val *
                (Z - Y) ^ (L.halfDiffNorm x y - m.val) * Y ^ L.halfSumNorm x y
              else 0) * S ^ m.val)
            (fun m hm => by rw [if_neg (by omega)]; grind)]
          apply sumFinRat_congr; intro m
          rw [if_pos (show m.val ≤ L.halfDiffNorm x y by omega)]; grind
        rw [sumListRat_map_congr _ (fun x hx => sumListRat_map_congr _ (fun y hy => hterm x hx y hy))]
        unfold sumFinRat
        rw [sumListRat_map_congr _ (fun x _ => sumListRat_map_swap _ _ _)]
        rw [sumListRat_map_swap]
        apply sumListRat_map_congr; intro m _
        rw [← sumListRat_map_mul_right]
        apply sumListRat_map_congr; intro x _; rw [← sumListRat_map_mul_right]
      let Q_S (u : Rat) : RatPoly := polyTrunc (2 * N + 1) fun m =>
        sumListRat (classPairs.map fun bf =>
          if L.normNat bf.1 ≤ m ∧ m - L.normNat bf.1 ≤ L.normNat bf.2 then
            (L.H_poly bf.1 1).eval u * H2_coeff bf.2 (m - L.normNat bf.1)
          else 0)
      have hPQ_u : ∀ u : Rat, P_S u = Q_S u := by
        intro u; apply poly_eq_of_eval_eq; intro S
        have hmp : ∀ (a b' : Rat) (t : Nat), (a * b') ^ t = a ^ t * b' ^ t := fun a b' t => by
          induction t with | zero => simp | succ t iht => rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, iht]; grind
        have heP : (P_S u).eval S = L.A4_eval w (Z - S - Y) (u * S) ((1 - u) * S) Y := by
          have hS : Z - S - Y = Z - u * S - (1 - u) * S - Y := by grind
          rw [hS, L.A4_coeffZY_expand w Z Y (u * S) ((1 - u) * S)]
          unfold RatPoly.eval
          rw [← sumFinRat_truncate (polyTrunc_len_le _ _) (fun m : Fin (2 * N + 1) => (P_S u).coeff m.val * S ^ m.val)
            (fun m hm => by rw [(P_S u).zero_above m.val hm]; simp)]
          rw [sumFinRat_congr (g := fun m : Fin (2 * N + 1) =>
              sumFinRat (fun b : Fin (N + 1) =>
                (if b.val ≤ m.val ∧ m.val - b.val ≤ N then L.A4_coeffZY w Z Y b.val (m.val - b.val) * u ^ b.val * (1 - u) ^ (m.val - b.val) else 0) * S ^ m.val))
            (fun m => by
              have hm : (P_S u).coeff m.val = sumFinRat (fun b : Fin (N + 1) =>
                  if b.val ≤ m.val ∧ m.val - b.val ≤ N then L.A4_coeffZY w Z Y b.val (m.val - b.val) * u ^ b.val * (1 - u) ^ (m.val - b.val) else 0) := by
                simp only [P_S, polyTrunc_coeff, m.isLt, ite_true]
              rw [hm, ← sumFinRat_mul_right])]
          rw [sumFinRat_swap]
          apply sumFinRat_congr; intro b
          have hsh := sumFinRat_shift (M := N) (base := b.val) (N := 2 * N) (by omega)
            (fun m => L.A4_coeffZY w Z Y b.val (m - b.val) * u ^ b.val * (1 - u) ^ (m - b.val) * S ^ m)
          have hrew : sumFinRat (fun m : Fin (2 * N + 1) =>
              (if b.val ≤ m.val ∧ m.val - b.val ≤ N then
                L.A4_coeffZY w Z Y b.val (m.val - b.val) * u ^ b.val * (1 - u) ^ (m.val - b.val)
              else 0) * S ^ m.val) =
              sumFinRat (fun m : Fin (2 * N + 1) =>
                if b.val ≤ m.val ∧ m.val - b.val ≤ N then
                  L.A4_coeffZY w Z Y b.val (m.val - b.val) * u ^ b.val * (1 - u) ^ (m.val - b.val) * S ^ m.val
                else 0) := by
            apply sumFinRat_congr; intro m
            by_cases hm : b.val ≤ m.val ∧ m.val - b.val ≤ N
            · rw [if_pos hm, if_pos hm]
            · rw [if_neg hm, if_neg hm]; grind
          rw [hrew, ← hsh]
          apply sumFinRat_congr; intro c
          have hsub : b.val + c.val - b.val = c.val := by omega
          rw [hsub, rat_pow_add_exp S, hmp u S b.val, hmp (1 - u) S c.val]; grind
        have heQ : (Q_S u).eval S = L.A4_eval w (Z - S - Y) (u * S) ((1 - u) * S) Y := by
          rw [(L.A4_eval_perm w (Z - S - Y) (u * S) ((1 - u) * S) Y).2.1, hA4_eq]
          unfold RatPoly.eval
          rw [← sumFinRat_truncate (polyTrunc_len_le _ _) (fun m : Fin (2 * N + 1) => (Q_S u).coeff m.val * S ^ m.val)
            (fun m hm => by rw [(Q_S u).zero_above m.val hm]; simp)]
          unfold sumFinRat
          rw [sumListRat_map_congr _ (g := fun m : Fin (2 * N + 1) =>
              sumListRat (classPairs.map fun bf =>
                (if L.normNat bf.1 ≤ m.val ∧ m.val - L.normNat bf.1 ≤ L.normNat bf.2 then
                  (L.H_poly bf.1 1).eval u * H2_coeff bf.2 (m.val - L.normNat bf.1)
                else 0) * S ^ m.val))
            (fun m _ => by
              have hm : (Q_S u).coeff m.val = sumListRat (classPairs.map fun bf =>
                  if L.normNat bf.1 ≤ m.val ∧ m.val - L.normNat bf.1 ≤ L.normNat bf.2 then
                    (L.H_poly bf.1 1).eval u * H2_coeff bf.2 (m.val - L.normNat bf.1)
                  else 0) := by
                simp only [Q_S, polyTrunc_coeff, m.isLt, ite_true]
              rw [hm, ← sumListRat_map_mul_right])]
          rw [sumListRat_map_swap]
          apply sumListRat_map_congr; intro bf hbf
          obtain ⟨horth_bf, hmem_bf⟩ := hcp_ok bf hbf
          have htot_bf : L.normNat bf.1 + L.normNat bf.2 = N := by
            have hn := (L.mem_shortestLifts.mp hmem_bf).2
            rw [L.normI_add, horth_bf] at hn
            have hn1 := L.normNat_cast bf.1; have hn2 := L.normNat_cast bf.2; have hn3 := L.normNat_cast w
            omega
          have hH1_hom : L.H_eval bf.1 (u * S) ((1 - u) * S) = (L.H_poly bf.1 1).eval u * S ^ L.normNat bf.1 := by
            rw [L.H_poly_eval (hcp_loss bf hbf).1 1 u]
            unfold H_eval
            rw [← sumListRat_map_mul_right]
            apply sumListRat_map_congr; intro x hx
            rw [← sumListRat_map_mul_right]
            apply sumListRat_map_congr; intro y hy
            have hab := (L.halfDiff_add_halfSum hx hy).1
            rw [hmp u S, hmp (1 - u) S, ← hab, rat_pow_add_exp]; grind
          rw [hH1_hom, hH2_eval bf.2 S]
          change sumFinRat (fun m : Fin (2 * N + 1) =>
            (if L.normNat bf.1 ≤ m.val ∧ m.val - L.normNat bf.1 ≤ L.normNat bf.2 then
              (L.H_poly bf.1 1).eval u * H2_coeff bf.2 (m.val - L.normNat bf.1)
            else 0) * S ^ m.val) = _
          have hrew : sumFinRat (fun m : Fin (2 * N + 1) =>
              (if L.normNat bf.1 ≤ m.val ∧ m.val - L.normNat bf.1 ≤ L.normNat bf.2 then
                (L.H_poly bf.1 1).eval u * H2_coeff bf.2 (m.val - L.normNat bf.1)
              else 0) * S ^ m.val) =
              sumFinRat (fun m : Fin (2 * N + 1) =>
                if L.normNat bf.1 ≤ m.val ∧ m.val - L.normNat bf.1 ≤ L.normNat bf.2 then
                  (L.H_poly bf.1 1).eval u * H2_coeff bf.2 (m.val - L.normNat bf.1) * S ^ m.val
                else 0) := by
            apply sumFinRat_congr; intro m
            by_cases hm : L.normNat bf.1 ≤ m.val ∧ m.val - L.normNat bf.1 ≤ L.normNat bf.2
            · rw [if_pos hm, if_pos hm]
            · rw [if_neg hm, if_neg hm]; grind
          have hsh := sumFinRat_shift (M := L.normNat bf.2) (base := L.normNat bf.1) (N := 2 * N) (by omega)
            (fun m => (L.H_poly bf.1 1).eval u * H2_coeff bf.2 (m - L.normNat bf.1) * S ^ m)
          rw [hrew, ← hsh, ← sumFinRat_mul_left]
          apply sumFinRat_congr; intro t
          have hsub : L.normNat bf.1 + t.val - L.normNat bf.1 = t.val := by omega
          rw [hsub, rat_pow_add_exp S]; grind
        rw [heP, heQ]
      let qj_rhs : RatPoly := polyTrunc (2 * r + 1) fun t =>
        sumListRat (classPairs.map fun bf =>
          if L.normNat bf.1 ≤ j ∧ j - L.normNat bf.1 ≤ L.normNat bf.2 then
            (L.H_poly bf.1 1).coeff t * H2_coeff bf.2 (j - L.normNat bf.1)
          else 0)
      have hqj_eq : qj = qj_rhs := by
        apply poly_eq_of_eval_eq; intro u
        rw [hqj_eval u]
        have hcoeff_j := congrArg (fun p => p.coeff j) (hPQ_u u)
        simp only [P_S, Q_S, polyTrunc_coeff, show j < 2 * N + 1 by omega, ite_true] at hcoeff_j
        have hlhs_j : sumFinRat (fun b : Fin (j + 1) => L.A4_coeffZY w Z Y b.val (j - b.val) * u ^ b.val * (1 - u) ^ (j - b.val)) =
            sumFinRat (fun b : Fin (N + 1) =>
              if b.val ≤ j ∧ j - b.val ≤ N then L.A4_coeffZY w Z Y b.val (j - b.val) * u ^ b.val * (1 - u) ^ (j - b.val) else 0) := by
          rw [sumFinRat_truncate (A := j + 1) (B := N + 1) (by omega)
            (fun b => if b.val ≤ j ∧ j - b.val ≤ N then L.A4_coeffZY w Z Y b.val (j - b.val) * u ^ b.val * (1 - u) ^ (j - b.val) else 0)
            (fun b hb => by rw [if_neg (by omega)])]
          apply sumFinRat_congr; intro b; rw [if_pos (show b.val ≤ j ∧ j - b.val ≤ N by omega)]
        rw [hlhs_j, hcoeff_j]
        symm
        have hrhs_ev : qj_rhs.eval u =
            sumFinRat (fun t : Fin (2 * r + 1) => qj_rhs.coeff t.val * u ^ t.val) := by
          unfold RatPoly.eval
          rw [sumFinRat_truncate (polyTrunc_len_le _ _) (fun t : Fin (2 * r + 1) => qj_rhs.coeff t.val * u ^ t.val)
            (fun t ht => by rw [qj_rhs.zero_above t.val ht]; simp)]
        rw [hrhs_ev]
        unfold sumFinRat
        rw [sumListRat_map_congr _ (g := fun t : Fin (2 * r + 1) =>
            sumListRat (classPairs.map fun bf =>
              (if L.normNat bf.1 ≤ j ∧ j - L.normNat bf.1 ≤ L.normNat bf.2 then
                (L.H_poly bf.1 1).coeff t.val * H2_coeff bf.2 (j - L.normNat bf.1)
              else 0) * u ^ t.val))
          (fun t _ => by
            have ht : qj_rhs.coeff t.val = sumListRat (classPairs.map fun bf =>
                if L.normNat bf.1 ≤ j ∧ j - L.normNat bf.1 ≤ L.normNat bf.2 then
                  (L.H_poly bf.1 1).coeff t.val * H2_coeff bf.2 (j - L.normNat bf.1)
                else 0) := by
              simp only [qj_rhs, polyTrunc_coeff, t.isLt, ite_true]
            rw [ht, ← sumListRat_map_mul_right])]
        rw [sumListRat_map_swap]
        apply sumListRat_map_congr; intro bf hbf
        by_cases hcond : L.normNat bf.1 ≤ j ∧ j - L.normNat bf.1 ≤ L.normNat bf.2
        · rw [if_pos hcond]
          have hlenb : (L.H_poly bf.1 1).len ≤ 2 * r + 1 :=
            Nat.le_trans (polyTrunc_len_le _ _) (by have := (hcp_loss bf hbf).2.2.1; omega)
          have hev : sumListRat ((List.finRange (2 * r + 1)).map fun t =>
              (if L.normNat bf.1 ≤ j ∧ j - L.normNat bf.1 ≤ L.normNat bf.2 then
                (L.H_poly bf.1 1).coeff t.val * H2_coeff bf.2 (j - L.normNat bf.1)
              else 0) * u ^ t.val) =
              sumFinRat (fun t : Fin (2 * r + 1) => (L.H_poly bf.1 1).coeff t.val * u ^ t.val) *
              H2_coeff bf.2 (j - L.normNat bf.1) := by
            rw [← sumFinRat_mul_right]; unfold sumFinRat
            apply sumListRat_map_congr; intro t _; rw [if_pos hcond]; grind
          rw [hev]; congr 1
          have hevb : sumFinRat (fun t : Fin (2 * r + 1) => (L.H_poly bf.1 1).coeff t.val * u ^ t.val) =
              (L.H_poly bf.1 1).eval u := by
            unfold RatPoly.eval
            rw [sumFinRat_truncate hlenb (fun t : Fin (2 * r + 1) => (L.H_poly bf.1 1).coeff t.val * u ^ t.val)
              (fun t ht => by rw [(L.H_poly bf.1 1).zero_above t.val ht]; simp)]
          exact hevb
        · rw [if_neg hcond]; apply sumListRat_map_zero; intro t _; rw [if_neg hcond]; grind
      rw [hqj_eq]
      simp only [qj_rhs, polyTrunc_coeff, show ¬(k < 2 * r + 1) by omega, ite_false]
    let factor : RatPoly := (List.finRange (2 * r + 1)).foldr
      (fun k acc => RatPoly.C (qj.coeff k.val) * RatPoly.X ^ k.val * (RatPoly.X + 1) ^ (2 * r - k.val) + acc) 0
    have hpj_factor : pj = (RatPoly.X + 1) ^ (j - 2 * r) * factor := by
      apply poly_eq_of_eval_eq; intro t
      rw [RatPoly.eval_mul, RatPoly.eval_pow, RatPoly.eval_add, RatPoly.eval_X, RatPoly.eval_one]
      have hfac_eval : factor.eval t = sumFinRat (fun k : Fin (2 * r + 1) =>
          qj.coeff k.val * t ^ k.val * (t + 1) ^ (2 * r - k.val)) := by
        have go : ∀ l : List (Fin (2 * r + 1)),
            (l.foldr (fun k acc => RatPoly.C (qj.coeff k.val) * RatPoly.X ^ k.val * (RatPoly.X + 1) ^ (2 * r - k.val) + acc) 0).eval t =
            sumListRat (l.map fun k => qj.coeff k.val * t ^ k.val * (t + 1) ^ (2 * r - k.val)) := by
          intro l; induction l with
          | nil => simp [RatPoly.eval_zero]
          | cons k l ih =>
            simp only [List.foldr_cons, List.map_cons, sumListRat_cons, RatPoly.eval_add,
              RatPoly.eval_mul, RatPoly.eval_C, RatPoly.eval_pow, RatPoly.eval_X, RatPoly.eval_one, ih]
        exact go (List.finRange (2 * r + 1))
      rw [hfac_eval, ← sumFinRat_mul_left]
      have hprod : sumFinRat (fun k : Fin (2 * r + 1) =>
          (t + 1) ^ (j - 2 * r) * (qj.coeff k.val * t ^ k.val * (t + 1) ^ (2 * r - k.val))) =
          sumFinRat (fun k : Fin (j + 1) => qj.coeff k.val * t ^ k.val * (t + 1) ^ (j - k.val)) := by
        rw [sumFinRat_truncate (A := 2 * r + 1) (B := j + 1) (by omega)
          (fun k => qj.coeff k.val * t ^ k.val * (t + 1) ^ (j - k.val))
          (fun k hk => by rw [hqj_zero_gt k.val (by omega)]; grind)]
        apply sumFinRat_congr; intro k
        have hexp : (j - 2 * r) + (2 * r - k.val) = j - k.val := by omega
        rw [← hexp, rat_pow_add_exp]; grind
      rw [hprod]
      have hpj_ev : pj.eval t = sumFinRat (fun b : Fin (j + 1) => L.A4_coeffZY w Z Y b.val (j - b.val) * t ^ b.val) := by
        unfold RatPoly.eval
        rw [← sumFinRat_truncate (polyTrunc_len_le _ _) (fun b : Fin (j + 1) => pj.coeff b.val * t ^ b.val)
          (fun b hb => by rw [pj.zero_above b.val hb]; simp)]
        apply sumFinRat_congr; intro b; simp [pj, polyTrunc_coeff, b.isLt]
      rw [hpj_ev]
      rw [sumFinRat_congr (f := fun k : Fin (j + 1) =>
          qj.coeff k.val * t ^ k.val * (t + 1) ^ (j - k.val)) (g := fun k : Fin (j + 1) =>
          sumFinRat (fun b : Fin (j + 1) =>
            (if b.val ≤ k.val then
              L.A4_coeffZY w Z Y b.val (j - b.val) * (binomNat (j - b.val) (k.val - b.val) : Rat) * (-1 : Rat) ^ (k.val - b.val)
            else 0) * t ^ k.val * (t + 1) ^ (j - k.val)))
        (fun k => by
          have hk : qj.coeff k.val = sumFinRat (fun b : Fin (j + 1) =>
              if b.val ≤ k.val then
                L.A4_coeffZY w Z Y b.val (j - b.val) * (binomNat (j - b.val) (k.val - b.val) : Rat) * (-1 : Rat) ^ (k.val - b.val)
              else 0) := by simp only [qj, polyTrunc_coeff, k.isLt, ite_true]
          rw [hk, ← sumFinRat_mul_right, ← sumFinRat_mul_right])]
      rw [sumFinRat_swap]
      apply sumFinRat_congr; intro b
      have hsh := sumFinRat_shift (M := j - b.val) (base := b.val) (N := j) (by omega)
        (fun k => L.A4_coeffZY w Z Y b.val (j - b.val) * (binomNat (j - b.val) (k - b.val) : Rat) *
          (-1 : Rat) ^ (k - b.val) * t ^ k * (t + 1) ^ (j - k))
      have hrew : sumFinRat (fun k : Fin (j + 1) =>
          (if b.val ≤ k.val then
            L.A4_coeffZY w Z Y b.val (j - b.val) * (binomNat (j - b.val) (k.val - b.val) : Rat) * (-1 : Rat) ^ (k.val - b.val)
          else 0) * t ^ k.val * (t + 1) ^ (j - k.val)) =
          sumFinRat (fun k : Fin (j + 1) =>
            if b.val ≤ k.val ∧ k.val - b.val ≤ j - b.val then
              L.A4_coeffZY w Z Y b.val (j - b.val) * (binomNat (j - b.val) (k.val - b.val) : Rat) *
              (-1 : Rat) ^ (k.val - b.val) * t ^ k.val * (t + 1) ^ (j - k.val)
            else 0) := by
        apply sumFinRat_congr; intro k
        by_cases hk : b.val ≤ k.val
        · rw [if_pos hk, if_pos ⟨hk, by omega⟩]
        · have hnot : ¬(b.val ≤ k.val ∧ k.val - b.val ≤ j - b.val) := fun h => hk h.1
          rw [if_neg hk, if_neg hnot]; grind
      rw [hrew, ← hsh]
      have hbin_one : sumFinRat (fun s : Fin (j - b.val + 1) =>
          (binomNat (j - b.val) s.val : Rat) * (-1 : Rat) ^ s.val * t ^ s.val * (t + 1) ^ (j - b.val - s.val)) = 1 := by
        have hsub := rat_pow_sub_binomial (t + 1) t (j - b.val)
        have h1 : (t + 1 - t : Rat) = 1 := by grind
        have h1p : ∀ m : Nat, (1 : Rat) ^ m = 1 := fun m => by
          induction m with | zero => rfl | succ m ihm => rw [Rat.pow_succ, ihm]; grind
        rw [h1, h1p] at hsub
        exact Eq.trans (b := sumFinRat (fun i : Fin (j - b.val + 1) =>
            (binomNat (j - b.val) i.val : Rat) * (-1 : Rat) ^ (j - b.val - i.val) *
            t ^ (j - b.val - i.val) * (t + 1) ^ i.val)) (by
          apply sumFinRat_bij (fun s => ⟨j - b.val - s.val, by omega⟩) (fun i => ⟨j - b.val - i.val, by omega⟩)
            (fun s => by apply Fin.ext; dsimp only; omega) (fun i => by apply Fin.ext; dsimp only; omega)
          intro s
          have hsub2 : j - b.val - (j - b.val - s.val) = s.val := by omega
          have hsym := binomNat_sym (show s.val ≤ j - b.val by omega)
          dsimp only; rw [hsub2, hsym]) hsub.symm
      have hpull : sumFinRat (fun s : Fin (j - b.val + 1) =>
          L.A4_coeffZY w Z Y b.val (j - b.val) * (binomNat (j - b.val) (b.val + s.val - b.val) : Rat) *
          (-1 : Rat) ^ (b.val + s.val - b.val) * t ^ (b.val + s.val) * (t + 1) ^ (j - (b.val + s.val))) =
          L.A4_coeffZY w Z Y b.val (j - b.val) * t ^ b.val *
          sumFinRat (fun s : Fin (j - b.val + 1) =>
            (binomNat (j - b.val) s.val : Rat) * (-1 : Rat) ^ s.val * t ^ s.val * (t + 1) ^ (j - b.val - s.val)) := by
        rw [← sumFinRat_mul_left]
        apply sumFinRat_congr; intro s
        have h1 : b.val + s.val - b.val = s.val := by omega
        have h2 : j - (b.val + s.val) = j - b.val - s.val := by omega
        rw [h1, h2, rat_pow_add_exp t]; grind
      rw [hpull, hbin_one, Rat.mul_one]
    have hdvd1 : RatPoly.polyDvd ((RatPoly.X + 1) ^ (j - 2 * r)) pj := ⟨factor, hpj_factor⟩
    have hord := RatPoly.ord_zero_add_ord_neg_one_le_deg hne hdvd0 hdvd1
    omega
  intro b hb
  have := congrArg (fun p => p.coeff b) hpj0
  simp only [pj, polyTrunc_coeff, show b < j + 1 by omega, ite_true, RatPoly.zero_coeff] at this
  exact this

end IntLattice

end FJ.Lattices.LongShadows
