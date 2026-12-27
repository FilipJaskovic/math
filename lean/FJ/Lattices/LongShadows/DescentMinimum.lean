import FJ.Lattices.LongShadows.DescentDegree

/-!
# Section 2. The smallest part retaining the loss

The two degree bounds survive division by the minimal power of the
remaining sum. On its zero locus the surviving leading coefficients
are positive, yielding the descent inequality.
-/

namespace FJ.Lattices.LongShadows

open Classical

namespace IntLattice

variable {n : Nat} (L : IntLattice n)

set_option maxHeartbeats 500000 in
/-- **Theorem 2.1 (`thm:descent`)**:
Let `w = c + e` be an orthogonal partition of a shortest lift `w` with `u(c) = u(w)` and `c` of
minimum norm among all parts of all shortest lifts of `w` retaining `u = u(w)`. Then
`c^2 + u(e) ≤ 3 * u(w)`. -/
theorem thm_descent {w c : IntVec n} (hw : L.IsShortest w)
    (hc_part : L.IsPart w c) (hc_loss : L.loss c = L.loss w)
    (hc_min : ∀ x ∈ L.shortestLifts w, ∀ b : IntVec n, L.IsPart x b → L.loss b = L.loss w →
      L.normNat c ≤ L.normNat b) :
    L.normNat c + L.loss (subInt w c) ≤ 3 * L.loss w := by
  let r := L.loss w
  let e := subInt w c
  let N := L.normNat w
  have hc_orth : L.dotI c e = 0 := (L.isPart_iff_orth w c).mp hc_part
  have hce_eq : addInt c e = w := by funext i; simp [e, addInt, subInt]; omega
  have hc_sh : L.IsShortest c := L.partition_sub_shortest_left (hce_eq ▸ hw) hc_orth
  have he_sh : L.IsShortest e := L.partition_sub_shortest_right (hce_eq ▸ hw) hc_orth
  obtain ⟨classPairs, _, hcp_ok, hcp_cov, hA4_eq⟩ := L.A4_class_decomp hw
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
  let coeffZY := L.A4_coeffZY w
  have hA4_expand := L.A4_coeffZY_expand w
  have hcoeff_sum_gt := fun Z Y => (L.A4_coeffZY_sum_gt hw Z Y).2.2
  -- CONSEQUENCE: For EVERY `Z, Y : Rat`, `G(Z, X, Y) = [V^{2r}] A(Z - V - X - Y, V, X, Y)`
  -- has `X`-degree `≤ r`, AND equals `∑_{bf, u(bf.1) = r} γ_{bf.1} * (Z - X - Y)^{σ(bf.1)} * H_{bf.2}(X, Y)`.
  let G_eval (Z X Y : Rat) : Rat :=
    sumListRat (classPairs.map fun bf =>
      if L.loss bf.1 = r then L.H_lead bf.1 * (Z - X - Y) ^ (L.sigma bf.1) * L.H_eval bf.2 X Y else 0)
  have hG_degX : ∀ Z Y : Rat,
      ∃ P : RatPoly, P.len ≤ r + 1 ∧ ∀ X : Rat, P.eval X = G_eval Z X Y := by
    intro Z Y
    refine ⟨polyTrunc (r + 1) (fun c => coeffZY Z Y (2 * r) c), polyTrunc_len_le _ _, fun X => ?_⟩
    -- Compare `[V^{2r}]` of `hA4_expand` with `[V^{2r}]` of `hA4_eq`.
    let P1 : RatPoly := polyTrunc (N + 1) fun k =>
      sumFinRat (fun c : Fin (N + 1) => coeffZY Z Y k c.val * X ^ c.val)
    let P2 : RatPoly := polyTrunc (2 * r + 1) fun k =>
      sumListRat (classPairs.map fun bf => (L.H_poly bf.1 (Z - X - Y)).coeff k * L.H_eval bf.2 X Y)
    have hPeq : P1 = P2 := by
      have hdiff : P1 - P2 = 0 := by
        apply RatPoly.eq_zero_of_eval_all; intro V
        rw [RatPoly.eval_sub]
        have he1 : P1.eval V = L.A4_eval w (Z - V - X - Y) V X Y := by
          rw [hA4_expand Z Y V X]; unfold RatPoly.eval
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
        rw [he1, he2]; grind
      have := congrArg (· + P2) hdiff; rw [poly_sub_add_cancel, RatPoly.zero_add] at this; exact this
    have h2r_le_N : 2 * r ≤ N := by have := (L.sigma_parity hw).2; omega
    have h2r := congrArg (fun p => p.coeff (2 * r)) hPeq
    simp only [P1, P2, polyTrunc_coeff, show 2 * r < N + 1 by omega, show 2 * r < 2 * r + 1 by omega, ite_true] at h2r
    have hrhs_G : sumListRat (classPairs.map fun bf => (L.H_poly bf.1 (Z - X - Y)).coeff (2 * r) * L.H_eval bf.2 X Y) =
        G_eval Z X Y := by
      apply sumListRat_map_congr; intro bf hbf
      have hlb := (hcp_loss bf hbf).2.2.1
      by_cases heq : L.loss bf.1 = r
      · rw [if_pos heq, ← heq, L.H_poly_coeff_top (hcp_loss bf hbf).1]
      · rw [if_neg heq, L.H_poly_coeff_gt (Z - X - Y) (by omega)]; grind
    rw [← hrhs_G, ← h2r]
    unfold RatPoly.eval
    rw [← sumFinRat_truncate (polyTrunc_len_le _ _)
      (fun k : Fin (r + 1) => (polyTrunc (r + 1) (fun c => coeffZY Z Y (2 * r) c)).coeff k.val * X ^ k.val)
      (fun k hk => by rw [(polyTrunc (r + 1) _).zero_above k.val hk]; simp)]
    have hrN : r ≤ N := by omega
    rw [sumFinRat_truncate (A := r + 1) (B := N + 1) (by omega)
      (fun c => coeffZY Z Y (2 * r) c.val * X ^ c.val)
      (fun c hc => by
        by_cases hsum : 2 * r + c.val ≤ N
        · have h0 := hcoeff_sum_gt Z Y (2 * r + c.val) (by omega) hsum (2 * r) (by omega)
          have hsub : 2 * r + c.val - 2 * r = c.val := by omega
          rw [hsub] at h0; dsimp only [coeffZY]; rw [h0]; grind
        · -- Also `coeffZY Z Y (2r) c = 0` whenever `2r + c > N` directly from `coeffZY` definition!
          have h0 : coeffZY Z Y (2 * r) c.val = 0 := by
            unfold coeffZY A4_coeffZY
            apply sumListRat_map_zero; intro t ht
            rcases t with ⟨p, q, d, f⟩
            obtain ⟨h1, h2, h3, h4, h5, h6, hm⟩ := L.mem_quadTuples.mp ht
            have htot : L.normNat p + L.normNat q + L.normNat d + L.normNat f = N := by
              have hn := (L.mem_shortestLifts.mp hm).2
              rw [L.normI_add, L.normI_add, L.normI_add, L.dotI_add_left, L.dotI_add_right, L.dotI_add_right,
                h1, h2, h3, h4, h5, h6] at hn
              have hn1 := L.normNat_cast p; have hn2 := L.normNat_cast q
              have hn3 := L.normNat_cast d; have hn4 := L.normNat_cast f; have hn5 := L.normNat_cast w
              dsimp only [N]; omega
            have hnot : ¬(L.normNat q ≤ 2 * r ∧ L.normNat d ≤ c.val ∧
                (2 * r - L.normNat q) + (c.val - L.normNat d) ≤ L.normNat p) := by omega
            dsimp only; rw [if_neg hnot]
          rw [h0]; grind)]
    apply sumFinRat_congr; intro c
    simp only [polyTrunc_coeff, c.isLt, ite_true]
  -- By `H_eval_symm`, `G_eval Z X Y = G_eval Z Y X`.
  have hG_symm : ∀ Z X Y : Rat, G_eval Z X Y = G_eval Z Y X := by
    intro Z X Y; unfold G_eval
    apply sumListRat_map_congr; intro bf _
    by_cases heq : L.loss bf.1 = r
    · rw [if_pos heq, if_pos heq, L.H_eval_symm bf.2 X Y]
      have hs : Z - X - Y = Z - Y - X := by grind
      rw [hs]
    · rw [if_neg heq, if_neg heq]
  -- Now divide `G_eval` by `(Z - X - Y)^h` where `h = σ(c)`.
  let h := L.sigma c
  have hh_min : ∀ bf ∈ classPairs, L.loss bf.1 = r → h ≤ L.sigma bf.1 := by
    intro bf hbf hlr
    obtain ⟨horth, hmem⟩ := hcp_ok bf hbf
    have hpart : L.IsPart (addInt bf.1 bf.2) bf.1 := by
      unfold IsPart; rw [L.dotI_add_left, L.dotI_comm bf.2 bf.1, horth]
      change L.normI bf.1 + 0 = L.normI bf.1; omega
    have hle := hc_min (addInt bf.1 bf.2) hmem bf.1 hpart hlr
    have hp1 := (L.sigma_parity hc_sh).2
    have hp2 := (L.sigma_parity (hcp_loss bf hbf).1).2
    dsimp only [h]; omega
  let Q_eval (Z X Y : Rat) : Rat :=
    sumListRat (classPairs.map fun bf =>
      if L.loss bf.1 = r then L.H_lead bf.1 * (Z - X - Y) ^ (L.sigma bf.1 - h) * L.H_eval bf.2 X Y else 0)
  have hGQ : ∀ Z X Y : Rat, G_eval Z X Y = (Z - X - Y) ^ h * Q_eval Z X Y := by
    intro Z X Y; unfold G_eval Q_eval
    rw [← sumListRat_map_mul_left]
    apply sumListRat_map_congr; intro bf hbf
    by_cases hlr : L.loss bf.1 = r
    · rw [if_pos hlr, if_pos hlr]
      have hle := hh_min bf hbf hlr
      have hexp : h + (L.sigma bf.1 - h) = L.sigma bf.1 := by omega
      have hpow := rat_pow_add_exp (Z - X - Y) h (L.sigma bf.1 - h)
      rw [hexp] at hpow; rw [hpow]; grind
    · rw [if_neg hlr, if_neg hlr]; grind
  -- Group the terms of Q(1,X,Y) by their separate powers of X and Y.
  let qCoeff (i j : Nat) : Rat :=
    sumListRat (classPairs.map fun bf =>
      if L.loss bf.1 = r then
        let k := L.sigma bf.1 - h
        L.H_lead bf.1 * sumListRat ((L.shortestLifts bf.2).map fun x =>
          sumListRat ((L.shortestLifts bf.2).map fun y =>
            let a := L.halfDiffNorm x y; let b := L.halfSumNorm x y
            if a ≤ i ∧ b ≤ j ∧ (i - a) + (j - b) ≤ k then
              (binomNat k (i - a) : Rat) * (binomNat (k - (i - a)) (j - b) : Rat) *
              (-1 : Rat) ^ ((i - a) + (j - b))
            else 0))
      else 0)
  have hQ1_expand : ∀ X Y : Rat,
      Q_eval 1 X Y = sumFinRat (fun i : Fin (N + 1) =>
        sumFinRat (fun j : Fin (N + 1) => qCoeff i.val j.val * X ^ i.val * Y ^ j.val)) := by
    intro X Y; unfold Q_eval qCoeff
    have hterm : ∀ bf ∈ classPairs,
        (if L.loss bf.1 = r then L.H_lead bf.1 * (1 - X - Y) ^ (L.sigma bf.1 - h) * L.H_eval bf.2 X Y else 0) =
        sumFinRat (fun i : Fin (N + 1) =>
          sumFinRat (fun j : Fin (N + 1) =>
            (if L.loss bf.1 = r then
              let k := L.sigma bf.1 - h
              L.H_lead bf.1 * sumListRat ((L.shortestLifts bf.2).map fun x =>
                sumListRat ((L.shortestLifts bf.2).map fun y =>
                  let a := L.halfDiffNorm x y; let b := L.halfSumNorm x y
                  if a ≤ i.val ∧ b ≤ j.val ∧ (i.val - a) + (j.val - b) ≤ k then
                    (binomNat k (i.val - a) : Rat) * (binomNat (k - (i.val - a)) (j.val - b) : Rat) *
                    (-1 : Rat) ^ ((i.val - a) + (j.val - b))
                  else 0))
            else 0) * X ^ i.val * Y ^ j.val)) := by
      intro bf hbf
      by_cases hlr : L.loss bf.1 = r
      · simp only [hlr, ite_true]
        let k := L.sigma bf.1 - h
        obtain ⟨horth_bf, hmem_bf⟩ := hcp_ok bf hbf
        have htot_bf : L.normNat bf.1 + L.normNat bf.2 = N := by
          have hn := (L.mem_shortestLifts.mp hmem_bf).2
          rw [L.normI_add, horth_bf] at hn
          have hn1 := L.normNat_cast bf.1; have hn2 := L.normNat_cast bf.2; have hn3 := L.normNat_cast w
          omega
        have hk_le : k + L.normNat bf.2 ≤ N := by
          have hsig := L.twistedOrder_le_norm (hcp_loss bf hbf).1 (SignChar.trivial n)
          change L.sigma bf.1 ≤ L.normNat bf.1 at hsig
          dsimp only [k]; omega
        unfold H_eval
        have hpull : L.H_lead bf.1 * (1 - X - Y) ^ k *
            sumListRat ((L.shortestLifts bf.2).map fun x =>
              sumListRat ((L.shortestLifts bf.2).map fun y => X ^ L.halfDiffNorm x y * Y ^ L.halfSumNorm x y)) =
            L.H_lead bf.1 * sumListRat ((L.shortestLifts bf.2).map fun x =>
              sumListRat ((L.shortestLifts bf.2).map fun y =>
                (1 - X - Y) ^ k * X ^ L.halfDiffNorm x y * Y ^ L.halfSumNorm x y)) := by
          rw [Rat.mul_assoc]; congr 1
          rw [← sumListRat_map_mul_left]
          apply sumListRat_map_congr; intro x _
          rw [← sumListRat_map_mul_left]
          apply sumListRat_map_congr; intro y _; grind
        rw [hpull]
        -- Expand `(1 - X - Y)^k * X^a * Y^b` just like before.
        have hxy : ∀ x ∈ L.shortestLifts bf.2, ∀ y ∈ L.shortestLifts bf.2,
            (1 - X - Y) ^ k * X ^ L.halfDiffNorm x y * Y ^ L.halfSumNorm x y =
            sumFinRat (fun i : Fin (N + 1) =>
              sumFinRat (fun j : Fin (N + 1) =>
                (if L.halfDiffNorm x y ≤ i.val ∧ L.halfSumNorm x y ≤ j.val ∧
                    (i.val - L.halfDiffNorm x y) + (j.val - L.halfSumNorm x y) ≤ k then
                  (binomNat k (i.val - L.halfDiffNorm x y) : Rat) *
                  (binomNat (k - (i.val - L.halfDiffNorm x y)) (j.val - L.halfSumNorm x y) : Rat) *
                  (-1 : Rat) ^ ((i.val - L.halfDiffNorm x y) + (j.val - L.halfSumNorm x y))
                else 0) * X ^ i.val * Y ^ j.val)) := by
          intro x hx y hy
          let a := L.halfDiffNorm x y; let b := L.halfSumNorm x y
          have hab : a + b = L.normNat bf.2 := (L.halfDiff_add_halfSum hx hy).1
          have hbin : (1 - X - Y) ^ k =
              sumFinRat (fun s : Fin (k + 1) =>
                (binomNat k s.val : Rat) * (-1 : Rat) ^ s.val * X ^ s.val *
                sumFinRat (fun t : Fin (k - s.val + 1) =>
                  (binomNat (k - s.val) t.val : Rat) * (-1 : Rat) ^ t.val * Y ^ t.val)) := by
            have heq : 1 - X - Y = (1 - Y) - X := by grind
            rw [heq, rat_pow_sub_binomial (1 - Y) X k]
            apply sumFinRat_bij (fun i => ⟨k - i.val, by omega⟩) (fun s => ⟨k - s.val, by omega⟩)
              (fun i => Fin.ext (by simp; omega)) (fun s => Fin.ext (by simp; omega))
            intro i
            have hsub : k - (k - i.val) = i.val := by omega
            have hbin_sym : binomNat k (k - i.val) = binomNat k i.val := binomNat_sym (by omega)
            rw [rat_pow_sub_binomial 1 Y i.val]
            have hbij2 : sumFinRat (fun u : Fin (i.val + 1) =>
                (binomNat i.val u.val : Rat) * (-1 : Rat) ^ (i.val - u.val) * Y ^ (i.val - u.val) * (1 : Rat) ^ u.val) =
                sumFinRat (fun t : Fin (i.val + 1) =>
                  (binomNat i.val t.val : Rat) * (-1 : Rat) ^ t.val * Y ^ t.val) := by
              apply sumFinRat_bij (fun u => ⟨i.val - u.val, by omega⟩) (fun t => ⟨i.val - t.val, by omega⟩)
                (fun u => Fin.ext (by simp; omega)) (fun t => Fin.ext (by simp; omega))
              intro u
              have hbin_sym2 : binomNat i.val (i.val - u.val) = binomNat i.val u.val := binomNat_sym (by omega)
              have h1p : ∀ m : Nat, (1 : Rat) ^ m = 1 := fun m => by
                induction m with | zero => rfl | succ m ihm => rw [Rat.pow_succ, ihm]; grind
              rw [h1p]; simp only [← hbin_sym2]; grind
            rw [hbij2]; dsimp only; rw [hbin_sym, hsub]
          rw [hbin, ← sumFinRat_mul_right, ← sumFinRat_mul_right]
          have hsh : ∀ (M : Nat) (base : Nat) (hMb : base + M ≤ N) (g : Nat → Rat),
              sumFinRat (fun s : Fin (M + 1) => g (base + s.val)) =
              sumFinRat (fun i : Fin (N + 1) => if base ≤ i.val ∧ i.val - base ≤ M then g i.val else 0) :=
            fun M base hMb g => sumFinRat_shift (M := M) (base := base) (N := N) hMb g
          have hrew_s : sumFinRat (fun s : Fin (k + 1) =>
              (binomNat k s.val : Rat) * (-1 : Rat) ^ s.val * X ^ s.val *
              sumFinRat (fun t : Fin (k - s.val + 1) =>
                (binomNat (k - s.val) t.val : Rat) * (-1 : Rat) ^ t.val * Y ^ t.val) * X ^ a * Y ^ b) =
              sumFinRat (fun s : Fin (k + 1) =>
                sumFinRat (fun j : Fin (N + 1) =>
                  if b ≤ j.val ∧ j.val - b ≤ k - s.val then
                    (binomNat k s.val : Rat) * (binomNat (k - s.val) (j.val - b) : Rat) *
                    (-1 : Rat) ^ (s.val + (j.val - b)) * X ^ (a + s.val) * Y ^ j.val
                  else 0)) := by
            apply sumFinRat_congr; intro s
            rw [← hsh (k - s.val) b (by omega) (fun j =>
              (binomNat k s.val : Rat) * (binomNat (k - s.val) (j - b) : Rat) *
              (-1 : Rat) ^ (s.val + (j - b)) * X ^ (a + s.val) * Y ^ j)]
            have hpull2 : (binomNat k s.val : Rat) * (-1 : Rat) ^ s.val * X ^ s.val *
                sumFinRat (fun t : Fin (k - s.val + 1) =>
                  (binomNat (k - s.val) t.val : Rat) * (-1 : Rat) ^ t.val * Y ^ t.val) * X ^ a * Y ^ b =
                ((binomNat k s.val : Rat) * (-1 : Rat) ^ s.val * X ^ s.val * X ^ a * Y ^ b) *
                sumFinRat (fun t : Fin (k - s.val + 1) =>
                  (binomNat (k - s.val) t.val : Rat) * (-1 : Rat) ^ t.val * Y ^ t.val) := by grind
            rw [hpull2, ← sumFinRat_mul_left]
            apply sumFinRat_congr; intro t
            have hsub : b + t.val - b = t.val := by omega
            rw [hsub, rat_pow_add_exp (-1), rat_pow_add_exp X, rat_pow_add_exp Y]; grind
          rw [hrew_s]
          have hrew_i := hsh k a (by omega) (fun i =>
            sumFinRat (fun j : Fin (N + 1) =>
              if b ≤ j.val ∧ j.val - b ≤ k - (i - a) then
                (binomNat k (i - a) : Rat) * (binomNat (k - (i - a)) (j.val - b) : Rat) *
                (-1 : Rat) ^ ((i - a) + (j.val - b)) * X ^ i * Y ^ j.val
              else 0))
          have heq_i : sumFinRat (fun s : Fin (k + 1) =>
              sumFinRat (fun j : Fin (N + 1) =>
                if b ≤ j.val ∧ j.val - b ≤ k - s.val then
                  (binomNat k s.val : Rat) * (binomNat (k - s.val) (j.val - b) : Rat) *
                  (-1 : Rat) ^ (s.val + (j.val - b)) * X ^ (a + s.val) * Y ^ j.val
                else 0)) =
              sumFinRat (fun i : Fin (N + 1) =>
                if a ≤ i.val ∧ i.val - a ≤ k then
                  sumFinRat (fun j : Fin (N + 1) =>
                    if b ≤ j.val ∧ j.val - b ≤ k - (i.val - a) then
                      (binomNat k (i.val - a) : Rat) * (binomNat (k - (i.val - a)) (j.val - b) : Rat) *
                      (-1 : Rat) ^ ((i.val - a) + (j.val - b)) * X ^ i.val * Y ^ j.val
                    else 0)
                else 0) := by
            rw [← hrew_i]; apply sumFinRat_congr; intro s
            have hsub : a + s.val - a = s.val := by omega
            simp only [hsub]
          rw [heq_i]
          apply sumFinRat_congr; intro i
          by_cases hi : a ≤ i.val ∧ i.val - a ≤ k
          · rw [if_pos hi]; apply sumFinRat_congr; intro j
            by_cases hj : b ≤ j.val ∧ j.val - b ≤ k - (i.val - a)
            · rw [if_pos hj, if_pos (by omega)]
            · rw [if_neg hj, if_neg (by omega)]; grind
          · rw [if_neg hi]; symm; apply sumFinRat_zero; intro j
            rw [if_neg (by omega)]; grind
        rw [sumListRat_map_congr _ (fun x hx => sumListRat_map_congr _ (fun y hy => hxy x hx y hy))]
        unfold sumFinRat
        rw [sumListRat_map_congr _ (fun x _ => sumListRat_map_swap _ _ _)]
        rw [sumListRat_map_swap, ← sumListRat_map_mul_left]
        apply sumListRat_map_congr; intro i _
        rw [sumListRat_map_congr _ (fun x _ => sumListRat_map_swap _ _ _)]
        rw [sumListRat_map_swap, ← sumListRat_map_mul_left]
        apply sumListRat_map_congr; intro j _
        rw [Rat.mul_assoc, Rat.mul_assoc]; congr 1
        rw [← Rat.mul_assoc, ← sumListRat_map_mul_right, ← sumListRat_map_mul_right]
        apply sumListRat_map_congr; intro x _
        rw [← sumListRat_map_mul_right, ← sumListRat_map_mul_right]
      · simp only [hlr, ite_false]
        symm; apply sumFinRat_zero; intro i; apply sumFinRat_zero; intro j; grind
    rw [sumListRat_map_congr _ hterm]
    unfold sumFinRat
    rw [sumListRat_map_swap]
    apply sumListRat_map_congr; intro i _
    rw [sumListRat_map_swap]
    apply sumListRat_map_congr; intro j _
    rw [← sumListRat_map_mul_right, ← sumListRat_map_mul_right]
  -- Evaluate `Q_eval 1 X (1 - X)`: it equals `∑_{bf, u(bf.1) = r, σ(bf.1) = h} γ_{bf.1} * H_{bf.2}(X, 1 - X)`.
  -- First show `Q_eval 1 X (1 - X)` is a nonzero polynomial of degree `≥ 2 * u(e)`.
  let Q_diag : RatPoly := polyTrunc (N + 1) fun k =>
    sumListRat (classPairs.map fun bf =>
      if L.loss bf.1 = r ∧ L.sigma bf.1 = h then L.H_lead bf.1 * (L.H_poly bf.2 1).coeff k else 0)
  have hQ_diag_eval : ∀ X : Rat, Q_diag.eval X = Q_eval 1 X (1 - X) := by
    intro X
    unfold RatPoly.eval
    rw [← sumFinRat_truncate (polyTrunc_len_le _ _) (fun k : Fin (N + 1) => Q_diag.coeff k.val * X ^ k.val)
      (fun k hk => by rw [Q_diag.zero_above k.val hk]; simp)]
    unfold sumFinRat
    rw [sumListRat_map_congr _ (g := fun k : Fin (N + 1) =>
        sumListRat (classPairs.map fun bf =>
          (if L.loss bf.1 = r ∧ L.sigma bf.1 = h then L.H_lead bf.1 * (L.H_poly bf.2 1).coeff k.val else 0) * X ^ k.val))
      (fun k _ => by
        have hk : Q_diag.coeff k.val = sumListRat (classPairs.map fun bf =>
            if L.loss bf.1 = r ∧ L.sigma bf.1 = h then L.H_lead bf.1 * (L.H_poly bf.2 1).coeff k.val else 0) := by
          simp only [Q_diag, polyTrunc_coeff, k.isLt, ite_true]
        rw [hk, ← sumListRat_map_mul_right])]
    rw [sumListRat_map_swap]
    unfold Q_eval
    apply sumListRat_map_congr; intro bf hbf
    by_cases hlr : L.loss bf.1 = r
    · rw [if_pos hlr]
      have h0 : (1 - X - (1 - X) : Rat) = 0 := by grind
      rw [h0]
      by_cases hsh : L.sigma bf.1 = h
      · rw [show L.sigma bf.1 - h = 0 by omega]
        have h00 : (0 : Rat) ^ 0 = 1 := rfl
        rw [h00, Rat.mul_one]
        have hlen2 : (L.H_poly bf.2 1).len ≤ N + 1 := by
          have h1 := polyTrunc_len_le (2 * L.loss bf.2 + 1) (fun k =>
            if k ≤ 2 * L.loss bf.2 then L.H_coeff bf.2 (L.normNat bf.2 - k) * (1 : Rat) ^ (L.normNat bf.2 - k) else 0)
          have h2 := (hcp_loss bf hbf).2.2.2
          have h3 := (L.sigma_parity hw).2
          exact Nat.le_trans h1 (by omega)
        have hcongr : sumListRat ((List.finRange (N + 1)).map fun k =>
            (if L.loss bf.1 = r ∧ L.sigma bf.1 = h then L.H_lead bf.1 * (L.H_poly bf.2 1).coeff k.val else 0) * X ^ k.val) =
            L.H_lead bf.1 * sumFinRat (fun k : Fin (N + 1) => (L.H_poly bf.2 1).coeff k.val * X ^ k.val) := by
          rw [← sumFinRat_mul_left]; unfold sumFinRat
          apply sumListRat_map_congr; intro k _; rw [if_pos ⟨hlr, hsh⟩]; grind
        rw [hcongr]; congr 1
        rw [← L.H_poly_eval (hcp_loss bf hbf).2.1 1 X]
        unfold RatPoly.eval
        rw [sumFinRat_truncate hlen2 (fun k : Fin (N + 1) => (L.H_poly bf.2 1).coeff k.val * X ^ k.val)
          (fun k hk => by rw [(L.H_poly bf.2 1).zero_above k.val hk]; simp)]
      · have hpos : 0 < L.sigma bf.1 - h := by have := hh_min bf hbf hlr; omega
        have h0p : (0 : Rat) ^ (L.sigma bf.1 - h) = 0 := by
          cases hd : L.sigma bf.1 - h with
          | zero => omega
          | succ k => rw [Rat.pow_succ]; grind
        rw [h0p]
        have hfl : ¬(L.loss bf.1 = r ∧ L.sigma bf.1 = h) := fun h' => hsh h'.2
        have hz : sumListRat ((List.finRange (N + 1)).map fun k =>
            (if L.loss bf.1 = r ∧ L.sigma bf.1 = h then L.H_lead bf.1 * (L.H_poly bf.2 1).coeff k.val else 0) * X ^ k.val) = 0 :=
          sumListRat_map_zero _ _ (fun _ _ => by rw [if_neg hfl, Rat.zero_mul])
        rw [hz]; grind
    · have hfl : ¬(L.loss bf.1 = r ∧ L.sigma bf.1 = h) := fun h' => hlr h'.1
      rw [if_neg hlr]
      exact sumListRat_map_zero _ _ (fun _ _ => by rw [if_neg hfl, Rat.zero_mul])
  -- Show there exists a pair `bf_c ∈ classPairs` corresponding to `(c, e)` with `loss bf_c.1 = r`, `sigma bf_c.1 = h`, `loss bf_c.2 = loss e`.
  obtain ⟨bf_c, hbf_c_mem, hsm_c, hsm_e⟩ := hcp_cov w c (L.self_mem_shortestLifts w) hc_part
  have hbfc_prop : L.loss bf_c.1 = r ∧ L.sigma bf_c.1 = h ∧ L.loss bf_c.2 = L.loss e := by
    -- Helper: two shortest lifts in the same mod-2 class have the same norm, sigma, and loss.
    have hsame_inv : ∀ {u v : IntVec n}, L.IsShortest u → L.IsShortest v → SameMod2 u v →
        L.normNat u = L.normNat v ∧ L.sigma u = L.sigma v ∧ L.loss u = L.loss v := by
      intro u v hu hv hsm
      have hnm : L.normI u = L.normI v := by
        have h1 := hu v hsm; have h2 := hv u (SameMod2.symm hsm); omega
      have hv_mem : v ∈ L.shortestLifts u := L.mem_shortestLifts.mpr ⟨hsm, hnm.symm⟩
      have hsig := L.sigma_eq_of_mem_shortestLifts hu hv_mem
      have hnn : L.normNat u = L.normNat v := by unfold normNat; rw [hnm]
      exact ⟨hnn, hsig.symm, by unfold loss; rw [hnn, hsig]⟩
    have h1 := hsame_inv (hcp_loss bf_c hbf_c_mem).1 hc_sh hsm_c
    have h2 := hsame_inv (hcp_loss bf_c hbf_c_mem).2.1 he_sh hsm_e
    exact ⟨h1.2.2.trans hc_loss, h1.2.1, h2.2.2⟩
  -- Let `M` be the maximum of `2 * L.loss bf.2` over all `bf ∈ classPairs` with `loss bf.1 = r ∧ sigma bf.1 = h`.
  let active := classPairs.filter fun bf => decide (L.loss bf.1 = r ∧ L.sigma bf.1 = h)
  have hbfc_act : bf_c ∈ active := by
    simp only [active, List.mem_filter, decide_eq_true_eq]
    exact ⟨hbf_c_mem, hbfc_prop.1, hbfc_prop.2.1⟩
  let M : Nat := active.foldr (fun bf acc => max (2 * L.loss bf.2) acc) 0
  have hM_ge : ∀ bf ∈ active, 2 * L.loss bf.2 ≤ M := by
    have go : ∀ l : List (IntVec n × IntVec n), ∀ bf ∈ l,
        2 * L.loss bf.2 ≤ l.foldr (fun bf acc => max (2 * L.loss bf.2) acc) 0 := by
      intro l bf hbf; induction l with
      | nil => cases hbf
      | cons a l ih =>
        rcases List.mem_cons.mp hbf with rfl | hbf'
        · simp [Nat.le_max_left]
        · exact Nat.le_trans (ih hbf') (Nat.le_max_right _ _)
    exact go active
  have hM_ex : ∃ bf ∈ active, 2 * L.loss bf.2 = M := by
    have go : ∀ l : List (IntVec n × IntVec n), l ≠ [] →
        ∃ bf ∈ l, 2 * L.loss bf.2 = l.foldr (fun bf acc => max (2 * L.loss bf.2) acc) 0 := by
      intro l; induction l with
      | nil => intro h; exact (h rfl).elim
      | cons a l ih =>
        intro _
        cases l with
        | nil => refine ⟨a, by simp, ?_⟩; simp
        | cons b l' =>
          obtain ⟨m, hm, hmeq⟩ := ih (by simp)
          by_cases hle : 2 * L.loss a.2 ≤ (b :: l').foldr (fun bf acc => max (2 * L.loss bf.2) acc) 0
          · exact ⟨m, List.mem_cons_of_mem a hm, hmeq.trans (Nat.max_eq_right hle).symm⟩
          · exact ⟨a, List.mem_cons_self, (Nat.max_eq_left (Nat.le_of_not_ge hle)).symm⟩
    exact go active (fun hnil => by rw [hnil] at hbfc_act; cases hbfc_act)
  have h2ue_le_M : 2 * L.loss e ≤ M := by
    rw [← hbfc_prop.2.2]; exact hM_ge bf_c hbfc_act
  -- Show `Q_diag.coeff M > 0`.
  have hM_le_N : M ≤ N := by
    obtain ⟨bf, hbf, hmeq⟩ := hM_ex
    simp only [active, List.mem_filter, decide_eq_true_eq] at hbf
    have h2 := (hcp_loss bf hbf.1).2.2.2
    have h3 := (L.sigma_parity hw).2
    dsimp only [r, N] at *; omega
  have hQ_diag_M_pos : 0 < Q_diag.coeff M := by
    simp only [Q_diag, polyTrunc_coeff, show M < N + 1 by omega, ite_true]
    obtain ⟨bf₀, hbf₀_act, hbf₀_M⟩ := hM_ex
    have hbf₀_mem : bf₀ ∈ classPairs := (List.mem_filter.mp hbf₀_act).1
    have hterm_nn : ∀ bf ∈ classPairs,
        0 ≤ if L.loss bf.1 = r ∧ L.sigma bf.1 = h then L.H_lead bf.1 * (L.H_poly bf.2 1).coeff M else 0 := by
      intro bf hbf
      by_cases ha : L.loss bf.1 = r ∧ L.sigma bf.1 = h
      · rw [if_pos ha]
        have hbf_act : bf ∈ active := List.mem_filter.mpr ⟨hbf, decide_eq_true ha⟩
        have hle := hM_ge bf hbf_act
        by_cases heq : 2 * L.loss bf.2 = M
        · rw [← heq, L.H_poly_coeff_top (hcp_loss bf hbf).2.1]
          have h1p : ∀ t : Nat, (1 : Rat) ^ t = 1 := fun t => by
            induction t with | zero => rfl | succ t iht => rw [Rat.pow_succ, iht]; grind
          rw [h1p, Rat.mul_one]
          exact Rat.le_of_lt (Rat.mul_pos (L.H_lead_pos (hcp_loss bf hbf).1) (L.H_lead_pos (hcp_loss bf hbf).2.1))
        · rw [L.H_poly_coeff_gt 1 (by omega)]; grind
      · rw [if_neg ha]; decide
    have hterm_pos : 0 < (if L.loss bf₀.1 = r ∧ L.sigma bf₀.1 = h then L.H_lead bf₀.1 * (L.H_poly bf₀.2 1).coeff M else 0) := by
      have ha : L.loss bf₀.1 = r ∧ L.sigma bf₀.1 = h := of_decide_eq_true (List.mem_filter.mp hbf₀_act).2
      rw [if_pos ha, ← hbf₀_M, L.H_poly_coeff_top (hcp_loss bf₀ hbf₀_mem).2.1]
      have h1p : ∀ t : Nat, (1 : Rat) ^ t = 1 := fun t => by
        induction t with | zero => rfl | succ t iht => rw [Rat.pow_succ, iht]; grind
      rw [h1p, Rat.mul_one]
      exact Rat.mul_pos (L.H_lead_pos (hcp_loss bf₀ hbf₀_mem).1) (L.H_lead_pos (hcp_loss bf₀ hbf₀_mem).2.1)
    have go : ∀ l : List (IntVec n × IntVec n), bf₀ ∈ l →
        (∀ bf ∈ l, 0 ≤ if L.loss bf.1 = r ∧ L.sigma bf.1 = h then L.H_lead bf.1 * (L.H_poly bf.2 1).coeff M else 0) →
        0 < sumListRat (l.map fun bf =>
          if L.loss bf.1 = r ∧ L.sigma bf.1 = h then L.H_lead bf.1 * (L.H_poly bf.2 1).coeff M else 0) := by
      intro l hl hnn; induction l with
      | nil => cases hl
      | cons a l ih =>
        simp only [List.map_cons, sumListRat_cons]
        rcases List.mem_cons.mp hl with rfl | hl'
        · have hrest : 0 ≤ sumListRat (l.map fun bf =>
              if L.loss bf.1 = r ∧ L.sigma bf.1 = h then L.H_lead bf.1 * (L.H_poly bf.2 1).coeff M else 0) := by
            have go2 : ∀ l' : List (IntVec n × IntVec n),
                (∀ bf ∈ l', 0 ≤ if L.loss bf.1 = r ∧ L.sigma bf.1 = h then L.H_lead bf.1 * (L.H_poly bf.2 1).coeff M else 0) →
                0 ≤ sumListRat (l'.map fun bf =>
                  if L.loss bf.1 = r ∧ L.sigma bf.1 = h then L.H_lead bf.1 * (L.H_poly bf.2 1).coeff M else 0) := by
              intro l' hl'; induction l' with
              | nil => simp
              | cons b l' ihl' =>
                simp only [List.map_cons, sumListRat_cons]
                have := hl' b (by simp); have := ihl' (fun z hz => hl' z (by simp [hz])); grind
            exact go2 l (fun z hz => hnn z (by simp [hz]))
          grind
        · have := hnn a (by simp); have := ih hl' (fun z hz => hnn z (by simp [hz])); grind
    exact go classPairs hbf₀_mem hterm_nn
  -- Now prove: (1) `h ≤ r`, and (2) `qCoeff i j = 0` whenever `i > r - h` OR `j > r - h`.
  have hQ_X_deg : ∀ Y : Rat,
      let QY : RatPoly := polyTrunc (N + 1) fun i => sumFinRat (fun j : Fin (N + 1) => qCoeff i j.val * Y ^ j.val)
      QY ≠ 0 → h + QY.deg ≤ r := by
    intro Y QY hne
    obtain ⟨PG, hPG_len, hPG_eval⟩ := hG_degX 1 Y
    -- Show `PG = (C (1 - Y) - X)^h * QY`.
    have hfac : PG = (RatPoly.C (1 - Y) - RatPoly.X) ^ h * QY := by
      have hdiff : PG - (RatPoly.C (1 - Y) - RatPoly.X) ^ h * QY = 0 := by
        apply RatPoly.eq_zero_of_eval_all; intro X
        rw [RatPoly.eval_sub, RatPoly.eval_mul, RatPoly.eval_pow, RatPoly.eval_sub,
          RatPoly.eval_C, RatPoly.eval_X, hPG_eval X, hGQ 1 X Y]
        have heQ : QY.eval X = Q_eval 1 X Y := by
          rw [hQ1_expand X Y]; unfold RatPoly.eval
          rw [← sumFinRat_truncate (polyTrunc_len_le _ _) (fun i : Fin (N + 1) => QY.coeff i.val * X ^ i.val)
            (fun i hi => by rw [QY.zero_above i.val hi]; simp)]
          apply sumFinRat_congr; intro i
          simp only [QY, polyTrunc_coeff, i.isLt, ite_true, ← sumFinRat_mul_right]
          apply sumFinRat_congr; intro j; grind
        rw [heQ]
        have hs : 1 - Y - X = 1 - X - Y := by grind
        rw [hs]; grind
      have := congrArg (· + (RatPoly.C (1 - Y) - RatPoly.X) ^ h * QY) hdiff
      rw [poly_sub_add_cancel, RatPoly.zero_add] at this; exact this
    -- `(C (1 - Y) - X)^h` is nonzero of degree `h`.
    have hlin_ne : RatPoly.C (1 - Y) - RatPoly.X ≠ 0 := by
      intro h0
      have h1 := congrArg (fun p => p.coeff 1) h0
      simp [RatPoly.sub_coeff, RatPoly.C_coeff, RatPoly.X_coeff, RatPoly.zero_coeff] at h1; grind
    have hlin_deg : (RatPoly.C (1 - Y) - RatPoly.X).deg = 1 := by
      have hlen : (RatPoly.C (1 - Y) - RatPoly.X).len ≤ 2 := by
        have h1 : (RatPoly.C (1 - Y)).len ≤ 2 := Nat.le_trans (RatPoly.C_len_le _) (by omega)
        have h2 : RatPoly.X.len ≤ 2 := RatPoly.X_len_le
        have h3 := RatPoly.sub_len_le (RatPoly.C (1 - Y)) RatPoly.X
        omega
      have hc1 : (RatPoly.C (1 - Y) - RatPoly.X).coeff 1 ≠ 0 := by
        simp [RatPoly.sub_coeff, RatPoly.C_coeff, RatPoly.X_coeff]; grind
      have hge : 2 ≤ (RatPoly.C (1 - Y) - RatPoly.X).len := by
        apply Classical.byContradiction; intro hlt
        exact hc1 ((RatPoly.C (1 - Y) - RatPoly.X).zero_above 1 (by omega))
      unfold RatPoly.deg; omega
    have hpow_spec : ∀ k : Nat, (RatPoly.C (1 - Y) - RatPoly.X) ^ k ≠ 0 ∧ ((RatPoly.C (1 - Y) - RatPoly.X) ^ k).deg = k := by
      intro k; induction k with
      | zero => exact ⟨RatPoly.one_ne_zero, RatPoly.one_deg⟩
      | succ k ih =>
        rw [RatPoly.pow_succ]
        have ⟨hne', hdeg'⟩ := RatPoly.mul_ne_zero_and_deg ih.1 hlin_ne
        exact ⟨hne', by omega⟩
    have ⟨hPG_ne, hPG_deg⟩ := RatPoly.mul_ne_zero_and_deg (hpow_spec h).1 hne
    rw [← hfac, (hpow_spec h).2] at hPG_deg
    have hPG_deg_le : PG.deg ≤ r := by unfold RatPoly.deg; omega
    omega
  -- First prove `h ≤ r` by finding `X₀, Y₀ = 1 - X₀` where `Q_eval 1 X₀ Y₀ ≠ 0`.
  have hh_le_r : h ≤ r := by
    have hQd_ne : Q_diag ≠ 0 := by
      intro h0; rw [h0, RatPoly.zero_coeff] at hQ_diag_M_pos; grind
    have hexX : ∃ X₀ : Rat, Q_diag.eval X₀ ≠ 0 :=
      Classical.byContradiction fun hall => hQd_ne (RatPoly.eq_zero_of_eval_all Q_diag fun X =>
        Classical.byContradiction fun hne => hall ⟨X, hne⟩)
    obtain ⟨X₀, hX₀⟩ := hexX
    let QY₀ : RatPoly := polyTrunc (N + 1) fun i => sumFinRat (fun j : Fin (N + 1) => qCoeff i j.val * (1 - X₀) ^ j.val)
    have hQY₀_ne : QY₀ ≠ 0 := by
      intro h0
      have hev : QY₀.eval X₀ = Q_eval 1 X₀ (1 - X₀) := by
        rw [hQ1_expand X₀ (1 - X₀)]; unfold RatPoly.eval
        rw [← sumFinRat_truncate (polyTrunc_len_le _ _) (fun i : Fin (N + 1) => QY₀.coeff i.val * X₀ ^ i.val)
          (fun i hi => by rw [QY₀.zero_above i.val hi]; simp)]
        apply sumFinRat_congr; intro i
        simp only [QY₀, polyTrunc_coeff, i.isLt, ite_true, ← sumFinRat_mul_right]
        apply sumFinRat_congr; intro j; grind
      rw [h0, RatPoly.eval_zero, ← hQ_diag_eval X₀] at hev
      exact hX₀ hev.symm
    have := hQ_X_deg (1 - X₀) hQY₀_ne
    omega
  -- Second prove `qCoeff i j = 0` whenever `i > r - h` OR `j > r - h`.
  have hqCoeff_i_gt : ∀ i j : Nat, r - h < i → i ≤ N → j ≤ N → qCoeff i j = 0 := by
    intro i j hi hiN hjN
    let Pj : RatPoly := polyTrunc (N + 1) fun k => qCoeff i k
    have hPj0 : Pj = 0 := by
      apply RatPoly.eq_zero_of_eval_all; intro Y
      unfold RatPoly.eval
      rw [← sumFinRat_truncate (polyTrunc_len_le _ _) (fun k : Fin (N + 1) => Pj.coeff k.val * Y ^ k.val)
        (fun k hk => by rw [Pj.zero_above k.val hk]; simp)]
      rw [sumFinRat_congr (g := fun k : Fin (N + 1) => qCoeff i k.val * Y ^ k.val)
        (fun k => by simp only [Pj, polyTrunc_coeff, k.isLt, ite_true])]
      let QY : RatPoly := polyTrunc (N + 1) fun t => sumFinRat (fun k : Fin (N + 1) => qCoeff t k.val * Y ^ k.val)
      by_cases hQY0 : QY = 0
      · have := congrArg (fun p => p.coeff i) hQY0
        simp only [QY, polyTrunc_coeff, show i < N + 1 by omega, ite_true, RatPoly.zero_coeff] at this
        exact this
      · have hdeg := hQ_X_deg Y hQY0
        have hlen : QY.len ≤ r - h + 1 := by
          have hpos : 0 < QY.len := by
            apply Classical.byContradiction; intro h0
            have h0' : QY.len = 0 := by omega
            exact hQY0 (RatPoly.ext fun k => by rw [QY.zero_above k (by omega), RatPoly.zero_coeff])
          change h + (QY.len - 1) ≤ r at hdeg
          omega
        have h0 := QY.zero_above i (by omega)
        simp only [QY, polyTrunc_coeff, show i < N + 1 by omega, ite_true] at h0
        exact h0
    have := congrArg (fun p => p.coeff j) hPj0
    simp only [Pj, polyTrunc_coeff, show j < N + 1 by omega, ite_true, RatPoly.zero_coeff] at this
    exact this
  -- Symmetry `qCoeff i j = qCoeff j i` from `Q_eval 1 X Y = Q_eval 1 Y X`.
  have hqCoeff_symm : ∀ i j : Nat, i ≤ N → j ≤ N → qCoeff i j = qCoeff j i := by
    intro i j hiN hjN
    have hQ1_symm : ∀ X Y : Rat, Q_eval 1 X Y = Q_eval 1 Y X := by
      intro X Y; unfold Q_eval
      apply sumListRat_map_congr; intro bf _
      by_cases hlr : L.loss bf.1 = r
      · rw [if_pos hlr, if_pos hlr, L.H_eval_symm bf.2 X Y]
        have hs : 1 - X - Y = 1 - Y - X := by grind
        rw [hs]
      · rw [if_neg hlr, if_neg hlr]
    have hY : ∀ Y : Rat,
        sumFinRat (fun k : Fin (N + 1) => qCoeff i k.val * Y ^ k.val) =
        sumFinRat (fun k : Fin (N + 1) => qCoeff k.val i * Y ^ k.val) := by
      intro Y
      let P1 := polyTrunc (N + 1) fun t => sumFinRat (fun k : Fin (N + 1) => qCoeff t k.val * Y ^ k.val)
      let P2 := polyTrunc (N + 1) fun t => sumFinRat (fun k : Fin (N + 1) => qCoeff k.val t * Y ^ k.val)
      have hP : P1 - P2 = 0 := by
        apply RatPoly.eq_zero_of_eval_all; intro X
        rw [RatPoly.eval_sub]
        have he1 : P1.eval X = Q_eval 1 X Y := by
          rw [hQ1_expand X Y]; unfold RatPoly.eval
          rw [← sumFinRat_truncate (polyTrunc_len_le _ _) (fun t : Fin (N + 1) => P1.coeff t.val * X ^ t.val)
            (fun t ht => by rw [P1.zero_above t.val ht]; simp)]
          apply sumFinRat_congr; intro t
          have ht : P1.coeff t.val = sumFinRat (fun k : Fin (N + 1) => qCoeff t.val k.val * Y ^ k.val) := by
            simp only [P1, polyTrunc_coeff, t.isLt, ite_true]
          rw [ht, ← sumFinRat_mul_right]
          apply sumFinRat_congr; intro k; grind
        have he2 : P2.eval X = Q_eval 1 Y X := by
          rw [hQ1_expand Y X, sumFinRat_swap]; unfold RatPoly.eval
          rw [← sumFinRat_truncate (polyTrunc_len_le _ _) (fun t : Fin (N + 1) => P2.coeff t.val * X ^ t.val)
            (fun t ht => by rw [P2.zero_above t.val ht]; simp)]
          apply sumFinRat_congr; intro t
          have ht : P2.coeff t.val = sumFinRat (fun k : Fin (N + 1) => qCoeff k.val t.val * Y ^ k.val) := by
            simp only [P2, polyTrunc_coeff, t.isLt, ite_true]
          rw [ht, ← sumFinRat_mul_right]
        rw [he1, he2, hQ1_symm X Y]; grind
      have hPeq : P1 = P2 := by
        have := congrArg (· + P2) hP; rw [poly_sub_add_cancel, RatPoly.zero_add] at this; exact this
      have := congrArg (fun p => p.coeff i) hPeq
      simp only [P1, P2, polyTrunc_coeff, show i < N + 1 by omega, ite_true] at this
      exact this
    let R1 := polyTrunc (N + 1) fun k => qCoeff i k
    let R2 := polyTrunc (N + 1) fun k => qCoeff k i
    have hR : R1 - R2 = 0 := by
      apply RatPoly.eq_zero_of_eval_all; intro Y
      rw [RatPoly.eval_sub]
      have he1 : R1.eval Y = sumFinRat (fun k : Fin (N + 1) => qCoeff i k.val * Y ^ k.val) := by
        unfold RatPoly.eval
        rw [← sumFinRat_truncate (polyTrunc_len_le _ _) (fun k : Fin (N + 1) => R1.coeff k.val * Y ^ k.val)
          (fun k hk => by rw [R1.zero_above k.val hk]; simp)]
        apply sumFinRat_congr; intro k; simp [R1, polyTrunc_coeff, k.isLt]
      have he2 : R2.eval Y = sumFinRat (fun k : Fin (N + 1) => qCoeff k.val i * Y ^ k.val) := by
        unfold RatPoly.eval
        rw [← sumFinRat_truncate (polyTrunc_len_le _ _) (fun k : Fin (N + 1) => R2.coeff k.val * Y ^ k.val)
          (fun k hk => by rw [R2.zero_above k.val hk]; simp)]
        apply sumFinRat_congr; intro k; simp [R2, polyTrunc_coeff, k.isLt]
      rw [he1, he2, hY Y]; grind
    have hReq : R1 = R2 := by
      have := congrArg (· + R2) hR; rw [poly_sub_add_cancel, RatPoly.zero_add] at this; exact this
    have := congrArg (fun p => p.coeff j) hReq
    simp only [R1, R2, polyTrunc_coeff, show j < N + 1 by omega, ite_true] at this
    exact this
  -- Therefore `Q_diag` has degree `≤ 2 * (r - h)`.
  let Q_diag_bound : RatPoly :=
    (List.finRange (r - h + 1)).foldr (fun i acc =>
      (List.finRange (r - h + 1)).foldr (fun j acc2 =>
        RatPoly.C (qCoeff i.val j.val) * RatPoly.X ^ i.val * (1 - RatPoly.X) ^ j.val + acc2) acc) 0
  have hQ_diag_eq : Q_diag = Q_diag_bound := by
    have hdiff : Q_diag - Q_diag_bound = 0 := by
      apply RatPoly.eq_zero_of_eval_all; intro X
      rw [RatPoly.eval_sub, hQ_diag_eval X, hQ1_expand X (1 - X)]
      have hrhN : r - h ≤ N := by have := (L.sigma_parity hw).2; omega
      have htr : sumFinRat (fun i : Fin (N + 1) =>
          sumFinRat (fun j : Fin (N + 1) => qCoeff i.val j.val * X ^ i.val * (1 - X) ^ j.val)) =
          sumFinRat (fun i : Fin (r - h + 1) =>
            sumFinRat (fun j : Fin (r - h + 1) => qCoeff i.val j.val * X ^ i.val * (1 - X) ^ j.val)) := by
        rw [sumFinRat_truncate (A := r - h + 1) (B := N + 1) (by omega) _
          (fun i hi => sumFinRat_zero _ (fun j => by rw [hqCoeff_i_gt i.val j.val (by omega) (by omega) (by omega)]; grind))]
        apply sumFinRat_congr; intro i
        rw [sumFinRat_truncate (A := r - h + 1) (B := N + 1) (by omega) _
          (fun j hj => by
            rw [hqCoeff_symm i.val j.val (by omega) (by omega),
              hqCoeff_i_gt j.val i.val (by omega) (by omega) (by omega)]; grind)]
      rw [htr]
      have hfold_eval : ∀ (l1 l2 : List (Fin (r - h + 1))) (init : RatPoly),
          (l1.foldr (fun i acc =>
            l2.foldr (fun j acc2 =>
              RatPoly.C (qCoeff i.val j.val) * RatPoly.X ^ i.val * (1 - RatPoly.X) ^ j.val + acc2) acc) init).eval X =
          sumListRat (l1.map fun i => sumListRat (l2.map fun j => qCoeff i.val j.val * X ^ i.val * (1 - X) ^ j.val)) + init.eval X := by
        intro l1 l2; induction l1 with
        | nil => intro init; simp; grind
        | cons i l1 ih1 =>
          intro init
          have go2 : ∀ (l : List (Fin (r - h + 1))) (acc : RatPoly),
              (l.foldr (fun j acc2 => RatPoly.C (qCoeff i.val j.val) * RatPoly.X ^ i.val * (1 - RatPoly.X) ^ j.val + acc2) acc).eval X =
              sumListRat (l.map fun j => qCoeff i.val j.val * X ^ i.val * (1 - X) ^ j.val) + acc.eval X := by
            intro l; induction l with
            | nil => intro acc; simp; grind
            | cons j l ih2 =>
              intro acc
              simp only [List.foldr_cons, List.map_cons, sumListRat_cons, RatPoly.eval_add,
                RatPoly.eval_mul, RatPoly.eval_C, RatPoly.eval_pow, RatPoly.eval_X, RatPoly.eval_sub,
                RatPoly.eval_one, ih2]
              grind
          simp only [List.foldr_cons, List.map_cons, sumListRat_cons, go2, ih1]; grind
      have hev := hfold_eval (List.finRange (r - h + 1)) (List.finRange (r - h + 1)) 0
      rw [RatPoly.eval_zero, Rat.add_zero] at hev
      change _ - Q_diag_bound.eval X = 0
      rw [hev]; unfold sumFinRat; grind
    have := congrArg (· + Q_diag_bound) hdiff
    rw [poly_sub_add_cancel, RatPoly.zero_add] at this; exact this
  have hQ_diag_len : Q_diag_bound.len ≤ 2 * (r - h) + 1 := by
    have hmul_len : ∀ (p q : RatPoly) (a b : Nat), p.len ≤ a + 1 → q.len ≤ b + 1 → (p * q).len ≤ a + b + 1 := by
      intro p q a b hp hq
      by_cases hp0 : p = 0
      · rw [hp0, RatPoly.zero_mul, show (0 : RatPoly).len = 0 from RatPoly.zero_len]; omega
      by_cases hq0 : q = 0
      · rw [hq0, RatPoly.mul_zero, show (0 : RatPoly).len = 0 from RatPoly.zero_len]; omega
      have hdeg := (RatPoly.mul_ne_zero_and_deg hp0 hq0).2.1
      unfold RatPoly.deg at hdeg
      omega
    have hterm_len : ∀ (i j : Fin (r - h + 1)),
        (RatPoly.C (qCoeff i.val j.val) * RatPoly.X ^ i.val * (1 - RatPoly.X) ^ j.val).len ≤ 2 * (r - h) + 1 := by
      intro i j
      have h1 : (RatPoly.C (qCoeff i.val j.val) * RatPoly.X ^ i.val).len ≤ i.val + 1 := by
        have hC : (RatPoly.C (qCoeff i.val j.val)).len ≤ 0 + 1 := RatPoly.C_len_le _
        have := hmul_len _ _ 0 i.val hC (Nat.le_of_eq (RatPoly.X_pow_len i.val))
        omega
      have h2 : ((1 - RatPoly.X) ^ j.val).len ≤ j.val + 1 := by
        have h1X : (1 - RatPoly.X).len ≤ 1 + 1 := by
          have h1' : (1 : RatPoly).len = 1 := RatPoly.one_len
          have h2' := RatPoly.sub_len_le (1 : RatPoly) RatPoly.X
          have h3' := RatPoly.X_len_le
          omega
        induction j.val with
        | zero => change RatPoly.one.len ≤ 1; rw [RatPoly.one_len]; exact Nat.le_refl 1
        | succ k ihk =>
          rw [RatPoly.pow_succ]
          exact hmul_len _ _ k 1 ihk h1X
      have hmul := hmul_len _ _ i.val j.val h1 h2
      omega
    have hfold_len : ∀ (l1 l2 : List (Fin (r - h + 1))) (init : RatPoly),
        init.len ≤ 2 * (r - h) + 1 →
        (l1.foldr (fun i acc =>
          l2.foldr (fun j acc2 =>
            RatPoly.C (qCoeff i.val j.val) * RatPoly.X ^ i.val * (1 - RatPoly.X) ^ j.val + acc2) acc) init).len ≤ 2 * (r - h) + 1 := by
      intro l1 l2; induction l1 with
      | nil => intro init hinit; exact hinit
      | cons i l1 ih1 =>
        intro init hinit
        have go2 : ∀ (l : List (Fin (r - h + 1))) (acc : RatPoly),
            acc.len ≤ 2 * (r - h) + 1 →
            (l.foldr (fun j acc2 => RatPoly.C (qCoeff i.val j.val) * RatPoly.X ^ i.val * (1 - RatPoly.X) ^ j.val + acc2) acc).len ≤ 2 * (r - h) + 1 := by
          intro l; induction l with
          | nil => intro acc hacc; exact hacc
          | cons j l ih2 =>
            intro acc hacc
            exact Nat.le_trans (RatPoly.add_len_le _ _) (Nat.max_le.mpr ⟨hterm_len i j, ih2 acc hacc⟩)
        exact go2 l2 _ (ih1 init hinit)
    exact hfold_len _ _ 0 (by change RatPoly.zero.len ≤ _; rw [RatPoly.zero_len]; omega)
  -- Since `Q_diag.coeff M > 0`, we must have `M < Q_diag.len ≤ 2 * (r - h) + 1`, so `2 * u(e) ≤ M ≤ 2 * (r - h)`.
  have hM_lt : M < Q_diag.len := by
    apply Classical.byContradiction; intro hge
    have h0 := Q_diag.zero_above M (by omega)
    rw [h0] at hQ_diag_M_pos; grind
  rw [hQ_diag_eq] at hM_lt
  have hc_par := (L.sigma_parity hc_sh).2
  dsimp only [h, e, r] at *; omega

/-- Existence of a minimum-norm part retaining `u(w)` across all shortest lifts of `w`. -/
theorem exists_min_loss_part {w : IntVec n} (hw : L.IsShortest w) :
    ∃ x ∈ L.shortestLifts w, ∃ c : IntVec n,
      L.IsPart x c ∧ L.loss c = L.loss w ∧
      (∀ y ∈ L.shortestLifts w, ∀ b : IntVec n, L.IsPart y b → L.loss b = L.loss w →
        L.normNat c ≤ L.normNat b) ∧
      L.normNat c + L.loss (subInt x c) ≤ 3 * L.loss w := by
  have hex : ∃ m : Nat, ∃ x ∈ L.shortestLifts w, ∃ c : IntVec n,
      L.IsPart x c ∧ L.loss c = L.loss w ∧ L.normNat c = m :=
    ⟨L.normNat w, w, L.self_mem_shortestLifts w, w, rfl, rfl, rfl⟩
  obtain ⟨m, ⟨x, hx, c, hc_part, hc_loss, hcm⟩, hmin⟩ := exists_min_nat _ hex
  have hx_sh : L.IsShortest x :=
    IsShortest.of_sameMod2_eq_norm L hw (L.mem_shortestLifts.mp hx).1 (L.mem_shortestLifts.mp hx).2
  -- Show `x` has the same `loss` and same `shortestLifts` as `w`:
  have hXeq : ∀ y, y ∈ L.shortestLifts x ↔ y ∈ L.shortestLifts w := fun y => by
    obtain ⟨hsm, hnm⟩ := L.mem_shortestLifts.mp hx
    simp only [L.mem_shortestLifts]
    exact ⟨fun ⟨h1, h2⟩ => ⟨SameMod2.trans hsm h1, h2.trans hnm⟩,
           fun ⟨h1, h2⟩ => ⟨SameMod2.trans (SameMod2.symm hsm) h1, h2.trans hnm.symm⟩⟩
  have hloss_x : L.loss x = L.loss w := L.loss_eq_of_mem_shortestLifts hw hx
  have hc_min_w : ∀ y ∈ L.shortestLifts w, ∀ b : IntVec n, L.IsPart y b → L.loss b = L.loss w →
      L.normNat c ≤ L.normNat b := by
    intro y hy b hbp hbl
    apply Classical.byContradiction; intro hgt
    exact hmin (L.normNat b) (by omega) ⟨y, hy, b, hbp, hbl, rfl⟩
  have hdesc := L.thm_descent hx_sh hc_part (hc_loss.trans hloss_x.symm)
    (fun y hy b hbp hbl => hc_min_w y ((hXeq y).mp hy) b hbp (hbl.trans hloss_x))
  rw [hloss_x] at hdesc
  exact ⟨x, hx, c, hc_part, hc_loss, hc_min_w, hdesc⟩

end IntLattice

end FJ.Lattices.LongShadows
