import FJ.Lattices.LongShadows.DescentFischer

/-!
# Section 2. Interpolation on two faces

A polynomial separates the character assignment from lower degrees.
Double counting on the two faces compares its degree to both twisted
deficits.
-/

namespace FJ.Lattices.LongShadows

open Classical

namespace IntLattice

variable {n : Nat} (L : IntLattice n)

/-- Existence of a polynomial of degree `≤ a^2` agreeing with `ξ((a - v)/2)` on `X_a`. -/
theorem exists_twist_interp {a : IntVec n} (ha : L.IsShortest a) (ξ : SignChar n) :
    ∃ d : Nat, d ≤ L.normNat a ∧ ∃ f : RatVec n → Rat, PolyFun n d f ∧
      ∀ v ∈ L.shortestLifts a, f (ofInt v) = (ξ.val (fun i => (a i - v i) / 2) : Rat) := by
  -- Use the explicit face indicator `F_u(x) = ∏_{j=1}^{A} (x · u - A + 2j)` for each `u ∈ X_a`.
  let A := L.normNat a
  let Fu (u : IntVec n) (x : RatVec n) : Rat :=
    (List.range A).foldr (fun j acc => (L.dotQ x (ofInt u) - (A : Rat) + 2 * ((j + 1 : Nat) : Rat)) * acc) 1
  have hFu_poly : ∀ u : IntVec n, PolyFun n A (Fu u) := fun u => by
    have h := PolyFun.listProd (List.range A)
      (fun j x => L.dotQ x (ofInt u) - (A : Rat) + 2 * ((j + 1 : Nat) : Rat))
      (fun j _ => PolyFun.add (PolyFun.sub (PolyFun.dot_form L.bilin (ofInt u)) (PolyFun.const 1 (A : Rat)))
        (PolyFun.const 1 _))
    simpa [Fu, List.length_range] using h
  have hFu_self : ∀ u ∈ L.shortestLifts a, 0 < Fu u (ofInt u) := by
    intro u hu
    have hnu : L.normI u = L.normI a := (L.mem_shortestLifts.mp hu).2
    have go : ∀ l : List Nat, 0 < l.foldr (fun j acc => (L.dotQ (ofInt u) (ofInt u) - (A : Rat) + 2 * ((j + 1 : Nat) : Rat)) * acc) 1 := by
      intro l; induction l with
      | nil => simp; decide
      | cons j l ih =>
        simp only [List.foldr_cons]
        have hpos : (0 : Rat) < L.dotQ (ofInt u) (ofInt u) - (A : Rat) + 2 * ((j + 1 : Nat) : Rat) := by
          have hdot : L.dotQ (ofInt u) (ofInt u) = (A : Rat) := by
            rw [L.dotQ_ofInt]; change (L.normI u : Rat) = (A : Rat); rw [hnu, ← L.normNat_cast a]; rfl
          rw [hdot]; have := rat_natCast_pos (Nat.succ_pos j); grind
        exact Rat.mul_pos hpos ih
    exact go (List.range A)
  have hFu_other : ∀ u ∈ L.shortestLifts a, ∀ v ∈ L.shortestLifts a, v ≠ u → Fu u (ofInt v) = 0 := by
    intro u hu v hv hne
    have ⟨hsum, hdiff, _⟩ := L.halfDiff_add_halfSum hu hv
    have hdp : 0 < L.halfDiffNorm u v := by
      apply Classical.byContradiction; intro h0
      have hu_sh := IsShortest.of_sameMod2_eq_norm L ha (L.mem_shortestLifts.mp hu).1 (L.mem_shortestLifts.mp hu).2
      have hsm := SameMod2.trans (SameMod2.symm (L.mem_shortestLifts.mp hu).1) (L.mem_shortestLifts.mp hv).1
      obtain ⟨p, rfl⟩ := hsm
      have hsub : subInt u (subInt u (smulInt 2 p)) = smulInt 2 p := by funext i; simp [subInt, smulInt]; omega
      have hhd : L.halfDiffNorm u (subInt u (smulInt 2 p)) = L.normNat p := by
        unfold halfDiffNorm normNat; rw [hsub, L.normI_smul]
        have : (2 * 2 * L.normI p) / 4 = L.normI p := by omega
        rw [this]
      rw [hhd] at h0
      have hp0 : L.normI p = 0 := by rw [← L.normNat_cast p]; omega
      have pz := (L.normI_eq_zero_iff p).mp hp0
      apply hne; rw [pz]; funext i; simp [subInt, smulInt, zeroInt]
    have hdotQ : L.dotQ (ofInt v) (ofInt u) = (A : Rat) - 2 * (L.halfDiffNorm u v : Rat) := by
      rw [L.dotQ_ofInt, L.dotI_comm v u]
      have heq : L.dotI u v = (A : Int) - 2 * (L.halfDiffNorm u v : Int) := by omega
      rw [heq, Rat.intCast_sub, Rat.intCast_mul]; rfl
    have hmem : L.halfDiffNorm u v - 1 ∈ List.range A := by rw [List.mem_range]; omega
    have go : ∀ l : List Nat, L.halfDiffNorm u v - 1 ∈ l →
        l.foldr (fun j acc => (L.dotQ (ofInt v) (ofInt u) - (A : Rat) + 2 * ((j + 1 : Nat) : Rat)) * acc) 1 = 0 := by
      intro l hl; induction l with
      | nil => cases hl
      | cons j l ih =>
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hl with rfl | hl'
        · rw [hdotQ]; have : L.halfDiffNorm u v - 1 + 1 = L.halfDiffNorm u v := by omega
          rw [this]; grind
        · rw [ih hl']; grind
    exact go (List.range A) hmem
  let f : RatVec n → Rat := fun x =>
    sumListRat ((L.shortestLifts a).map fun u =>
      (ξ.val (fun i => (a i - u i) / 2) : Rat) * (Fu u (ofInt u))⁻¹ * Fu u x)
  have hf_poly : PolyFun n A f := by
    have go : ∀ l : List (IntVec n), PolyFun n A (fun x =>
        sumListRat (l.map fun u => (ξ.val (fun i => (a i - u i) / 2) : Rat) * (Fu u (ofInt u))⁻¹ * Fu u x)) := by
      intro l; induction l with
      | nil => exact PolyFun.const A 0
      | cons u l ih =>
        simp only [List.map_cons, sumListRat_cons]
        exact PolyFun.add (PolyFun.smul _ (hFu_poly u)) ih
    exact go (L.shortestLifts a)
  refine ⟨A, Nat.le_refl A, f, hf_poly, fun v hv => ?_⟩
  dsimp only [f]
  rw [sumListRat_map_congr _ (g := fun u => if u = v then (ξ.val (fun i => (a i - v i) / 2) : Rat) else 0) (fun u hu => by
    by_cases huv : u = v
    · subst huv; rw [if_pos rfl]
      have hnz : Fu u (ofInt u) ≠ 0 := by have := hFu_self u hu; grind
      rw [Rat.mul_assoc, Rat.inv_mul_cancel _ hnz, Rat.mul_one]
    · rw [if_neg huv, hFu_other u hu v hv (fun h => huv h.symm)]; grind)]
  rw [sumListRat_map_single _ (L.shortestLifts_nodup a) v _, if_pos hv]

theorem exists_min_twistDeg {a : IntVec n} (ha : L.IsShortest a) (ξ : SignChar n) :
    ∃ d : Nat, (∃ f : RatVec n → Rat, PolyFun n d f ∧
      ∀ v ∈ L.shortestLifts a, f (ofInt v) = (ξ.val (fun i => (a i - v i) / 2) : Rat)) ∧
      ∀ k < d, ¬∃ f : RatVec n → Rat, PolyFun n k f ∧
      ∀ v ∈ L.shortestLifts a, f (ofInt v) = (ξ.val (fun i => (a i - v i) / 2) : Rat) := by
  apply exists_min_nat
  obtain ⟨d, _, f, hf, hval⟩ := L.exists_twist_interp ha ξ
  exact ⟨d, f, hf, hval⟩

/-- Least degree `d_ξ(a)` of a polynomial agreeing with `ξ((a - v)/2)` on `X_a`. -/
noncomputable def twistDeg (ξ : SignChar n) (a : IntVec n) : Nat :=
  if ha : L.IsShortest a then Classical.choose (L.exists_min_twistDeg ha ξ) else 0

theorem exists_twistDeg_poly {a : IntVec n} (ha : L.IsShortest a) (ξ : SignChar n) :
    ∃ f : RatVec n → Rat, PolyFun n (L.twistDeg ξ a) f ∧
      ∀ v ∈ L.shortestLifts a, f (ofInt v) = (ξ.val (fun i => (a i - v i) / 2) : Rat) := by
  unfold twistDeg; rw [dif_pos ha]
  exact (Classical.choose_spec (L.exists_min_twistDeg ha ξ)).1

theorem twistDeg_minimal {a : IntVec n} (ha : L.IsShortest a) (ξ : SignChar n) {k : Nat}
    (hk : k < L.twistDeg ξ a) (f : RatVec n → Rat) (hf : PolyFun n k f) :
    ¬∀ v ∈ L.shortestLifts a, f (ofInt v) = (ξ.val (fun i => (a i - v i) / 2) : Rat) := by
  unfold twistDeg at hk; rw [dif_pos ha] at hk
  intro hall
  exact (Classical.choose_spec (L.exists_min_twistDeg ha ξ)).2 k hk ⟨f, hf, hall⟩

/-- **Theorem 2.2 (`thm:interpolate`)**:
For an orthogonal partition `a + b` of a shortest lift:
1. `|2 u(a) - R_ξ(a)| ≤ d_ξ(a)`
2. `d_ξ(a) ≤ R_ξ(a + b) - R_ξ(b)`
3. `u(a) + u(b) ≤ R_ξ(a + b)` (`eq:twofaces`). -/
theorem thm_interpolate {a b : IntVec n} (hw : L.IsShortest (addInt a b)) (horth : L.dotI a b = 0)
    (ξ : SignChar n) :
    (L.twistedDeficit ξ a ≤ 2 * L.loss a + L.twistDeg ξ a ∧
     2 * L.loss a ≤ L.twistedDeficit ξ a + L.twistDeg ξ a) ∧
    L.twistDeg ξ a + L.twistedDeficit ξ b ≤ L.twistedDeficit ξ (addInt a b) ∧
    L.loss a + L.loss b ≤ L.twistedDeficit ξ (addInt a b) := by
  have ha : L.IsShortest a := L.partition_sub_shortest_left hw horth
  have hb : L.IsShortest b := L.partition_sub_shortest_right hw horth
  -- Part 1: `|ρ_ξ(a) - σ(a)| ≤ d_ξ(a)` by multiplying by the degree-`d_ξ(a)` interpolating polynomial.
  have hpart1 : L.twistedDeficit ξ a ≤ 2 * L.loss a + L.twistDeg ξ a ∧
      2 * L.loss a ≤ L.twistedDeficit ξ a + L.twistDeg ξ a := by
    obtain ⟨P, hP_poly, hP_val⟩ := L.exists_twistDeg_poly ha ξ
    have hle1 : L.twistedOrder ξ a ≤ L.sigma a + L.twistDeg ξ a := by
      obtain ⟨f, hf, hne⟩ := L.exists_twistedOrder_witness ha (SignChar.trivial n)
      apply L.twistedOrder_le_of_nonzero ha ξ (PolyFun.mul hf hP_poly)
      have heq : sumListRat ((L.shortestLifts a).map fun v => L.twistedSign ξ a v * (f (ofInt v) * P (ofInt v))) =
          sumListRat ((L.shortestLifts a).map fun v => L.twistedSign (SignChar.trivial n) a v * f (ofInt v)) := by
        apply sumListRat_map_congr; intro v hv
        rw [hP_val v hv]; simp only [twistedSign, SignChar.trivial]
        have hsq : ((ξ.val (fun i => (a i - v i) / 2) : Rat) * (ξ.val (fun i => (a i - v i) / 2) : Rat)) = 1 := by
          rw [← Rat.intCast_mul, ξ.val_sq]; rfl
        grind
      rw [heq]; exact hne
    have hle2 : L.sigma a ≤ L.twistedOrder ξ a + L.twistDeg ξ a := by
      obtain ⟨f, hf, hne⟩ := L.exists_twistedOrder_witness ha ξ
      apply L.twistedOrder_le_of_nonzero ha (SignChar.trivial n) (PolyFun.mul hf hP_poly)
      have heq : sumListRat ((L.shortestLifts a).map fun v =>
            L.twistedSign (SignChar.trivial n) a v * (f (ofInt v) * P (ofInt v))) =
          sumListRat ((L.shortestLifts a).map fun v => L.twistedSign ξ a v * f (ofInt v)) := by
        apply sumListRat_map_congr; intro v hv
        rw [hP_val v hv]; simp only [twistedSign, SignChar.trivial]; grind
      rw [heq]; exact hne
    have hpa := (L.sigma_parity ha).2
    have hta := L.twistedOrder_le_norm ha ξ
    unfold twistedDeficit; omega
  -- Use the interpolating weight on the first part to recover the order on the second.
  have hpart2_gen : ∀ (a' b' : IntVec n), L.IsShortest (addInt a' b') → L.dotI a' b' = 0 →
      L.twistDeg ξ a' + L.twistedDeficit ξ b' ≤ L.twistedDeficit ξ (addInt a' b') := by
    intro a' b' hw' horth'
    have ha' : L.IsShortest a' := L.partition_sub_shortest_left hw' horth'
    have hb' : L.IsShortest b' := L.partition_sub_shortest_right hw' horth'
    let A := L.normNat a'
    let j := L.twistedOrder ξ b'
    let d := L.twistDeg ξ a'
    -- Step 2a: Take witness `Q₀` of degree `j` on `X_{b'}` and compose with orthogonal projection onto `U_{b'} = span(X_{b'})`.
    obtain ⟨Q₀, hQ₀_poly, hQ₀_ne⟩ := L.exists_twistedOrder_witness hb' ξ
    -- Subspace `Ub = span(X_{b'})`:
    let Ub : RatSubspace n := fun z =>
      ∃ c : Fin (L.shortestLifts b').length → Rat,
        z = linCombRat c (fun i => ofInt ((L.shortestLifts b').get i))
    have hUb : IsRatSubspace Ub := by
      refine ⟨⟨fun _ => 0, by funext k; simp [linCombRat, zeroRat]; exact (sumFinRat_zero _ (fun _ => by simp)).symm⟩, ?_, ?_⟩
      · rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
        refine ⟨fun i => c₁ i + c₂ i, ?_⟩
        funext k; simp only [linCombRat, addRat, ← sumFinRat_add]
        apply sumFinRat_congr; intro i; grind
      · rintro c _ ⟨c₁, rfl⟩
        refine ⟨fun i => c * c₁ i, ?_⟩
        funext k; simp only [linCombRat, smulRat, ← sumFinRat_mul_left]
        apply sumFinRat_congr; intro i; grind
    -- Projection `π_Ub` is a linear map `RatVec n → RatVec n`.
    let projB (z : RatVec n) : RatVec n := projSubspace L.bilin hUb z
    -- Express `projB z` linearly in coordinates of `z`: `projB z k = ∑_i T k i * z i` where `T k i = projB (unitRat i) k`.
    let Tmat : Fin n → RatVec n := fun k i => projB (ofInt (unitInt i)) k
    have hprojB_lin : ∀ z : RatVec n, projB z = fun k => sumFinRat fun i => Tmat k i * z i := by
      intro z
      have hz : z = fun t => sumFinRat fun i => smulRat (z i) (ofInt (unitInt i)) t := by
        funext t
        rw [sumFinRat_congr (g := fun i : Fin n => if i = t then z i else 0) (fun i => by
          unfold smulRat ofInt unitInt
          by_cases h : i = t
          · subst h; simp
          · have h' : t ≠ i := fun heq => h heq.symm
            simp [h, h'])]
        exact (sumFinRat_single t z).symm
      -- Show `projB` commutes with finite sums.
      have hproj_sum : ∀ (l : List (Fin n)),
          projB (fun t => sumListRat (l.map fun i => smulRat (z i) (ofInt (unitInt i)) t)) =
          fun k => sumListRat (l.map fun i => z i * projB (ofInt (unitInt i)) k) := by
        intro l; induction l with
        | nil =>
          have h0 : (fun t => sumListRat (([] : List (Fin n)).map fun i => smulRat (z i) (ofInt (unitInt i)) t)) = zeroRat n := rfl
          rw [h0]
          have hp0 : projB (zeroRat n) = zeroRat n :=
            projSubspace_eq_self L.bilin hUb hUb.1
          rw [hp0]; funext k; rfl
        | cons i l ih =>
          simp only [List.map_cons, sumListRat_cons]
          have hadd : (fun t => smulRat (z i) (ofInt (unitInt i)) t +
              sumListRat (l.map fun j => smulRat (z j) (ofInt (unitInt j)) t)) =
              addRat (smulRat (z i) (ofInt (unitInt i)))
                (fun t => sumListRat (l.map fun j => smulRat (z j) (ofInt (unitInt j)) t)) := rfl
          dsimp only [projB]
          rw [hadd, projSubspace_add, projSubspace_smul]
          change addRat (smulRat (z i) (projB (ofInt (unitInt i)))) (projB _) = _
          rw [ih]
          funext k; rfl
      conv => lhs; rw [hz]
      have h1 := hproj_sum (List.finRange n)
      change projB (fun t => sumListRat ((List.finRange n).map fun i => smulRat (z i) (ofInt (unitInt i)) t)) = _
      rw [h1]; funext k; unfold sumFinRat Tmat
      apply sumListRat_map_congr; intro i _; grind
    let Q : RatVec n → Rat := fun z => Q₀ (projB z)
    have hQ_poly : PolyFun n j Q := by
      have h := PolyFun.comp_lin Tmat hQ₀_poly
      have heq : (fun z => Q₀ (fun k => sumFinRat fun i => Tmat k i * z i)) = Q := by
        funext z; simp only [Q, hprojB_lin z]
      rw [← heq]; exact h
    have hQ_on_b : ∀ y ∈ L.shortestLifts b', Q (ofInt y) = Q₀ (ofInt y) := by
      intro y hy
      obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hy
      have hmem : Ub (ofInt ((L.shortestLifts b').get idx)) := by
        refine ⟨fun k => if k = idx then 1 else 0, ?_⟩
        funext t; unfold linCombRat
        rw [sumFinRat_congr (g := fun k => if k = idx then ofInt ((L.shortestLifts b').get k) t else 0) (fun k => by
          by_cases h : k = idx
          · subst h; simp
          · simp [h])]
        exact (sumFinRat_single idx (fun k => ofInt ((L.shortestLifts b').get k) t)).symm
      simp only [Q, projB, projSubspace_eq_self L.bilin hUb hmem]
    have hQ_orth_a : ∀ x ∈ L.shortestLifts a', ∀ y ∈ L.shortestLifts b',
        Q (ofInt (addInt x y)) = Q₀ (ofInt y) := by
      intro x hx y hy
      have hx_proj0 : projB (ofInt x) = zeroRat n := by
        symm
        apply projSubspace_unique L.bilin hUb (ofInt x) (zeroRat n) hUb.1
        rintro _ ⟨c, rfl⟩
        have hsub : subRat (ofInt x) (zeroRat n) = ofInt x := by funext t; simp [subRat, zeroRat]; grind
        rw [hsub]
        change L.bilin.dot (ofInt x) (fun t => sumFinRat fun i => smulRat (c i) (ofInt ((L.shortestLifts b').get i)) t) = 0
        rw [L.bilin.dot_fin_sum_right]
        apply sumFinRat_zero; intro i
        rw [L.bilin.dot_smul_right]
        have ho := (L.partition_sub_orth hw' horth' hx (List.get_mem _ i)).1
        have hq : L.bilin.dot (ofInt x) (ofInt ((L.shortestLifts b').get i)) = (L.dotI x ((L.shortestLifts b').get i) : Rat) :=
          L.dotQ_ofInt _ _
        rw [hq, ho]; simp
      have hadd : projB (ofInt (addInt x y)) = projB (ofInt y) := by
        dsimp only [projB]
        rw [ofInt_add, projSubspace_add]
        change addRat (projB (ofInt x)) (projB (ofInt y)) = _
        rw [hx_proj0]
        funext t; simp [addRat, zeroRat]; grind
      simp only [Q, hadd]; exact hQ_on_b y hy
    -- Step 2b: Construct weights `ν : Fin m → Rat` on `Xa = X_{a'}` annihilating all `PolyFun n k` (`k < d`)
    -- and satisfying `∑_{i} ν i * ξ((a' - Xa[i])/2) ≠ 0`.
    let Xa := L.shortestLifts a'
    let m := Xa.length
    have hex_nu : ∃ ν : Fin m → Rat,
        (∀ k < d, ∀ f : RatVec n → Rat, PolyFun n k f →
          sumFinRat (fun i : Fin m => ν i * f (ofInt (Xa.get i))) = 0) ∧
        sumFinRat (fun i : Fin m => ν i * (ξ.val (fun t => (a' t - Xa.get i t) / 2) : Rat)) ≠ 0 := by
      cases hd0 : d with
      | zero =>
        obtain ⟨i₀, hi₀⟩ := List.mem_iff_get.mp (L.self_mem_shortestLifts a')
        refine ⟨fun i => if i = i₀ then 1 else 0, fun k hk => by omega, ?_⟩
        rw [sumFinRat_congr (g := fun i : Fin m =>
            if i = i₀ then (ξ.val (fun t => (a' t - Xa.get i t) / 2) : Rat) else 0) (fun i => by
          by_cases h : i = i₀ <;> simp [h])]
        rw [sumFinRat_single, hi₀]
        have hz : (fun t => (a' t - a' t) / 2) = zeroInt n := by funext t; simp [zeroInt]
        rw [hz, ξ.val_zero]; decide
      | succ d' =>
        let Wpoly : RatSubspace m := fun v =>
          ∃ f : RatVec n → Rat, PolyFun n d' f ∧ ∀ i : Fin m, v i = f (ofInt (Xa.get i))
        have hWpoly : IsRatSubspace Wpoly := by
          refine ⟨⟨fun _ => 0, PolyFun.const d' 0, fun _ => rfl⟩, ?_, ?_⟩
          · rintro _ _ ⟨f₁, hf1, hv1⟩ ⟨f₂, hf2, hv2⟩
            exact ⟨fun x => f₁ x + f₂ x, PolyFun.add hf1 hf2, fun i => by simp [addRat, hv1 i, hv2 i]⟩
          · rintro c _ ⟨f₁, hf1, hv1⟩
            exact ⟨fun x => c * f₁ x, PolyFun.smul c hf1, fun i => by simp [smulRat, hv1 i]⟩
        let target : RatVec m := fun i => (ξ.val (fun t => (a' t - Xa.get i t) / 2) : Rat)
        have hnot_mem : ¬Wpoly target := by
          rintro ⟨f, hf, hfeq⟩
          apply L.twistDeg_minimal ha' ξ (show d' < d by omega) f hf
          intro v hv
          obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hv
          exact (hfeq i).symm
        obtain ⟨ν, hν_orth, hν_ne⟩ := exists_orth_witness (SymBilin.std m) hWpoly hnot_mem
        refine ⟨ν, fun k hk f hf => ?_, ?_⟩
        · have hfk : PolyFun n d' f := PolyFun.mono (by omega) hf
          have hmem : Wpoly (fun i => f (ofInt (Xa.get i))) := ⟨f, hfk, fun _ => rfl⟩
          have ho := hν_orth _ hmem
          rw [SymBilin.std_dot] at ho; exact ho
        · rw [SymBilin.std_dot] at hν_ne; grind
    obtain ⟨ν, hν_ann, hν_ne⟩ := hex_nu
    -- Step 2c: Form `G(Z) = ∑_{i : Fin m} ∑_{v ∈ X_{a'+b'}} ν(i) ε_{a'}(Xa[i]) ε_{ξ, a'+b'}(v) Q(v) Z^{(A - v · Xa[i])/2}`.
    have hexp_ok : ∀ x ∈ Xa, ∀ v ∈ L.shortestLifts (addInt a' b'),
        0 ≤ L.normI a' - L.dotI v x ∧
        (L.normI a' - L.dotI v x) % 2 = 0 ∧
        (L.normI a' - L.dotI v x) / 2 ≤ L.normI a' := by
      intro x hx v hv
      obtain ⟨⟨p, rfl⟩, hnp⟩ := L.mem_shortestLifts.mp hx
      obtain ⟨⟨q, rfl⟩, hnq⟩ := L.mem_shortestLifts.mp hv
      have hp_part : L.IsPart a' p := L.part_to_lift_iff.mpr hnp
      -- `v ± 2x` are in `SameMod2 (a' + b')`, so `(v ± 2x)^2 ≥ (a' + b')^2 = v^2`.
      have hsub2 : SameMod2 (addInt a' b') (subInt (subInt (addInt a' b') (smulInt 2 q)) (smulInt 2 (subInt a' (smulInt 2 p)))) :=
        ⟨addInt q (subInt a' (smulInt 2 p)), by funext t; simp [subInt, smulInt, addInt]; omega⟩
      have hadd2 : SameMod2 (addInt a' b') (addInt (subInt (addInt a' b') (smulInt 2 q)) (smulInt 2 (subInt a' (smulInt 2 p)))) :=
        ⟨subInt q (subInt a' (smulInt 2 p)), by funext t; simp [subInt, smulInt, addInt]; omega⟩
      have h1 := hw' _ hsub2
      have h2 := hw' _ hadd2
      conv at h1 => rhs; rw [L.normI_sub, L.dotI_smul_right, L.normI_smul, hnq, hnp]
      conv at h2 => rhs; rw [L.normI_add, L.dotI_smul_right, L.normI_smul, hnq, hnp]
      have hpar : L.normI a' - L.dotI (subInt (addInt a' b') (smulInt 2 q)) (subInt a' (smulInt 2 p)) =
          2 * (L.normI p + L.dotI q a' - 2 * L.dotI q p) := by
        rw [L.dotI_sub_left, L.dotI_sub_right, L.dotI_sub_right, L.dotI_add_left, L.dotI_add_left,
          L.dotI_smul_left, L.dotI_smul_left, L.dotI_smul_right, L.dotI_smul_right, L.dotI_smul_right]
        rw [L.dotI_comm b' a', horth']
        have hbp : L.dotI b' p = 0 := by
          have ho1 := (L.partition_sub_orth hw' horth' hx (L.self_mem_shortestLifts b')).1
          rw [L.dotI_sub_left, horth', L.dotI_smul_left] at ho1
          rw [L.dotI_comm b' p]; omega
        rw [hbp]; unfold IsPart at hp_part
        have hda : L.dotI a' a' = L.normI a' := rfl
        rw [hda]; omega
      refine ⟨by omega, by omega, by omega⟩
    let expVal (x v : IntVec n) : Nat := ((L.normI a' - L.dotI v x) / 2).toNat
    have hexpVal_cast : ∀ x ∈ Xa, ∀ v ∈ L.shortestLifts (addInt a' b'),
        (expVal x v : Int) = (L.normI a' - L.dotI v x) / 2 ∧ expVal x v ≤ A := by
      intro x hx v hv
      have ⟨h1, _, h3⟩ := hexp_ok x hx v hv
      have hA := L.normNat_cast a'
      unfold expVal; exact ⟨by omega, by omega⟩
    let G : RatPoly := polyTrunc (A + 1) fun k =>
      sumFinRat (fun i : Fin m =>
        sumListRat ((L.shortestLifts (addInt a' b')).map fun v =>
          if expVal (Xa.get i) v = k then
            ν i * L.ordinarySign a' (Xa.get i) * L.twistedSign ξ (addInt a' b') v * Q (ofInt v)
          else 0))
    have hG_len : G.len ≤ A + 1 := polyTrunc_len_le _ _
    -- Step 2d: `G.coeff 0 ≠ 0`, hence `G ≠ 0`.
    have hG_zero : G.coeff 0 =
        sumFinRat (fun i : Fin m => ν i * (ξ.val (fun t => (a' t - Xa.get i t) / 2) : Rat)) *
        sumListRat ((L.shortestLifts b').map fun y => L.twistedSign ξ b' y * Q₀ (ofInt y)) := by
      simp only [G, polyTrunc_coeff, Nat.zero_lt_succ A, ite_true]
      rw [← sumFinRat_mul_right]
      apply sumFinRat_congr; intro i
      let x := Xa.get i
      have hx : x ∈ Xa := List.get_mem Xa i
      -- `expVal x v = 0 ↔ v · x = a'^2 ↔ v = x + y` for a unique `y ∈ X_{b'}`.
      have hface_iff : ∀ v ∈ L.shortestLifts (addInt a' b'),
          expVal x v = 0 ↔ ∃ y ∈ L.shortestLifts b', v = addInt x y := by
        intro v hv
        have ⟨h1, h2, _⟩ := hexp_ok x hx v hv
        have hcast := (hexpVal_cast x hx v hv).1
        constructor
        · intro he0
          have hdot_eq : L.dotI v x = L.normI a' := by omega
          let y := subInt v x
          have hveq : v = addInt x y := by funext t; simp [y, addInt, subInt]; omega
          refine ⟨y, L.mem_shortestLifts.mpr ⟨?_, ?_⟩, hveq⟩
          · obtain ⟨⟨px, hpx⟩, _⟩ := L.mem_shortestLifts.mp hx
            obtain ⟨⟨qv, hqv⟩, _⟩ := L.mem_shortestLifts.mp hv
            refine ⟨subInt qv px, ?_⟩
            funext t; simp only [y, subInt, smulInt]; rw [hpx, hqv]; simp [addInt, subInt, smulInt]; omega
          · have hnv := (L.mem_shortestLifts.mp hv).2
            have hnx := (L.mem_shortestLifts.mp hx).2
            rw [L.normI_add, horth'] at hnv
            unfold y; rw [L.normI_sub, hnv, hnx, hdot_eq]; omega
        · rintro ⟨y, hy, rfl⟩
          have ho := (L.partition_sub_orth hw' horth' hx hy).1
          have hnx := (L.mem_shortestLifts.mp hx).2
          have hdot : L.dotI (addInt x y) x = L.normI a' := by
            rw [L.dotI_add_left, L.dotI_comm y x, ho]; change L.normI x + 0 = L.normI a'; omega
          omega
      -- Filter `X_{a'+b'}` to `expVal x v = 0` and apply bijection `y ↦ x + y`.
      let face := (L.shortestLifts (addInt a' b')).filter fun v => decide (expVal x v = 0)
      have hfilt : sumListRat ((L.shortestLifts (addInt a' b')).map fun v =>
          if expVal x v = 0 then ν i * L.ordinarySign a' x * L.twistedSign ξ (addInt a' b') v * Q (ofInt v) else 0) =
          sumListRat (face.map fun v => ν i * L.ordinarySign a' x * L.twistedSign ξ (addInt a' b') v * Q (ofInt v)) := by
        have go : ∀ l : List (IntVec n),
            sumListRat (l.map fun v => if expVal x v = 0 then ν i * L.ordinarySign a' x * L.twistedSign ξ (addInt a' b') v * Q (ofInt v) else 0) =
            sumListRat ((l.filter fun v => decide (expVal x v = 0)).map fun v =>
              ν i * L.ordinarySign a' x * L.twistedSign ξ (addInt a' b') v * Q (ofInt v)) := by
          intro l; induction l with
          | nil => rfl
          | cons v l ih =>
            by_cases hv : expVal x v = 0
            · simp [hv, ih]
            · simp only [List.map_cons, sumListRat_cons, List.filter_cons, decide_eq_false hv, if_neg hv, ih]; grind
        exact go _
      rw [hfilt, ← sumListRat_map_mul_left]
      apply sumListRat_map_bij face (L.shortestLifts b')
        ((L.shortestLifts_nodup _).filter _) (L.shortestLifts_nodup b')
        (fun v => subInt v x) (fun y => addInt x y)
        (fun v hv => by
          simp only [face, List.mem_filter, decide_eq_true_eq] at hv
          obtain ⟨y, hy, rfl⟩ := (hface_iff v hv.1).mp hv.2
          have : subInt (addInt x y) x = y := by funext t; simp [addInt, subInt]; omega
          rw [this]; exact hy)
        (fun y hy => by
          have ⟨_, hmem⟩ := L.partition_sub_orth hw' horth' hx hy
          simp only [face, List.mem_filter, decide_eq_true_eq]
          exact ⟨hmem, (hface_iff _ hmem).mpr ⟨y, hy, rfl⟩⟩)
        (fun v _ => by funext t; simp [addInt, subInt]; omega)
        (fun y _ => by funext t; simp [addInt, subInt]; omega)
      intro v hv
      simp only [face, List.mem_filter, decide_eq_true_eq] at hv
      obtain ⟨y, hy, rfl⟩ := (hface_iff v hv.1).mp hv.2
      have hsub : subInt (addInt x y) x = y := by funext t; simp [addInt, subInt]; omega
      rw [hsub, hQ_orth_a x hx y hy]
      -- Simplify signs: `ordinarySign a' x * twistedSign ξ (a'+b') (x+y) = ξ((a'-x)/2) * twistedSign ξ b' y`.
      obtain ⟨⟨px, hpx⟩, _⟩ := L.mem_shortestLifts.mp hx
      obtain ⟨⟨py, hpy⟩, _⟩ := L.mem_shortestLifts.mp hy
      have hxy_eq : addInt x y = subInt (addInt a' b') (smulInt 2 (addInt px py)) := by
        rw [hpx, hpy]; funext t; simp [addInt, subInt, smulInt]; omega
      have hpx_eq : (fun t => (a' t - x t) / 2) = px := by
        rw [hpx]; funext t; simp [subInt, smulInt]; omega
      have hpxpy_orth : L.dotI px py = 0 := by
        have ho1 := (L.partition_sub_orth hw' horth' hx hy).1
        have ho2 := (L.partition_sub_orth hw' horth' hx (L.self_mem_shortestLifts b')).1
        have ho3 := (L.partition_sub_orth hw' horth' (L.self_mem_shortestLifts a') hy).1
        rw [hpx] at ho2; rw [hpy] at ho3; rw [hpx, hpy] at ho1
        rw [L.dotI_sub_left, horth', L.dotI_smul_left] at ho2
        rw [L.dotI_sub_right, horth', L.dotI_smul_right] at ho3
        rw [L.dotI_sub_left, L.dotI_sub_right, L.dotI_sub_right, horth',
          L.dotI_smul_left, L.dotI_smul_left, L.dotI_smul_right, L.dotI_smul_right] at ho1
        omega
      have hnorm_add : L.normNat (addInt px py) = L.normNat px + L.normNat py := by
        have h1 := L.normI_add px py; rw [hpxpy_orth] at h1
        have hn1 := L.normNat_cast (addInt px py); have hn2 := L.normNat_cast px; have hn3 := L.normNat_cast py
        omega
      have hsign_sq : (-1 : Rat) ^ L.normNat px * (-1 : Rat) ^ L.normNat px = 1 := by
        induction L.normNat px with
        | zero => simp
        | succ k ih => rw [Rat.pow_succ]; grind
      rw [hxy_eq, L.twistedSign_part, hnorm_add, rat_pow_add_exp, ξ.add, Rat.intCast_mul, hpx_eq]
      rw [hpx, hpy, L.ordinarySign_part, L.twistedSign_part]; grind
    have hG_ne : G ≠ 0 := by
      intro h0
      have h0' := congrArg (fun p => p.coeff 0) h0
      rw [RatPoly.zero_coeff, hG_zero] at h0'
      have h1 : sumFinRat (fun i : Fin m => ν i * (ξ.val (fun t => (a' t - Xa.get i t) / 2) : Rat)) = 0 ∨
          sumListRat ((L.shortestLifts b').map fun y => L.twistedSign ξ b' y * Q₀ (ofInt y)) = 0 := by
        by_cases ha0 : sumFinRat (fun i : Fin m => ν i * (ξ.val (fun t => (a' t - Xa.get i t) / 2) : Rat)) = 0
        · exact Or.inl ha0
        · right
          have := congrArg ((sumFinRat (fun i : Fin m => ν i * (ξ.val (fun t => (a' t - Xa.get i t) / 2) : Rat)))⁻¹ * ·) h0'
          rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ ha0, Rat.one_mul, Rat.mul_zero] at this; exact this
      rcases h1 with h1 | h1
      · exact hν_ne h1
      · exact hQ₀_ne h1
    -- Helper: rewrite `∑_{k=0}^A G.coeff k * f(k)` as double sum over `i, v`.
    have hG_sum : ∀ (g : Nat → Rat),
        sumFinRat (fun k : Fin (A + 1) => G.coeff k.val * g k.val) =
        sumFinRat (fun i : Fin m =>
          sumListRat ((L.shortestLifts (addInt a' b')).map fun v =>
            ν i * L.ordinarySign a' (Xa.get i) * L.twistedSign ξ (addInt a' b') v * Q (ofInt v) * g (expVal (Xa.get i) v))) := by
      intro g
      rw [sumFinRat_congr (g := fun k : Fin (A + 1) =>
          sumFinRat (fun i : Fin m =>
            sumListRat ((L.shortestLifts (addInt a' b')).map fun v =>
              if expVal (Xa.get i) v = k.val then
                ν i * L.ordinarySign a' (Xa.get i) * L.twistedSign ξ (addInt a' b') v * Q (ofInt v)
              else 0) * g k.val)) (fun k => by
        rw [show G.coeff k.val = sumFinRat (fun i : Fin m =>
            sumListRat ((L.shortestLifts (addInt a' b')).map fun v =>
              if expVal (Xa.get i) v = k.val then
                ν i * L.ordinarySign a' (Xa.get i) * L.twistedSign ξ (addInt a' b') v * Q (ofInt v)
              else 0)) by simp only [G, polyTrunc_coeff, k.isLt, ite_true]]
        rw [← sumFinRat_mul_right])]
      rw [sumFinRat_swap]
      apply sumFinRat_congr; intro i
      unfold sumFinRat
      rw [sumListRat_map_congr _ (fun k _ => by rw [← sumListRat_map_mul_right])]
      rw [sumListRat_map_swap]
      apply sumListRat_map_congr; intro v hv
      have hle := (hexpVal_cast (Xa.get i) (List.get_mem Xa i) v hv).2
      change sumFinRat (fun k : Fin (A + 1) =>
        (if expVal (Xa.get i) v = k.val then
          ν i * L.ordinarySign a' (Xa.get i) * L.twistedSign ξ (addInt a' b') v * Q (ofInt v) else 0) * g k.val) = _
      rw [sumFinRat_congr (g := fun k : Fin (A + 1) =>
        if k = ⟨expVal (Xa.get i) v, by omega⟩ then
          ν i * L.ordinarySign a' (Xa.get i) * L.twistedSign ξ (addInt a' b') v * Q (ofInt v) * g k.val
        else 0) (fun k => by
        by_cases hk : k = ⟨expVal (Xa.get i) v, by omega⟩
        · subst hk; simp only [ite_true]
        · have hne : expVal (Xa.get i) v ≠ k.val := fun h => hk (Fin.ext h.symm)
          rw [if_neg hne, if_neg hk]; grind)]
      rw [sumFinRat_single]
    -- Step 2e: `(X - 1)^{ρ_ξ(a'+b') - j} ∣ G` via `dvd_X_sub_one_pow_of_binom_zero`.
    let m1 := L.twistedOrder ξ (addInt a' b') - j
    have hdvd1 : RatPoly.polyDvd ((RatPoly.X - 1) ^ m1) G := by
      apply RatPoly.dvd_X_sub_one_pow_of_binom_zero G hG_len
      intro s hs
      rw [hG_sum (fun k => (binomNat k s : Rat))]
      apply sumFinRat_zero; intro i
      let x := Xa.get i
      have hx : x ∈ Xa := List.get_mem Xa i
      -- `binomRat ((A - v · x)/2) s * Q(v)` is a `PolyFun` in `v` of degree `s + j < ρ_ξ(a'+b')`.
      let Fv : RatVec n → Rat := fun z =>
        binomRat (((A : Rat) - L.dotQ z (ofInt x)) / 2) s * Q z
      have hFv_poly : PolyFun n (s + j) Fv := by
        have hlin : PolyFun n 1 (fun z => ((A : Rat) - L.dotQ z (ofInt x)) / 2) := by
          have : (fun z => ((A : Rat) - L.dotQ z (ofInt x)) / 2) =
              (fun z => (2 : Rat)⁻¹ * ((A : Rat) - L.dotQ z (ofInt x))) := by funext z; rw [Rat.div_def, Rat.mul_comm]
          rw [this]
          exact PolyFun.smul _ (PolyFun.sub (PolyFun.const 1 _) (PolyFun.dot_form L.bilin (ofInt x)))
        exact PolyFun.mul (PolyFun.binom_comp hlin s) hQ_poly
      have hval : ∀ v ∈ L.shortestLifts (addInt a' b'),
          (binomNat (expVal x v) s : Rat) * Q (ofInt v) = Fv (ofInt v) := by
        intro v hv
        have ⟨hnn, hmod2, _⟩ := hexp_ok x hx v hv
        have hcast := (hexpVal_cast x hx v hv).1
        have hA := L.normNat_cast a'
        have hq : ((A : Rat) - L.dotQ (ofInt v) (ofInt x)) / 2 = (expVal x v : Rat) := by
          rw [L.dotQ_ofInt]
          have h2 : (L.normI a' - L.dotI v x) = 2 * ((L.normI a' - L.dotI v x) / 2) := by omega
          have hnum : (A : Rat) - (L.dotI v x : Rat) = 2 * (expVal x v : Rat) := by
            have hI : ((A : Int) - L.dotI v x) = 2 * (expVal x v : Int) := by omega
            have hQ := congrArg (fun z : Int => (z : Rat)) hI
            rw [Rat.intCast_sub, Rat.intCast_mul] at hQ
            exact hQ
          rw [hnum, Rat.div_def]; grind
        simp only [Fv, hq, binomRat_nat]
      have hrew : sumListRat ((L.shortestLifts (addInt a' b')).map fun v =>
          ν i * L.ordinarySign a' x * L.twistedSign ξ (addInt a' b') v * Q (ofInt v) * (binomNat (expVal x v) s : Rat)) =
          (ν i * L.ordinarySign a' x) * sumListRat ((L.shortestLifts (addInt a' b')).map fun v =>
            L.twistedSign ξ (addInt a' b') v * Fv (ofInt v)) := by
        rw [← sumListRat_map_mul_left]
        apply sumListRat_map_congr; intro v hv
        rw [← hval v hv]; grind
      rw [hrew, L.twistedOrder_vanishes hw' ξ (by omega) hFv_poly]; grind
    -- Step 2f: `(X + 1)^d ∣ G` via `dvd_X_add_one_pow_of_binom_zero`.
    have hdvd2 : RatPoly.polyDvd ((RatPoly.X + 1) ^ d) G := by
      apply RatPoly.dvd_X_add_one_pow_of_binom_zero G hG_len
      intro s hs
      rw [sumFinRat_congr (fun k : Fin (A + 1) =>
        show G.coeff k.val * (-1 : Rat) ^ k.val * (binomNat k.val s : Rat) =
             G.coeff k.val * ((-1 : Rat) ^ k.val * (binomNat k.val s : Rat)) by grind)]
      rw [hG_sum (fun k => (-1 : Rat) ^ k * (binomNat k s : Rat))]
      -- Swap sums: outer `v ∈ X_{a'+b'}`, inner `i : Fin m`.
      unfold sumFinRat
      rw [sumListRat_map_swap]
      apply sumListRat_map_zero; intro v hv
      obtain ⟨⟨q, rfl⟩, _⟩ := L.mem_shortestLifts.mp hv
      -- For each `x = a' - 2p ∈ Xa`, `(-1)^{expVal x v} = ordinarySign a' x * (-1)^{q · a'}`.
      have hsign_cancel : ∀ i : Fin m,
          L.ordinarySign a' (Xa.get i) * (-1 : Rat) ^ (expVal (Xa.get i) (subInt (addInt a' b') (smulInt 2 q))) =
          (-1 : Rat) ^ (L.dotI q a').natAbs := by
        intro i
        let x := Xa.get i
        have hx : x ∈ Xa := List.get_mem Xa i
        obtain ⟨⟨p, hpx⟩, hnp⟩ := L.mem_shortestLifts.mp hx
        rw [hpx] at hnp
        have hp_part : L.IsPart a' p := L.part_to_lift_iff.mpr hnp
        have hbp : L.dotI b' p = 0 := by
          have ho1 := (L.partition_sub_orth hw' horth' hx (L.self_mem_shortestLifts b')).1
          rw [hpx, L.dotI_sub_left, horth', L.dotI_smul_left] at ho1
          rw [L.dotI_comm b' p]; omega
        have hpar : (L.normI a' - L.dotI (subInt (addInt a' b') (smulInt 2 q)) x) / 2 =
            L.normI p + L.dotI q a' - 2 * L.dotI q p := by
          rw [hpx, L.dotI_sub_left, L.dotI_sub_right, L.dotI_sub_right, L.dotI_add_left, L.dotI_add_left,
            L.dotI_smul_left, L.dotI_smul_left, L.dotI_smul_right, L.dotI_smul_right, L.dotI_smul_right,
            L.dotI_comm b' a', horth', hbp]
          unfold IsPart at hp_part
          have hda : L.dotI a' a' = L.normI a' := rfl
          rw [hda]; omega
        have hcast := (hexpVal_cast x hx _ hv).1
        have hnp_cast := L.normNat_cast p
        have hmod : (L.normNat p + expVal x (subInt (addInt a' b') (smulInt 2 q))) % 2 = (L.dotI q a').natAbs % 2 := by
          omega
        have hpow_mod : ∀ t : Nat, (-1 : Rat) ^ t = if t % 2 = 0 then 1 else -1 := by
          intro t; induction t with
          | zero => simp
          | succ t iht =>
            rw [Rat.pow_succ, iht]
            by_cases h2 : t % 2 = 0
            · have h2' : (t + 1) % 2 ≠ 0 := by omega
              rw [if_pos h2, if_neg h2']; grind
            · have h2' : (t + 1) % 2 = 0 := by omega
              rw [if_neg h2, if_pos h2']; grind
        change L.ordinarySign a' x * (-1 : Rat) ^ expVal x (subInt (addInt a' b') (smulInt 2 q)) = _
        conv => lhs; arg 1; rw [hpx, L.ordinarySign_part]
        rw [← rat_pow_add_exp, hpow_mod, hpow_mod, hmod]
      let Fx : RatVec n → Rat := fun z =>
        binomRat (((A : Rat) - L.dotQ z (ofInt (subInt (addInt a' b') (smulInt 2 q)))) / 2) s
      have hFx_poly : PolyFun n s Fx := by
        have hlin : PolyFun n 1 (fun z => ((A : Rat) - L.dotQ z (ofInt (subInt (addInt a' b') (smulInt 2 q)))) / 2) := by
          have : (fun z => ((A : Rat) - L.dotQ z (ofInt (subInt (addInt a' b') (smulInt 2 q)))) / 2) =
              (fun z => (2 : Rat)⁻¹ * ((A : Rat) - L.dotQ z (ofInt (subInt (addInt a' b') (smulInt 2 q))))) := by
            funext z; rw [Rat.div_def, Rat.mul_comm]
          rw [this]
          exact PolyFun.smul _ (PolyFun.sub (PolyFun.const 1 _) (PolyFun.dot_form L.bilin _))
        exact PolyFun.binom_comp hlin s
      have hvalx : ∀ i : Fin m,
          (binomNat (expVal (Xa.get i) (subInt (addInt a' b') (smulInt 2 q))) s : Rat) = Fx (ofInt (Xa.get i)) := by
        intro i
        let x := Xa.get i
        have hx : x ∈ Xa := List.get_mem Xa i
        have ⟨_, hmod2, _⟩ := hexp_ok x hx _ hv
        have hcast := (hexpVal_cast x hx _ hv).1
        have hA := L.normNat_cast a'
        have hq : ((A : Rat) - L.dotQ (ofInt x) (ofInt (subInt (addInt a' b') (smulInt 2 q)))) / 2 =
            (expVal x (subInt (addInt a' b') (smulInt 2 q)) : Rat) := by
          rw [L.dotQ_ofInt, L.dotI_comm x]
          have h2 : (L.normI a' - L.dotI (subInt (addInt a' b') (smulInt 2 q)) x) =
              2 * ((L.normI a' - L.dotI (subInt (addInt a' b') (smulInt 2 q)) x) / 2) := by omega
          have hnum : (A : Rat) - (L.dotI (subInt (addInt a' b') (smulInt 2 q)) x : Rat) =
              2 * (expVal x (subInt (addInt a' b') (smulInt 2 q)) : Rat) := by
            have hI : ((A : Int) - L.dotI (subInt (addInt a' b') (smulInt 2 q)) x) =
                2 * (expVal x (subInt (addInt a' b') (smulInt 2 q)) : Int) := by omega
            have hQ := congrArg (fun z : Int => (z : Rat)) hI
            rw [Rat.intCast_sub, Rat.intCast_mul] at hQ
            exact hQ
          rw [hnum, Rat.div_def]; grind
        change (binomNat (expVal x (subInt (addInt a' b') (smulInt 2 q))) s : Rat) = Fx (ofInt x)
        simp only [Fx, hq, binomRat_nat]
      have hrew : sumListRat ((List.finRange m).map fun i =>
          ν i * L.ordinarySign a' (Xa.get i) * L.twistedSign ξ (addInt a' b') (subInt (addInt a' b') (smulInt 2 q)) *
          Q (ofInt (subInt (addInt a' b') (smulInt 2 q))) *
          ((-1 : Rat) ^ expVal (Xa.get i) (subInt (addInt a' b') (smulInt 2 q)) *
           (binomNat (expVal (Xa.get i) (subInt (addInt a' b') (smulInt 2 q))) s : Rat))) =
          ((-1 : Rat) ^ (L.dotI q a').natAbs * L.twistedSign ξ (addInt a' b') (subInt (addInt a' b') (smulInt 2 q)) *
           Q (ofInt (subInt (addInt a' b') (smulInt 2 q)))) *
          sumFinRat (fun i : Fin m => ν i * Fx (ofInt (Xa.get i))) := by
        unfold sumFinRat; rw [← sumListRat_map_mul_left]
        apply sumListRat_map_congr; intro i _
        have hs' := hsign_cancel i
        have hv' := hvalx i
        calc
          ν i * L.ordinarySign a' (Xa.get i) * L.twistedSign ξ (addInt a' b') (subInt (addInt a' b') (smulInt 2 q)) *
            Q (ofInt (subInt (addInt a' b') (smulInt 2 q))) *
            ((-1 : Rat) ^ expVal (Xa.get i) (subInt (addInt a' b') (smulInt 2 q)) *
             (binomNat (expVal (Xa.get i) (subInt (addInt a' b') (smulInt 2 q))) s : Rat))
            = (L.ordinarySign a' (Xa.get i) * (-1 : Rat) ^ expVal (Xa.get i) (subInt (addInt a' b') (smulInt 2 q))) *
              L.twistedSign ξ (addInt a' b') (subInt (addInt a' b') (smulInt 2 q)) *
              Q (ofInt (subInt (addInt a' b') (smulInt 2 q))) *
              (ν i * (binomNat (expVal (Xa.get i) (subInt (addInt a' b') (smulInt 2 q))) s : Rat)) := by grind
          _ = _ := by rw [hs', hv']
      rw [hrew, hν_ann s hs Fx hFx_poly]; grind
    -- Step 2g: Compare with degree: `m1 + d ≤ G.deg ≤ A`.
    have hord := RatPoly.ord_one_add_ord_neg_one_le_deg hG_ne hdvd1 hdvd2
    have hG_deg : G.deg ≤ A := by unfold RatPoly.deg; omega
    have hnorm_sum : L.normNat (addInt a' b') = A + L.normNat b' := by
      have h1 := L.normI_add a' b'; rw [horth'] at h1
      have hn1 := L.normNat_cast (addInt a' b'); have hn2 := L.normNat_cast a'; have hn3 := L.normNat_cast b'
      omega
    have htb := L.twistedOrder_le_norm hb' ξ
    have htab := L.twistedOrder_le_norm hw' ξ
    unfold twistedDeficit; omega
  have hpart2 := hpart2_gen a b hw horth
  -- Part 3 (`eq:twofaces`): apply Part 1 & Part 2 to `(a, b)` and `(b, a)`.
  have hcomm : addInt a b = addInt b a := by funext i; simp [addInt]; omega
  have hpart2_ba := hpart2_gen b a (hcomm ▸ hw) (L.dotI_comm a b ▸ horth)
  rw [← hcomm] at hpart2_ba
  have hpart1_b : 2 * L.loss b ≤ L.twistedDeficit ξ b + L.twistDeg ξ b := by
    obtain ⟨P, hP_poly, hP_val⟩ := L.exists_twistDeg_poly hb ξ
    have hle1 : L.twistedOrder ξ b ≤ L.sigma b + L.twistDeg ξ b := by
      obtain ⟨f, hf, hne⟩ := L.exists_twistedOrder_witness hb (SignChar.trivial n)
      apply L.twistedOrder_le_of_nonzero hb ξ (PolyFun.mul hf hP_poly)
      have heq : sumListRat ((L.shortestLifts b).map fun v =>
            L.twistedSign ξ b v * (f (ofInt v) * P (ofInt v))) =
          sumListRat ((L.shortestLifts b).map fun v => L.twistedSign (SignChar.trivial n) b v * f (ofInt v)) := by
        apply sumListRat_map_congr; intro v hv
        rw [hP_val v hv]; simp only [twistedSign, SignChar.trivial]
        have hsq : ((ξ.val (fun i => (b i - v i) / 2) : Rat) * (ξ.val (fun i => (b i - v i) / 2) : Rat)) = 1 := by
          rw [← Rat.intCast_mul, ξ.val_sq]; rfl
        grind
      rw [heq]; exact hne
    have hpb := (L.sigma_parity hb).2
    have htb := L.twistedOrder_le_norm hb ξ
    unfold twistedDeficit; omega
  have hpart3 : L.loss a + L.loss b ≤ L.twistedDeficit ξ (addInt a b) := by
    have h1 := hpart1.2
    omega
  exact ⟨hpart1, hpart2, hpart3⟩

end IntLattice

end FJ.Lattices.LongShadows
