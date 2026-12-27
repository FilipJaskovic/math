import FJ.Lattices.LongShadows.DescentFischer

/-!
# Section 2. Ordered orthogonal partitions

Group all four-part partitions by the two classes of their partial sums.
Changing either shortest representative preserves the partition.
-/

namespace FJ.Lattices.LongShadows

open Classical

namespace IntLattice

variable {n : Nat} (L : IntLattice n)

/-- All ordered 4-tuples `(p, q, d, f)` of pairwise orthogonal lattice vectors with `p + q + d + f ∈ X_w`. -/
noncomputable def quadTuples (w : IntVec n) : List (IntVec n × IntVec n × IntVec n × IntVec n) :=
  let B := L.ballList (L.normNat w)
  (B.flatMap fun p => B.flatMap fun q => B.flatMap fun d => B.map fun f => (p, q, d, f)).filter
    fun t => decide (
      L.dotI t.1 t.2.1 = 0 ∧ L.dotI t.1 t.2.2.1 = 0 ∧ L.dotI t.1 t.2.2.2 = 0 ∧
      L.dotI t.2.1 t.2.2.1 = 0 ∧ L.dotI t.2.1 t.2.2.2 = 0 ∧ L.dotI t.2.2.1 t.2.2.2 = 0 ∧
      addInt (addInt t.1 t.2.1) (addInt t.2.2.1 t.2.2.2) ∈ L.shortestLifts w)

theorem quadTuples_nodup (w : IntVec n) : (L.quadTuples w).Nodup := by
  unfold quadTuples
  apply List.Pairwise.filter
  have hflat : ∀ {α β : Type _} (l1 : List α) (f : α → List β),
      l1.Nodup → (∀ a ∈ l1, (f a).Nodup) →
      (∀ a ∈ l1, ∀ b ∈ l1, a ≠ b → ∀ x ∈ f a, x ∉ f b) →
      (l1.flatMap f).Nodup := by
    intro α β l1 f hnd1 hndf hdisj
    induction l1 with
    | nil => simp
    | cons a l ih =>
      obtain ⟨han, hndl⟩ := List.nodup_cons.mp hnd1
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨hndf a (by simp), ih hndl (fun b hb => hndf b (by simp [hb]))
        (fun b hb c hc hbc => hdisj b (by simp [hb]) c (by simp [hc]) hbc), ?_⟩
      intro x hx y hy heq; subst heq
      obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.mp hy
      exact hdisj a (by simp) b (by simp [hb]) (fun h => han (h ▸ hb)) x hx hxb
  have hB := L.ballList_nodup (L.normNat w)
  apply hflat _ _ hB
  · intro p _
    apply hflat _ _ hB
    · intro q _
      apply hflat _ _ hB
      · intro d _
        exact nodup_map_on hB (fun f₁ _ f₂ _ h => by injection h with _ h'; injection h' with _ h''; injection h'' with _ h''')
      · intro d₁ _ d₂ _ hne t ht1 ht2
        obtain ⟨f₁, _, rfl⟩ := List.mem_map.mp ht1
        obtain ⟨f₂, _, heq⟩ := List.mem_map.mp ht2
        injection heq with _ h'; injection h' with _ h''; injection h'' with hd _
        exact hne hd.symm
    · intro q₁ _ q₂ _ hne t ht1 ht2
      obtain ⟨d₁, _, ht1'⟩ := List.mem_flatMap.mp ht1
      obtain ⟨f₁, _, rfl⟩ := List.mem_map.mp ht1'
      obtain ⟨d₂, _, ht2'⟩ := List.mem_flatMap.mp ht2
      obtain ⟨f₂, _, heq⟩ := List.mem_map.mp ht2'
      injection heq with _ h'; injection h' with hq _
      exact hne hq.symm
  · intro p₁ _ p₂ _ hne t ht1 ht2
    obtain ⟨q₁, _, ht1'⟩ := List.mem_flatMap.mp ht1
    obtain ⟨d₁, _, ht1''⟩ := List.mem_flatMap.mp ht1'
    obtain ⟨f₁, _, rfl⟩ := List.mem_map.mp ht1''
    obtain ⟨q₂, _, ht2'⟩ := List.mem_flatMap.mp ht2
    obtain ⟨d₂, _, ht2''⟩ := List.mem_flatMap.mp ht2'
    obtain ⟨f₂, _, heq⟩ := List.mem_map.mp ht2''
    injection heq with hp _
    exact hne hp.symm

theorem mem_quadTuples {w p q d f : IntVec n} :
    (p, q, d, f) ∈ L.quadTuples w ↔
    L.dotI p q = 0 ∧ L.dotI p d = 0 ∧ L.dotI p f = 0 ∧
    L.dotI q d = 0 ∧ L.dotI q f = 0 ∧ L.dotI d f = 0 ∧
    addInt (addInt p q) (addInt d f) ∈ L.shortestLifts w := by
  unfold quadTuples
  simp only [List.mem_filter, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · intro ⟨h1, h2, h3, h4, h5, h6, hmem⟩
    refine ⟨?_, h1, h2, h3, h4, h5, h6, hmem⟩
    have hnorm := (L.mem_shortestLifts.mp hmem).2
    have hsum : L.normI (addInt (addInt p q) (addInt d f)) =
        L.normI p + L.normI q + L.normI d + L.normI f := by
      rw [L.normI_add, L.normI_add, L.normI_add, L.dotI_add_left, L.dotI_add_right, L.dotI_add_right,
        h1, h2, h3, h4, h5, h6]; omega
    have hp := L.normI_nonneg p; have hq := L.normI_nonneg q
    have hd := L.normI_nonneg d; have hf := L.normI_nonneg f
    have hnw := L.normNat_cast w
    rw [List.mem_flatMap]
    refine ⟨p, L.mem_ballList.mpr (by omega), List.mem_flatMap.mpr ?_⟩
    refine ⟨q, L.mem_ballList.mpr (by omega), List.mem_flatMap.mpr ?_⟩
    refine ⟨d, L.mem_ballList.mpr (by omega), List.mem_map.mpr ?_⟩
    exact ⟨f, L.mem_ballList.mpr (by omega), rfl⟩

/-- Four-part counting function `A_w(U, V, X, Y)`. -/
noncomputable def A4_eval (w : IntVec n) (U V X Y : Rat) : Rat :=
  sumListRat ((L.quadTuples w).map fun t =>
    U ^ (L.normNat t.1) * V ^ (L.normNat t.2.1) * X ^ (L.normNat t.2.2.1) * Y ^ (L.normNat t.2.2.2))

/-- All two-part orthogonal decompositions `(p, q)` of lifts in `X_b` are in bijection with `X_b × X_b`
via `(x, y) ↦ ((x - y)/2, (x + y)/2)`. -/
theorem twoPart_sum_eq_H_eval {b : IntVec n} (U V : Rat) :
    let B := L.ballList (L.normNat b)
    let pairs := (B.flatMap fun p => B.map fun q => (p, q)).filter fun t =>
      decide (L.dotI t.1 t.2 = 0 ∧ addInt t.1 t.2 ∈ L.shortestLifts b)
    sumListRat (pairs.map fun t => U ^ (L.normNat t.1) * V ^ (L.normNat t.2)) = L.H_eval b U V := by
  intro B pairs
  -- Bijection between `pairs` and `(X_b × X_b)`.
  let xys := (L.shortestLifts b).flatMap fun x => (L.shortestLifts b).map fun y => (x, y)
  have hxys_nd : xys.Nodup := by
    have hX := L.shortestLifts_nodup b
    have go : ∀ l : List (IntVec n), l.Nodup →
        (l.flatMap fun x => (L.shortestLifts b).map fun y => (x, y)).Nodup := by
      intro l hl; induction l with
      | nil => simp
      | cons a l ih =>
        obtain ⟨han, hnd⟩ := List.nodup_cons.mp hl
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨nodup_map_on hX (fun y₁ _ y₂ _ h => by injection h), ih hnd, ?_⟩
        intro t ht1 s hs2 heq; subst heq
        obtain ⟨y₁, _, rfl⟩ := List.mem_map.mp ht1
        obtain ⟨a', ha', hs'⟩ := List.mem_flatMap.mp hs2
        obtain ⟨y₂, _, heq'⟩ := List.mem_map.mp hs'
        injection heq' with ha _; exact han (ha ▸ ha')
    exact go (L.shortestLifts b) hX
  have hpairs_nd : pairs.Nodup := by
    apply List.Pairwise.filter
    have hB := L.ballList_nodup (L.normNat b)
    have go : ∀ l : List (IntVec n), l.Nodup → (l.flatMap fun p => B.map fun q => (p, q)).Nodup := by
      intro l hl; induction l with
      | nil => simp
      | cons a l ih =>
        obtain ⟨han, hnd⟩ := List.nodup_cons.mp hl
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨nodup_map_on hB (fun q₁ _ q₂ _ h => by injection h), ih hnd, ?_⟩
        intro t ht1 s hs2 heq; subst heq
        obtain ⟨q₁, _, rfl⟩ := List.mem_map.mp ht1
        obtain ⟨a', ha', hs'⟩ := List.mem_flatMap.mp hs2
        obtain ⟨q₂, _, heq'⟩ := List.mem_map.mp hs'
        injection heq' with ha _; exact han (ha ▸ ha')
    exact go B hB
  -- Flatten `H_eval` into `xys`
  have hflatH : L.H_eval b U V = sumListRat (xys.map fun t => U ^ (L.halfDiffNorm t.1 t.2) * V ^ (L.halfSumNorm t.1 t.2)) := by
    unfold H_eval xys
    have go : ∀ l : List (IntVec n),
        sumListRat (l.map fun x => sumListRat ((L.shortestLifts b).map fun y =>
          U ^ (L.halfDiffNorm x y) * V ^ (L.halfSumNorm x y))) =
        sumListRat ((l.flatMap fun x => (L.shortestLifts b).map fun y => (x, y)).map fun t =>
          U ^ (L.halfDiffNorm t.1 t.2) * V ^ (L.halfSumNorm t.1 t.2)) := by
      intro l; induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, sumListRat_cons, List.flatMap_cons, List.map_append,
          sumListRat_append, ih, List.map_map]; rfl
    exact go (L.shortestLifts b)
  rw [hflatH]
  let fwd : IntVec n × IntVec n → IntVec n × IntVec n := fun t => (addInt t.1 t.2, subInt t.2 t.1)
  let bwd : IntVec n × IntVec n → IntVec n × IntVec n := fun t =>
    (fun i => (t.1 i - t.2 i) / 2, fun i => (t.1 i + t.2 i) / 2)
  apply sumListRat_map_bij pairs xys hpairs_nd hxys_nd fwd bwd
  · intro t ht
    simp only [pairs, List.mem_filter, decide_eq_true_eq] at ht
    obtain ⟨_, horth, hmem⟩ := ht
    obtain ⟨hs, hn⟩ := L.mem_shortestLifts.mp hmem
    simp only [xys, List.mem_flatMap, List.mem_map, fwd]
    refine ⟨addInt t.1 t.2, hmem, subInt t.2 t.1, ?_, rfl⟩
    apply L.mem_shortestLifts.mpr
    refine ⟨SameMod2.trans hs ⟨t.1, by funext i; simp [addInt, subInt, smulInt]; omega⟩, ?_⟩
    rw [L.normI_sub, L.dotI_comm t.2 t.1, horth]
    rw [L.normI_add, horth] at hn; omega
  · intro t ht
    simp only [xys, List.mem_flatMap, List.mem_map] at ht
    obtain ⟨x, hx, y, hy, rfl⟩ := ht
    obtain ⟨⟨px, rfl⟩, hnx⟩ := L.mem_shortestLifts.mp hx
    obtain ⟨⟨py, rfl⟩, hny⟩ := L.mem_shortestLifts.mp hy
    let p := subInt py px
    let q := subInt b (addInt px py)
    have hbwd : bwd (subInt b (smulInt 2 px), subInt b (smulInt 2 py)) = (p, q) := by
      simp only [bwd, p, q]; congr 1
      · funext i; simp [subInt, smulInt]; omega
      · funext i; simp [addInt, subInt, smulInt]; omega
    rw [hbwd]
    have hadd : addInt p q = subInt b (smulInt 2 px) := by
      funext i; simp [p, q, addInt, subInt, smulInt]; omega
    have hsub : subInt q p = subInt b (smulInt 2 py) := by
      funext i; simp [p, q, addInt, subInt, smulInt]; omega
    have horth : L.dotI p q = 0 := by
      have h1 := L.normI_add p q; rw [hadd, hnx] at h1
      have h2 := L.normI_sub q p; rw [hsub, hny, L.dotI_comm q p] at h2
      omega
    have hnp := L.normI_nonneg p; have hnq := L.normI_nonneg q
    have hsum : L.normI p + L.normI q = L.normI b := by
      have h1 := L.normI_add p q; rw [hadd, hnx, horth] at h1; omega
    have hnb := L.normNat_cast b
    simp only [pairs, List.mem_filter, decide_eq_true_eq]
    refine ⟨List.mem_flatMap.mpr ⟨p, L.mem_ballList.mpr (by omega),
      List.mem_map.mpr ⟨q, L.mem_ballList.mpr (by omega), rfl⟩⟩, horth, ?_⟩
    rw [hadd]; exact hx
  · intro t _
    simp only [fwd, bwd]; congr 1
    · funext i; simp [addInt, subInt]; omega
    · funext i; simp [addInt, subInt]; omega
  · intro t ht
    simp only [xys, List.mem_flatMap, List.mem_map] at ht
    obtain ⟨x, hx, y, hy, rfl⟩ := ht
    obtain ⟨⟨px, rfl⟩, _⟩ := L.mem_shortestLifts.mp hx
    obtain ⟨⟨py, rfl⟩, _⟩ := L.mem_shortestLifts.mp hy
    simp only [fwd, bwd]; congr 1
    · funext i; simp [addInt, subInt, smulInt]; omega
    · funext i; simp [subInt, smulInt]; omega
  · intro t _
    simp only [fwd, halfDiffNorm, halfSumNorm, normNat]
    have h1 : subInt (addInt t.1 t.2) (subInt t.2 t.1) = smulInt 2 t.1 := by
      funext i; simp [addInt, subInt, smulInt]; omega
    have h2 : addInt (addInt t.1 t.2) (subInt t.2 t.1) = smulInt 2 t.2 := by
      funext i; simp [addInt, subInt, smulInt]; omega
    rw [h1, h2, L.normI_smul, L.normI_smul]
    have hd1 : (2 * 2 * L.normI t.1) / 4 = L.normI t.1 := by omega
    have hd2 : (2 * 2 * L.normI t.2) / 4 = L.normI t.2 := by omega
    rw [hd1, hd2]

/-- Group `A4_eval` by `SameMod2`-classes of `b = p + q`:
`A_w(U, V, X, Y) = ∑_{(b, f) ∈ classPairs} H_b(U, V) * H_f(X, Y)`. -/
theorem A4_class_decomp {w : IntVec n} (hw : L.IsShortest w) :
    ∃ classPairs : List (IntVec n × IntVec n),
      classPairs.Nodup ∧
      (∀ bf ∈ classPairs, L.dotI bf.1 bf.2 = 0 ∧ addInt bf.1 bf.2 ∈ L.shortestLifts w) ∧
      (∀ (x b : IntVec n), x ∈ L.shortestLifts w → L.IsPart x b →
        ∃ bf ∈ classPairs, SameMod2 bf.1 b ∧ SameMod2 bf.2 (subInt x b)) ∧
      (∀ U V X Y : Rat, L.A4_eval w U V X Y =
        sumListRat (classPairs.map fun bf => L.H_eval bf.1 U V * L.H_eval bf.2 X Y)) := by
  -- Collect all `(b, x - b)` for `x ∈ X_w`, `b ∈ partsOf x`, and deduplicate by `SameMod2 b₁ b₂`.
  let allParts : List (IntVec n × IntVec n) :=
    (L.shortestLifts w).flatMap fun x => (L.partsOf x).map fun b => (b, subInt x b)
  let step : (IntVec n × IntVec n) → List (IntVec n × IntVec n) → List (IntVec n × IntVec n) :=
    fun bf acc => if acc.any (fun bf' => decide (SameMod2 bf'.1 bf.1)) then acc else bf :: acc
  let classPairs := allParts.foldr step []
  have hall_ok : ∀ bf ∈ allParts, L.dotI bf.1 bf.2 = 0 ∧ addInt bf.1 bf.2 ∈ L.shortestLifts w := by
    intro bf hbf
    obtain ⟨x, hx, hbf'⟩ := List.mem_flatMap.mp hbf
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hbf'
    have hbp : L.IsPart x b := L.mem_partsOf.mp hb
    have horth : L.dotI b (subInt x b) = 0 := (L.isPart_iff_orth x b).mp hbp
    have hadd : addInt b (subInt x b) = x := by funext i; simp [addInt, subInt]; omega
    exact ⟨horth, hadd.symm ▸ hx⟩
  -- Properties of `foldr step []`
  have hfold : ∀ l : List (IntVec n × IntVec n),
      (∀ bf ∈ l, L.dotI bf.1 bf.2 = 0 ∧ addInt bf.1 bf.2 ∈ L.shortestLifts w) →
      let res := l.foldr step []
      res.Nodup ∧
      (∀ bf ∈ res, L.dotI bf.1 bf.2 = 0 ∧ addInt bf.1 bf.2 ∈ L.shortestLifts w) ∧
      (∀ (i j : Fin res.length), i ≠ j → ¬SameMod2 (res.get i).1 (res.get j).1) ∧
      (∀ bf ∈ l, ∃ bf' ∈ res, SameMod2 bf'.1 bf.1) := by
    intro l; induction l with
    | nil =>
      intro _; exact ⟨List.nodup_nil, (fun _ h => by cases h), (fun i => Fin.elim0 i), (fun _ h => by cases h)⟩
    | cons a l ih =>
      intro hl
      obtain ⟨hnd, hok, hdisj, hcov⟩ := ih (fun bf hbf => hl bf (by simp [hbf]))
      dsimp only [List.foldr_cons, step]
      by_cases hany : (l.foldr step []).any (fun bf' => decide (SameMod2 bf'.1 a.1)) = true
      · rw [if_pos hany]
        refine ⟨hnd, hok, hdisj, fun bf hbf => ?_⟩
        rcases List.mem_cons.mp hbf with rfl | hbf'
        · obtain ⟨bf', hmem', hdec⟩ := List.any_eq_true.mp hany
          exact ⟨bf', hmem', of_decide_eq_true hdec⟩
        · exact hcov bf hbf'
      · rw [if_neg hany]
        have hno : ∀ bf' ∈ l.foldr step [], ¬SameMod2 bf'.1 a.1 := by
          intro bf' hmem' hs
          exact hany (List.any_eq_true.mpr ⟨bf', hmem', decide_eq_true hs⟩)
        refine ⟨List.nodup_cons.mpr ⟨fun ha => hno a ha (SameMod2.refl _), hnd⟩,
          fun bf hbf => ?_, fun i j => ?_, fun bf hbf => ?_⟩
        · rcases List.mem_cons.mp hbf with rfl | hbf'
          · exact hl bf (by simp)
          · exact hok bf hbf'
        · refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
          · intro h; exact (h rfl).elim
          · intro _ hs; exact hno _ (List.get_mem _ j') (SameMod2.symm hs)
          · intro _ hs; exact hno _ (List.get_mem _ i') hs
          · intro hij; exact hdisj i' j' (fun h => hij (congrArg Fin.succ h))
        · rcases List.mem_cons.mp hbf with rfl | hbf'
          · exact ⟨bf, List.mem_cons_self, SameMod2.refl _⟩
          · obtain ⟨bf', hmem', hs⟩ := hcov bf hbf'
            exact ⟨bf', List.mem_cons_of_mem a hmem', hs⟩
  obtain ⟨hcp_nd, hcp_ok, hcp_disj, hcp_cov⟩ := hfold allParts hall_ok
  refine ⟨classPairs, hcp_nd, hcp_ok, ?_, ?_⟩
  · intro x b hx hbp
    have hmem : (b, subInt x b) ∈ allParts :=
      List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨b, L.mem_partsOf.mpr hbp, rfl⟩⟩
    obtain ⟨bf, hbf, hs1⟩ := hcp_cov (b, subInt x b) hmem
    refine ⟨bf, hbf, hs1, ?_⟩
    have hx1 := (L.mem_shortestLifts.mp (hcp_ok bf hbf).2).1
    have hx2 := (L.mem_shortestLifts.mp hx).1
    have hxx : SameMod2 (addInt bf.1 bf.2) x := SameMod2.trans (SameMod2.symm hx1) hx2
    have hsub1 : bf.2 = subInt (addInt bf.1 bf.2) bf.1 := by funext i; simp [addInt, subInt]; omega
    rw [hsub1]
    have h1' : subInt (addInt bf.1 bf.2) bf.1 = addInt (addInt bf.1 bf.2) (negInt bf.1) := by
      funext i; simp [addInt, subInt, negInt]; omega
    have h2 : subInt x b = addInt x (negInt b) := by funext i; simp [addInt, subInt, negInt]; omega
    rw [h1', h2]
    have hneg_both : SameMod2 (negInt bf.1) (negInt b) :=
      SameMod2.neg (SameMod2.symm (SameMod2.neg (SameMod2.symm hs1)))
    exact SameMod2.add hxx hneg_both
  · -- Prove `A4_eval w U V X Y = ∑_{(b, f) ∈ classPairs} H_b(U, V) * H_f(X, Y)`!
    intro U V X Y
    let B := L.ballList (L.normNat w)
    let pairsOf (c : IntVec n) :=
      ((L.ballList (L.normNat c)).flatMap fun p => (L.ballList (L.normNat c)).map fun q => (p, q)).filter
        fun t => decide (L.dotI t.1 t.2 = 0 ∧ addInt t.1 t.2 ∈ L.shortestLifts c)
    -- Rewrite RHS using `twoPart_sum_eq_H_eval` into a single sum over `classPairs.flatMap (pairsOf b × pairsOf f)`.
    let grouped := classPairs.flatMap fun bf =>
      (pairsOf bf.1).flatMap fun pq => (pairsOf bf.2).map fun df => (pq.1, pq.2, df.1, df.2)
    have hrhs_eq : sumListRat (classPairs.map fun bf => L.H_eval bf.1 U V * L.H_eval bf.2 X Y) =
        sumListRat (grouped.map fun t =>
          U ^ (L.normNat t.1) * V ^ (L.normNat t.2.1) * X ^ (L.normNat t.2.2.1) * Y ^ (L.normNat t.2.2.2)) := by
      have hterm : ∀ bf ∈ classPairs,
          L.H_eval bf.1 U V * L.H_eval bf.2 X Y =
          sumListRat (((pairsOf bf.1).flatMap fun pq => (pairsOf bf.2).map fun df => (pq.1, pq.2, df.1, df.2)).map
            fun t => U ^ (L.normNat t.1) * V ^ (L.normNat t.2.1) * X ^ (L.normNat t.2.2.1) * Y ^ (L.normNat t.2.2.2)) := by
        intro bf hbf
        obtain ⟨horth, hmem⟩ := hcp_ok bf hbf
        have hsh : L.IsShortest (addInt bf.1 bf.2) :=
          IsShortest.of_sameMod2_eq_norm L hw (L.mem_shortestLifts.mp hmem).1 (L.mem_shortestLifts.mp hmem).2
        have hb1 := L.partition_sub_shortest_left hsh horth
        have hb2 := L.partition_sub_shortest_right hsh horth
        rw [← L.twoPart_sum_eq_H_eval U V, ← L.twoPart_sum_eq_H_eval X Y]
        have go : ∀ l1 : List (IntVec n × IntVec n),
            sumListRat (l1.map fun pq => U ^ (L.normNat pq.1) * V ^ (L.normNat pq.2)) *
            sumListRat ((pairsOf bf.2).map fun df => X ^ (L.normNat df.1) * Y ^ (L.normNat df.2)) =
            sumListRat ((l1.flatMap fun pq => (pairsOf bf.2).map fun df => (pq.1, pq.2, df.1, df.2)).map
              fun t => U ^ (L.normNat t.1) * V ^ (L.normNat t.2.1) * X ^ (L.normNat t.2.2.1) * Y ^ (L.normNat t.2.2.2)) := by
          intro l1; induction l1 with
          | nil => simp
          | cons pq l1 ihl =>
            simp only [List.map_cons, sumListRat_cons, List.flatMap_cons, List.map_append,
              sumListRat_append, Rat.add_mul, ihl]
            congr 1
            rw [← sumListRat_map_mul_left, List.map_map]
            apply sumListRat_map_congr; intro df _; simp [Function.comp]; grind
        exact go (pairsOf bf.1)
      rw [sumListRat_map_congr _ hterm]
      unfold grouped
      have go2 : ∀ l : List (IntVec n × IntVec n),
          sumListRat (l.map fun bf => sumListRat (((pairsOf bf.1).flatMap fun pq => (pairsOf bf.2).map fun df => (pq.1, pq.2, df.1, df.2)).map
            fun t => U ^ (L.normNat t.1) * V ^ (L.normNat t.2.1) * X ^ (L.normNat t.2.2.1) * Y ^ (L.normNat t.2.2.2))) =
          sumListRat ((l.flatMap fun bf => (pairsOf bf.1).flatMap fun pq => (pairsOf bf.2).map fun df => (pq.1, pq.2, df.1, df.2)).map
            fun t => U ^ (L.normNat t.1) * V ^ (L.normNat t.2.1) * X ^ (L.normNat t.2.2.1) * Y ^ (L.normNat t.2.2.2)) := by
        intro l; induction l with
        | nil => simp
        | cons bf l ih =>
          simp only [List.map_cons, sumListRat_cons, List.flatMap_cons, List.map_append,
            sumListRat_append, ih]
      exact go2 classPairs
    rw [hrhs_eq]
    unfold A4_eval
    -- Show `grouped` is `Nodup` and has the exact same elements as `quadTuples w`.
    have hpair_nd : ∀ c : IntVec n, (pairsOf c).Nodup := fun c => by
      apply List.Pairwise.filter
      have hBc := L.ballList_nodup (L.normNat c)
      have go : ∀ l : List (IntVec n), l.Nodup → (l.flatMap fun p => (L.ballList (L.normNat c)).map fun q => (p, q)).Nodup := by
        intro l hl; induction l with
        | nil => simp
        | cons a l ih =>
          obtain ⟨han, hnd⟩ := List.nodup_cons.mp hl
          rw [List.flatMap_cons, List.nodup_append]
          refine ⟨nodup_map_on hBc (fun _ _ _ _ h => by injection h), ih hnd, ?_⟩
          intro t ht1 s hs2 heq; subst heq
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht1
          obtain ⟨a', ha', hs'⟩ := List.mem_flatMap.mp hs2
          obtain ⟨_, _, heq'⟩ := List.mem_map.mp hs'
          injection heq' with ha _; exact han (ha ▸ ha')
      exact go _ hBc
    have hmem_pairsOf : ∀ {c p q : IntVec n},
        (p, q) ∈ pairsOf c ↔ L.dotI p q = 0 ∧ addInt p q ∈ L.shortestLifts c := by
      intro c p q; unfold pairsOf
      simp only [List.mem_filter, decide_eq_true_eq]
      constructor
      · exact fun h => h.2
      · intro ⟨horth, hmem⟩
        refine ⟨?_, horth, hmem⟩
        have hn := (L.mem_shortestLifts.mp hmem).2
        rw [L.normI_add, horth] at hn
        have hp := L.normI_nonneg p; have hq := L.normI_nonneg q; have hc := L.normNat_cast c
        exact List.mem_flatMap.mpr ⟨p, L.mem_ballList.mpr (by omega),
          List.mem_map.mpr ⟨q, L.mem_ballList.mpr (by omega), rfl⟩⟩
    have hgrouped_nd : grouped.Nodup := by
      -- Prove via disjointness of `classPairs` mod 2.
      have hflat : ∀ {α β : Type _} (l1 : List α) (f : α → List β),
          l1.Nodup → (∀ a ∈ l1, (f a).Nodup) →
          (∀ a ∈ l1, ∀ b ∈ l1, a ≠ b → ∀ x ∈ f a, x ∉ f b) →
          (l1.flatMap f).Nodup := by
        intro α β l1 f hnd1 hndf hdisj
        induction l1 with
        | nil => simp
        | cons a l ih =>
          obtain ⟨han, hndl⟩ := List.nodup_cons.mp hnd1
          rw [List.flatMap_cons, List.nodup_append]
          refine ⟨hndf a (by simp), ih hndl (fun b hb => hndf b (by simp [hb]))
            (fun b hb c hc hbc => hdisj b (by simp [hb]) c (by simp [hc]) hbc), ?_⟩
          intro x hx y hy heq; subst heq
          obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.mp hy
          exact hdisj a (by simp) b (by simp [hb]) (fun h => han (h ▸ hb)) x hx hxb
      apply hflat classPairs _ hcp_nd
      · intro bf _
        apply hflat (pairsOf bf.1) _ (hpair_nd bf.1)
        · intro pq _
          exact nodup_map_on (hpair_nd bf.2) (fun df₁ _ df₂ _ h => by
            exact congrArg (fun t => t.2.2) h)
        · intro pq₁ _ pq₂ _ hne t ht1 ht2
          obtain ⟨df₁, _, rfl⟩ := List.mem_map.mp ht1
          obtain ⟨df₂, _, heq⟩ := List.mem_map.mp ht2
          injection heq with h1 h'; injection h' with h2 _
          exact hne (Prod.ext h1.symm h2.symm)
      · intro bf₁ hbf1 bf₂ hbf2 hne t ht1 ht2
        obtain ⟨pq₁, hpq1, ht1'⟩ := List.mem_flatMap.mp ht1
        obtain ⟨df₁, _, rfl⟩ := List.mem_map.mp ht1'
        obtain ⟨pq₂, hpq2, ht2'⟩ := List.mem_flatMap.mp ht2
        obtain ⟨df₂, _, heq⟩ := List.mem_map.mp ht2'
        injection heq with h1 h'; injection h' with h2 _
        have hsm1 := (L.mem_shortestLifts.mp (hmem_pairsOf.mp hpq1).2).1
        have hsm2 := (L.mem_shortestLifts.mp (hmem_pairsOf.mp hpq2).2).1
        rw [h1, h2] at hsm2
        have hsame := SameMod2.trans hsm1 (SameMod2.symm hsm2)
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hbf1
        obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hbf2
        exact hcp_disj i j (fun hij => hne (congrArg _ hij)) hsame
    apply sumListRat_map_bij (L.quadTuples w) grouped (L.quadTuples_nodup w) hgrouped_nd id id
    · intro t ht
      rcases t with ⟨p, q, d, f⟩
      obtain ⟨h1, h2, h3, h4, h5, h6, hmem⟩ := L.mem_quadTuples.mp ht
      let x := addInt (addInt p q) (addInt d f)
      let b := addInt p q
      have hbp : L.IsPart x b := by
        apply (L.isPart_iff_orth x b).mpr
        have hsub : subInt x b = addInt d f := by funext i; simp [x, b, addInt, subInt]; omega
        rw [hsub, L.dotI_add_left, L.dotI_add_right, L.dotI_add_right, h2, h3, h4, h5]; omega
      have hsub : subInt x b = addInt d f := by funext i; simp [x, b, addInt, subInt]; omega
      have hmem_all : (b, subInt x b) ∈ allParts :=
        List.mem_flatMap.mpr ⟨x, hmem, List.mem_map.mpr ⟨b, L.mem_partsOf.mpr hbp, rfl⟩⟩
      obtain ⟨bf, hbf, hsb⟩ := hcp_cov (b, subInt x b) hmem_all
      obtain ⟨horth_bf, hmem_bf⟩ := hcp_ok bf hbf
      have hsh_bf : L.IsShortest (addInt bf.1 bf.2) :=
        IsShortest.of_sameMod2_eq_norm L hw (L.mem_shortestLifts.mp hmem_bf).1 (L.mem_shortestLifts.mp hmem_bf).2
      have hsh_x : L.IsShortest x :=
        IsShortest.of_sameMod2_eq_norm L hw (L.mem_shortestLifts.mp hmem).1 (L.mem_shortestLifts.mp hmem).2
      have hb_sh : L.IsShortest b := L.partition_sub_shortest_left (by
        have hxeq : addInt b (subInt x b) = x := by funext i; simp [addInt, subInt]; omega
        rw [hxeq]; exact hsh_x) ((L.isPart_iff_orth x b).mp hbp)
      have hbf1_sh : L.IsShortest bf.1 := L.partition_sub_shortest_left hsh_bf horth_bf
      have hbnorm : L.normI b = L.normI bf.1 := by
        have hle1 := hbf1_sh b hsb
        have hle2 := hb_sh bf.1 (SameMod2.symm hsb)
        omega
      have hsf : SameMod2 bf.2 (addInt d f) := by
        have hx1 := (L.mem_shortestLifts.mp hmem_bf).1
        have hx2 := (L.mem_shortestLifts.mp hmem).1
        have hxx := SameMod2.trans (SameMod2.symm hx1) hx2
        have h1' : bf.2 = addInt (addInt bf.1 bf.2) (negInt bf.1) := by funext i; simp [addInt, negInt]; omega
        have h2' : addInt d f = addInt x (negInt b) := by funext i; simp [x, b, addInt, negInt]; omega
        rw [h1', h2']
        exact SameMod2.add hxx (SameMod2.neg (SameMod2.symm (SameMod2.neg (SameMod2.symm hsb))))
      have hfnorm : L.normI (addInt d f) = L.normI bf.2 := by
        have hxnorm : L.normI x = L.normI w := (L.mem_shortestLifts.mp hmem).2
        have hbfnorm := (L.mem_shortestLifts.mp hmem_bf).2
        have h1' : L.normI x = L.normI b + L.normI (addInt d f) := by
          have hxeq : addInt b (subInt x b) = x := by funext i; simp [addInt, subInt]; omega
          rw [← hxeq, L.normI_add, (L.isPart_iff_orth x b).mp hbp, hsub]; omega
        rw [L.normI_add, horth_bf] at hbfnorm; omega
      exact List.mem_flatMap.mpr ⟨bf, hbf, List.mem_flatMap.mpr
        ⟨(p, q), hmem_pairsOf.mpr ⟨h1, L.mem_shortestLifts.mpr ⟨hsb, hbnorm⟩⟩,
          List.mem_map.mpr ⟨(d, f), hmem_pairsOf.mpr ⟨h6, L.mem_shortestLifts.mpr ⟨hsf, hfnorm⟩⟩, rfl⟩⟩⟩
    · intro t ht
      obtain ⟨bf, hbf, ht1⟩ := List.mem_flatMap.mp ht
      obtain ⟨pq, hpq, ht2⟩ := List.mem_flatMap.mp ht1
      obtain ⟨df, hdf, rfl⟩ := List.mem_map.mp ht2
      obtain ⟨horth_bf, hmem_bf⟩ := hcp_ok bf hbf
      obtain ⟨hpq_o, hpq_m⟩ := hmem_pairsOf.mp hpq
      obtain ⟨hdf_o, hdf_m⟩ := hmem_pairsOf.mp hdf
      have hsh_bf : L.IsShortest (addInt bf.1 bf.2) :=
        IsShortest.of_sameMod2_eq_norm L hw (L.mem_shortestLifts.mp hmem_bf).1 (L.mem_shortestLifts.mp hmem_bf).2
      have ⟨horth_sum, hmem_sum⟩ := L.partition_sub_orth hsh_bf horth_bf hpq_m hdf_m
      have hsub_pq : subInt pq.1 pq.2 ∈ L.shortestLifts bf.1 := by
        obtain ⟨hs, hn⟩ := L.mem_shortestLifts.mp hpq_m
        refine L.mem_shortestLifts.mpr ⟨SameMod2.trans hs ⟨pq.2, by funext i; simp [addInt, subInt, smulInt]; omega⟩, ?_⟩
        rw [L.normI_sub, hpq_o]; rw [L.normI_add, hpq_o] at hn; omega
      have hsub_df : subInt df.1 df.2 ∈ L.shortestLifts bf.2 := by
        obtain ⟨hs, hn⟩ := L.mem_shortestLifts.mp hdf_m
        refine L.mem_shortestLifts.mpr ⟨SameMod2.trans hs ⟨df.2, by funext i; simp [addInt, subInt, smulInt]; omega⟩, ?_⟩
        rw [L.normI_sub, hdf_o]; rw [L.normI_add, hdf_o] at hn; omega
      have ho_pp := (L.partition_sub_orth hsh_bf horth_bf hpq_m hdf_m).1
      have ho_pm := (L.partition_sub_orth hsh_bf horth_bf hpq_m hsub_df).1
      have ho_mp := (L.partition_sub_orth hsh_bf horth_bf hsub_pq hdf_m).1
      have ho_mm := (L.partition_sub_orth hsh_bf horth_bf hsub_pq hsub_df).1
      rw [L.dotI_add_left, L.dotI_add_right, L.dotI_add_right] at ho_pp
      rw [L.dotI_add_left, L.dotI_sub_right, L.dotI_sub_right] at ho_pm
      rw [L.dotI_sub_left, L.dotI_add_right, L.dotI_add_right] at ho_mp
      rw [L.dotI_sub_left, L.dotI_sub_right, L.dotI_sub_right] at ho_mm
      apply L.mem_quadTuples.mpr
      refine ⟨hpq_o, by omega, by omega, by omega, by omega, hdf_o, ?_⟩
      obtain ⟨hs1, hn1⟩ := L.mem_shortestLifts.mp hmem_bf
      obtain ⟨hs2, hn2⟩ := L.mem_shortestLifts.mp hmem_sum
      exact L.mem_shortestLifts.mpr ⟨SameMod2.trans hs1 hs2, hn2.trans hn1⟩
    · intro _ _; rfl
    · intro _ _; rfl
    · intro _ _; rfl

/-- Symmetry of `A4_eval` under permuting its four arguments. -/
theorem A4_eval_perm (w : IntVec n) (U V X Y : Rat) :
    L.A4_eval w U V X Y = L.A4_eval w U X V Y ∧
    L.A4_eval w U V X Y = L.A4_eval w V X U Y ∧
    L.A4_eval w U V X Y = L.A4_eval w U V Y X := by
  have hbij : ∀ (σ τ : (IntVec n × IntVec n × IntVec n × IntVec n) → (IntVec n × IntVec n × IntVec n × IntVec n)),
      (∀ t, t ∈ L.quadTuples w → σ t ∈ L.quadTuples w) →
      (∀ t, t ∈ L.quadTuples w → τ t ∈ L.quadTuples w) →
      (∀ t, τ (σ t) = t) → (∀ t, σ (τ t) = t) →
      ∀ (U' V' X' Y' : Rat),
        (∀ t, U ^ L.normNat t.1 * V ^ L.normNat t.2.1 * X ^ L.normNat t.2.2.1 * Y ^ L.normNat t.2.2.2 =
              U' ^ L.normNat (σ t).1 * V' ^ L.normNat (σ t).2.1 * X' ^ L.normNat (σ t).2.2.1 * Y' ^ L.normNat (σ t).2.2.2) →
        L.A4_eval w U V X Y = L.A4_eval w U' V' X' Y' := by
    intro σ τ hσ hτ hlr hrl U' V' X' Y' heq
    unfold A4_eval
    exact sumListRat_map_bij (L.quadTuples w) (L.quadTuples w)
      (L.quadTuples_nodup w) (L.quadTuples_nodup w) σ τ hσ hτ (fun t _ => hlr t) (fun t _ => hrl t)
      _ _ (fun t _ => heq t)
  refine ⟨?_, ?_, ?_⟩
  · apply hbij (fun t => (t.1, t.2.2.1, t.2.1, t.2.2.2)) (fun t => (t.1, t.2.2.1, t.2.1, t.2.2.2))
    · intro t ht; obtain ⟨h1, h2, h3, h4, h5, h6, hm⟩ := L.mem_quadTuples.mp ht
      have heq : addInt (addInt t.1 t.2.2.1) (addInt t.2.1 t.2.2.2) = addInt (addInt t.1 t.2.1) (addInt t.2.2.1 t.2.2.2) := by
        funext i; simp [addInt]; omega
      exact L.mem_quadTuples.mpr ⟨h2, h1, h3, L.dotI_comm t.2.1 t.2.2.1 ▸ h4, h6, h5, heq.symm ▸ hm⟩
    · intro t ht; obtain ⟨h1, h2, h3, h4, h5, h6, hm⟩ := L.mem_quadTuples.mp ht
      have heq : addInt (addInt t.1 t.2.2.1) (addInt t.2.1 t.2.2.2) = addInt (addInt t.1 t.2.1) (addInt t.2.2.1 t.2.2.2) := by
        funext i; simp [addInt]; omega
      exact L.mem_quadTuples.mpr ⟨h2, h1, h3, L.dotI_comm t.2.1 t.2.2.1 ▸ h4, h6, h5, heq.symm ▸ hm⟩
    · intro t; rfl
    · intro t; rfl
    · intro t; grind
  · apply hbij (fun t => (t.2.1, t.2.2.1, t.1, t.2.2.2)) (fun t => (t.2.2.1, t.1, t.2.1, t.2.2.2))
    · intro t ht; obtain ⟨h1, h2, h3, h4, h5, h6, hm⟩ := L.mem_quadTuples.mp ht
      have heq : addInt (addInt t.2.1 t.2.2.1) (addInt t.1 t.2.2.2) = addInt (addInt t.1 t.2.1) (addInt t.2.2.1 t.2.2.2) := by
        funext i; simp [addInt]; omega
      exact L.mem_quadTuples.mpr ⟨h4, L.dotI_comm _ _ ▸ h1, h5, L.dotI_comm _ _ ▸ h2, h6, h3, heq.symm ▸ hm⟩
    · intro t ht; obtain ⟨h1, h2, h3, h4, h5, h6, hm⟩ := L.mem_quadTuples.mp ht
      have heq : addInt (addInt t.2.2.1 t.1) (addInt t.2.1 t.2.2.2) = addInt (addInt t.1 t.2.1) (addInt t.2.2.1 t.2.2.2) := by
        funext i; simp [addInt]; omega
      exact L.mem_quadTuples.mpr ⟨L.dotI_comm _ _ ▸ h2, L.dotI_comm _ _ ▸ h4, h6, h1, h3, h5, heq.symm ▸ hm⟩
    · intro t; rfl
    · intro t; rfl
    · intro t; grind
  · apply hbij (fun t => (t.1, t.2.1, t.2.2.2, t.2.2.1)) (fun t => (t.1, t.2.1, t.2.2.2, t.2.2.1))
    · intro t ht; obtain ⟨h1, h2, h3, h4, h5, h6, hm⟩ := L.mem_quadTuples.mp ht
      have heq : addInt (addInt t.1 t.2.1) (addInt t.2.2.2 t.2.2.1) = addInt (addInt t.1 t.2.1) (addInt t.2.2.1 t.2.2.2) := by
        funext i; simp [addInt]; omega
      exact L.mem_quadTuples.mpr ⟨h1, h3, h2, h5, h4, L.dotI_comm _ _ ▸ h6, heq.symm ▸ hm⟩
    · intro t ht; obtain ⟨h1, h2, h3, h4, h5, h6, hm⟩ := L.mem_quadTuples.mp ht
      have heq : addInt (addInt t.1 t.2.1) (addInt t.2.2.2 t.2.2.1) = addInt (addInt t.1 t.2.1) (addInt t.2.2.1 t.2.2.2) := by
        funext i; simp [addInt]; omega
      exact L.mem_quadTuples.mpr ⟨h1, h3, h2, h5, h4, L.dotI_comm _ _ ▸ h6, heq.symm ▸ hm⟩
    · intro t; rfl
    · intro t; rfl
    · intro t; grind

/-- Two shortest lifts in the same mod-2 class have the same `sigma` and `loss`. -/
theorem sigma_eq_of_mem_shortestLifts {u v : IntVec n} (hu : L.IsShortest u)
    (hv : v ∈ L.shortestLifts u) : L.sigma v = L.sigma u := by
  have hsm := (L.mem_shortestLifts.mp hv).1
  have hnm := (L.mem_shortestLifts.mp hv).2
  have hv_sh : L.IsShortest v := IsShortest.of_sameMod2_eq_norm L hu hsm hnm
  have hXeq : ∀ z, z ∈ L.shortestLifts v ↔ z ∈ L.shortestLifts u := fun z => by
    simp only [L.mem_shortestLifts]
    exact ⟨fun ⟨h1, h2⟩ => ⟨SameMod2.trans hsm h1, h2.trans hnm⟩,
           fun ⟨h1, h2⟩ => ⟨SameMod2.trans (SameMod2.symm hsm) h1, h2.trans hnm.symm⟩⟩
  have hsign_rel : ∀ z ∈ L.shortestLifts u, L.ordinarySign v z = L.ordinarySign u v * L.ordinarySign u z := by
    intro z hz; have := (L.halfDiff_add_halfSum hv hz).2.2
    unfold halfDiffNorm at this; unfold ordinarySign at this ⊢; exact this
  have hnz : L.ordinarySign u v ≠ 0 := by
    unfold ordinarySign
    have go : ∀ t : Nat, (-1 : Rat) ^ t ≠ 0 := fun t => by
      induction t with | zero => decide | succ t ih => rw [Rat.pow_succ]; grind
    exact go _
  have h1 : L.sigma v ≤ L.sigma u := by
    obtain ⟨f, hf, hne⟩ := L.exists_twistedOrder_witness hu (SignChar.trivial n)
    apply L.twistedOrder_le_of_nonzero hv_sh (SignChar.trivial n) hf
    have hbij := sumListRat_map_bij (L.shortestLifts v) (L.shortestLifts u)
      (L.shortestLifts_nodup _) (L.shortestLifts_nodup _) id id
      (fun z hz => (hXeq z).mp hz) (fun z hz => (hXeq z).mpr hz) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun z => L.twistedSign (SignChar.trivial n) v z * f (ofInt z))
      (fun z => L.ordinarySign u v * (L.twistedSign (SignChar.trivial n) u z * f (ofInt z)))
      (fun z hz => by simp only [twistedSign, SignChar.trivial, id]; rw [hsign_rel z ((hXeq z).mp hz)]; grind)
    rw [hbij, sumListRat_map_mul_left]
    intro h0; apply hne
    have := congrArg ((L.ordinarySign u v)⁻¹ * ·) h0
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hnz, Rat.one_mul, Rat.mul_zero] at this; exact this
  have h2 : L.sigma u ≤ L.sigma v := by
    obtain ⟨f, hf, hne⟩ := L.exists_twistedOrder_witness hv_sh (SignChar.trivial n)
    apply L.twistedOrder_le_of_nonzero hu (SignChar.trivial n) hf
    have hbij := sumListRat_map_bij (L.shortestLifts v) (L.shortestLifts u)
      (L.shortestLifts_nodup _) (L.shortestLifts_nodup _) id id
      (fun z hz => (hXeq z).mp hz) (fun z hz => (hXeq z).mpr hz) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun z => L.twistedSign (SignChar.trivial n) v z * f (ofInt z))
      (fun z => L.ordinarySign u v * (L.twistedSign (SignChar.trivial n) u z * f (ofInt z)))
      (fun z hz => by simp only [twistedSign, SignChar.trivial, id]; rw [hsign_rel z ((hXeq z).mp hz)]; grind)
    rw [hbij, sumListRat_map_mul_left] at hne
    intro h0; rw [h0] at hne; exact hne (by grind)
  omega

theorem loss_eq_of_mem_shortestLifts {u v : IntVec n} (hu : L.IsShortest u)
    (hv : v ∈ L.shortestLifts u) : L.loss v = L.loss u := by
  have hnm := (L.mem_shortestLifts.mp hv).2
  have hsig := L.sigma_eq_of_mem_shortestLifts hu hv
  unfold loss normNat; rw [hnm, hsig]

end IntLattice

end FJ.Lattices.LongShadows
