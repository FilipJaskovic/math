import FJ.Lattices.LongShadows.SplitTransport

/-!
# Additivity of the ordinary signed order

The shortest lifts of an orthogonal sum are a product, with product
sign. The product of two first nonvanishing tests gives the upper
bound. For the lower bound expand each directional power by the
binomial theorem. Every term has one exponent below the corresponding
order, so polarization gives vanishing in all lower degrees.
-/

namespace FJ.Lattices.LongShadows.IntLattice

open Transfer

variable {n m k d : Nat} {L : IntLattice n} {M : IntLattice m}
  {w x : IntVec n} {v y : IntVec m}

private theorem sub_two_join (w x : IntVec n) (v y : IntVec m) :
    subInt (joinVec w v) (smulInt 2 (joinVec x y)) =
      joinVec (subInt w (smulInt 2 x)) (subInt v (smulInt 2 y)) := by
  apply join_ext
  · change subInt (left (join w v)) (smulInt 2 (left (join x y))) = _
    rw [left_join, left_join, left_join]
  · change subInt (right (join w v)) (smulInt 2 (right (join x y))) = _
    rw [right_join, right_join, right_join]

theorem sameMod2_join :
    SameMod2 (joinVec w v) (joinVec x y) ↔ SameMod2 w x ∧ SameMod2 v y := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨a, b, rfl⟩ := split_join p
    rw [sub_two_join] at hp
    have hl := congrArg left hp
    have hr := congrArg right hp
    rw [left_join, left_join] at hl
    rw [right_join, right_join] at hr
    exact ⟨⟨a, hl⟩, ⟨b, hr⟩⟩
  · rintro ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    exact ⟨joinVec a b, (sub_two_join _ _ _ _).symm⟩

theorem IsShortest.join (hw : L.IsShortest w) (hv : M.IsShortest v) :
    (L.orthSum M).IsShortest (joinVec w v) := by
  intro z hz
  obtain ⟨a, b, rfl⟩ := split_join z
  obtain ⟨ha, hb⟩ := sameMod2_join.mp hz
  rw [normI_join, normI_join]
  exact Int.add_le_add (hw a ha) (hv b hb)

theorem NoUnitPart.join (hw : L.IsShortest w) (hv : M.IsShortest v)
    (hu : L.NoUnitPart w) (ht : M.NoUnitPart v) :
    (L.orthSum M).NoUnitPart (joinVec w v) := by
  intro z hz hn
  obtain ⟨a, b, rfl⟩ := split_join z
  rw [IsPart, dotI_join, normI_join] at hz
  rw [normI_join] at hn
  have ha := (L.isShortest_iff_parts w).mp hw a
  have hb := (M.isShortest_iff_parts v).mp hv b
  have := hu a (by unfold IsPart; omega)
  have := ht b (by unfold IsPart; omega)
  have := L.normI_nonneg a
  have := M.normI_nonneg b
  omega

theorem isShortest_zeroInt (L : IntLattice n) : L.IsShortest (zeroInt n) := by
  intro z _
  rw [normI_zeroInt]; exact L.normI_nonneg z

theorem noUnitPart_zeroInt (L : IntLattice n) : L.NoUnitPart (zeroInt n) := by
  intro p hp
  rw [IsPart, L.dotI_zero_left] at hp
  omega

theorem sigma_zeroInt (L : IntLattice n) : L.sigma (zeroInt n) = 0 := by
  have h := L.twistedOrder_le_norm L.isShortest_zeroInt (SignChar.trivial n)
  rw [normNat_zeroInt] at h
  exact Nat.eq_zero_of_le_zero h

theorem IsShortest.powVec (hw : L.IsShortest w) (k : Nat) :
    (L.orthPow k).IsShortest (powVec w k) := by
  induction k with
  | zero => exact isShortest_zeroInt (stdLattice 0)
  | succ k ih => exact ih.join hw

theorem mem_shortestLifts_join (hw : L.IsShortest w) (hv : M.IsShortest v) :
    joinVec x y ∈ (L.orthSum M).shortestLifts (joinVec w v) ↔
      x ∈ L.shortestLifts w ∧ y ∈ M.shortestLifts v := by
  rw [mem_shortestLifts, sameMod2_join, normI_join, normI_join,
    mem_shortestLifts, mem_shortestLifts]
  constructor
  · rintro ⟨⟨hx, hy⟩, he⟩
    have := hw _ hx
    have := hv _ hy
    exact ⟨⟨hx, by omega⟩, ⟨hy, by omega⟩⟩
  · rintro ⟨⟨hx, ha⟩, ⟨hy, hb⟩⟩
    exact ⟨⟨hx, hy⟩, by rw [ha, hb]⟩

theorem ordinarySign_join (L : IntLattice n) (M : IntLattice m)
    (hx : SameMod2 w x) (hy : SameMod2 v y) :
    (L.orthSum M).ordinarySign (joinVec w v) (joinVec x y) =
      L.ordinarySign w x * M.ordinarySign v y := by
  obtain ⟨p, rfl⟩ := hx
  obtain ⟨q, rfl⟩ := hy
  rw [← sub_two_join, ordinarySign_part, ordinarySign_part, ordinarySign_part,
    normNat_join, rat_pow_add_exp]

private theorem join_nodup {xs : List (IntVec n)} {ys : List (IntVec m)}
    (hx : xs.Nodup) (hy : ys.Nodup) :
    (xs.flatMap fun x => ys.map (joinVec x)).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    apply nodup_map_on hy
    intro x _ y _ he
    have h := congrArg right he
    rw [right_join, right_join] at h
    exact h
  · apply List.Pairwise.imp _ hx
    intro a b hab x hx y hy he
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
    have h := congrArg left he
    rw [left_join, left_join] at h
    exact hab h

theorem shortestLifts_join_perm (hw : L.IsShortest w) (hv : M.IsShortest v) :
    ((L.orthSum M).shortestLifts (joinVec w v)).Perm
      ((L.shortestLifts w).flatMap fun x => (M.shortestLifts v).map (joinVec x)) := by
  apply (List.perm_ext_iff_of_nodup (shortestLifts_nodup _ _)
    (join_nodup (shortestLifts_nodup _ _) (shortestLifts_nodup _ _))).mpr
  intro z
  constructor
  · intro hz
    obtain ⟨a, b, rfl⟩ := split_join z
    obtain ⟨ha, hb⟩ := (mem_shortestLifts_join hw hv).mp hz
    exact List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩
  · intro hz
    obtain ⟨a, ha, hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz
    exact (mem_shortestLifts_join hw hv).mpr ⟨ha, hb⟩

private theorem sum_join (xs : List (IntVec n)) (ys : List (IntVec m))
    (F : IntVec (n+m) → Rat) :
    sumListRat ((xs.flatMap fun x => ys.map (joinVec x)).map F) =
      sumListRat (xs.map fun x => sumListRat (ys.map fun y => F (joinVec x y))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.map_append, sumListRat_append, ih, List.map_map]
    rfl

theorem signedEval_mul (hw : L.IsShortest w) (hv : M.IsShortest v)
    (F : RatVec n → Rat) (G : RatVec m → Rat) :
    (L.orthSum M).signedEval (joinVec w v) (fun z => F (left z) * G (right z)) =
      L.signedEval w F * M.signedEval v G := by
  unfold signedEval
  rw [sumListRat_perm ((shortestLifts_join_perm hw hv).map _), sum_join,
    ← sumListRat_map_mul_right]
  apply sumListRat_map_congr
  intro a ha
  rw [← sumListRat_map_mul_left]
  apply sumListRat_map_congr
  intro b hb
  have hs := ordinarySign_join L M (L.mem_shortestLifts.mp ha).1 (M.mem_shortestLifts.mp hb).1
  simp only [hs, ofInt_join, joinVec, left_join, right_join]
  grind

theorem signedEval_finSum (L : IntLattice n) (w : IntVec n)
    (F : Fin k → RatVec n → Rat) :
    L.signedEval w (fun x => sumFinRat fun j => F j x) =
      sumFinRat fun j => L.signedEval w (F j) := by
  simp only [signedEval, sumFinRat, ← sumListRat_map_mul_left]
  exact sumListRat_map_swap _ _ (fun x j => L.ordinarySign w x * F j (ofInt x))

private theorem directional_poly (L : IntLattice n) (z : RatVec n) (d : Nat) :
    PolyFun n d (fun x => L.dotQ x z ^ d) := by
  have hp := PolyFun.pow (PolyFun.dot_form L.bilin z) d
  rw [Nat.mul_one] at hp
  exact hp

private theorem le_sigma_join (hw : L.IsShortest w) (hv : M.IsShortest v) :
    L.sigma w + M.sigma v ≤ (L.orthSum M).sigma (joinVec w v) := by
  apply le_sigma_of_directional (hw.join hv)
  intro d hd z
  let F : Fin (d+1) → RatVec n → Rat :=
    fun i a => (binomNat d i.val : Rat) * L.dotQ a (left z) ^ i.val
  let G : Fin (d+1) → RatVec m → Rat :=
    fun i b => M.dotQ b (right z) ^ (d - i.val)
  have he : (fun x => (L.orthSum M).dotQ x z ^ d) =
      (fun x => sumFinRat fun i => F i (left x) * G i (right x)) := by
    funext x
    rw [dotQ_orthSum, rat_pow_add]
  rw [he, signedEval_finSum _ _ (fun i x => F i (left x) * G i (right x))]
  apply sumFinRat_zero
  intro i
  rw [signedEval_mul hw hv]
  by_cases hi : i.val < L.sigma w
  · have hp : PolyFun n i.val (F i) :=
      PolyFun.smul _ (directional_poly L (left z) i.val)
    rw [signedEval_zero hw hi hp, Rat.zero_mul]
  · have hp : PolyFun m (d - i.val) (G i) := directional_poly M (right z) _
    rw [signedEval_zero hv (by omega) hp, Rat.mul_zero]

private theorem reindex_poly (e : Fin n → Fin k) {F : RatVec n → Rat} (h : PolyFun n d F) :
    PolyFun k d (fun x => F (fun i => x (e i))) := by
  induction h with
  | const d c => exact PolyFun.const d c
  | coord d hd i => exact PolyFun.coord d hd (e i)
  | add _ _ h₁ h₂ => exact PolyFun.add h₁ h₂
  | smul c _ h => exact PolyFun.smul c h
  | mul _ _ h₁ h₂ => exact PolyFun.mul h₁ h₂
  | mono h _ ih => exact PolyFun.mono h ih

theorem sigma_join (hw : L.IsShortest w) (hv : M.IsShortest v) :
    (L.orthSum M).sigma (joinVec w v) = L.sigma w + M.sigma v := by
  apply Nat.le_antisymm _ (le_sigma_join hw hv)
  obtain ⟨F, hF, hn⟩ := signedEval_witness hw
  obtain ⟨G, hG, hm⟩ := signedEval_witness hv
  have hp : PolyFun (n + m) (L.sigma w + M.sigma v)
      (fun x => F (left x) * G (right x)) :=
    PolyFun.mul (reindex_poly (Fin.castAdd m) hF) (reindex_poly (Fin.natAdd n) hG)
  apply sigma_le_of_signedEval (hw.join hv) hp
  rw [signedEval_mul hw hv]
  exact fun h => (Rat.mul_eq_zero.mp h).elim hn hm

theorem sigma_powVec (hw : L.IsShortest w) (k : Nat) :
    (L.orthPow k).sigma (powVec w k) = L.sigma w * k := by
  induction k with
  | zero => exact sigma_zeroInt (stdLattice 0)
  | succ k ih =>
    rw [orthPow, powVec, sigma_join (hw.powVec k) hw, ih, Nat.mul_succ]

end FJ.Lattices.LongShadows.IntLattice
