import FJ.Lattices.LongShadows.SupportBits

/-!
# The constant term as a sum over two binary cubes

For a fixed ternary difference, every zero coordinate admits two binary pairs
and every nonzero coordinate exactly one. The sign of the difference is the
product of the two binary signs. These identities place the constant term in
the form used by the character argument.
-/

namespace FJ.Lattices.LongShadows.IntLattice

open Classical

variable {m : Nat}

private def ternarySum (f : IntVec m → Rat) : Rat :=
  sumListRat ((intBox m 1).map fun h => (2 : Rat) ^ (m - ternarySupport h) * f h)

private def binaryPairSum (f : IntVec m → Rat) : Rat :=
  sumListRat ((allBools m).map fun x =>
    sumListRat ((allBools m).map fun y => f (subInt (bitVec x) (bitVec y))))

private theorem multiplicity_cons (s : Int) (h : IntVec m) :
    (2 : Rat) ^ (m + 1 - ternarySupport (Fin.cases (motive := fun _ => Int) s h)) =
    (if s = 0 then (2 : Rat) else 1) * (2 : Rat) ^ (m - ternarySupport h) := by
  have he : ternarySupport (Fin.cases (motive := fun _ => Int) s h) =
      if s = 0 then ternarySupport h else ternarySupport h + 1 := by
    unfold ternarySupport
    rw [List.finRange_succ, List.filter_cons]
    by_cases hs : s = 0 <;> simp [hs, List.filter_map, Function.comp_def]
  rw [he]
  split
  · have := ternarySupport_le h
    rw [show m + 1 - ternarySupport h = m - ternarySupport h + 1 by omega, Rat.pow_succ,
        Rat.mul_comm]
  · rw [show m + 1 - (ternarySupport h + 1) = m - ternarySupport h by omega, Rat.one_mul]

private theorem ternarySum_succ (f : IntVec (m + 1) → Rat) :
    ternarySum f =
      ternarySum (fun h => f (Fin.cases (-1) h)) +
      (2 * ternarySum (fun h => f (Fin.cases 0 h)) +
       ternarySum (fun h => f (Fin.cases 1 h))) := by
  unfold ternarySum
  rw [intBox, show intRangeSym 1 = [-1, 0, 1] by decide]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append,
    sumListRat_append, List.map_map, Function.comp_def, multiplicity_cons]
  simp [Rat.mul_assoc, sumListRat_map_mul_left]

private theorem bitDiff_cons (a b : Bool) (x y : Fin m → Bool) :
    subInt (bitVec (Fin.cases a x)) (bitVec (Fin.cases b y)) =
    Fin.cases (motive := fun _ => Int) ((if a then 1 else 0) - (if b then 1 else 0))
      (subInt (bitVec x) (bitVec y)) := by
  funext i
  refine Fin.cases ?_ (fun _ => ?_) i <;> rfl

private theorem binaryPairSum_succ (f : IntVec (m + 1) → Rat) :
    binaryPairSum f =
      binaryPairSum (fun h => f (Fin.cases (-1) h)) +
      (2 * binaryPairSum (fun h => f (Fin.cases 0 h)) +
       binaryPairSum (fun h => f (Fin.cases 1 h))) := by
  unfold binaryPairSum
  simp only [allBools, List.map_append, sumListRat_append, List.map_map, Function.comp_def,
    sumListRat_map_add, bitDiff_cons]
  simp only [Bool.false_eq_true, if_false, if_true, Int.sub_self, Int.zero_sub, Int.sub_zero]
  grind

/-- Count a ternary difference by its binary representatives. -/
theorem sum_ternary_eq_binary_pairs (f : IntVec m → Rat) :
    sumListRat ((intBox m 1).map fun h => (2 : Rat) ^ (m - ternarySupport h) * f h) =
    sumListRat ((allBools m).map fun x =>
      sumListRat ((allBools m).map fun y => f (subInt (bitVec x) (bitVec y)))) := by
  change ternarySum f = binaryPairSum f
  induction m with
  | zero =>
    have hzero : ∀ v : IntVec 0, v = zeroInt 0 := fun _ => funext fun i => Fin.elim0 i
    simp only [ternarySum, binaryPairSum, intBox, allBools, List.map_cons, List.map_nil,
      sumListRat_cons, sumListRat_nil, Nat.zero_sub, Rat.pow_zero, Rat.one_mul, Rat.add_zero]
    exact congrArg f (hzero _).symm
  | succ m ih => rw [ternarySum_succ, binaryPairSum_succ, ih, ih, ih]

theorem bitSign_product (J x y : Fin m → Bool) :
    (-1 : Rat) ^ ((List.finRange m).filter
      fun i => J i && subInt (bitVec x) (bitVec y) i != 0).length =
    (bitSign J x : Rat) * (bitSign J y : Rat) := by
  simp only [bitSign, Rat.intCast_pow, Rat.intCast_neg, Rat.intCast_one, subInt, bitVec]
  generalize List.finRange m = I
  induction I with
  | nil => simp
  | cons i I ih =>
    cases hJ : J i <;> cases hx : x i <;> cases hy : y i <;>
      simp [hJ, hx, hy, Rat.pow_succ, ih] <;> grind

/-- The ternary relation sum, with the multiplicities and signs of the constant term,
equals the signed sum over pairs in the same relation class. -/
theorem LeadingList.cube_sum_eq {n : Nat} {L : IntLattice n} {a b w : IntVec n}
    (T : L.LeadingList a b w m) (ξ : SignChar n) (J : Fin m → Bool)
    (R : List (IntVec m)) (hR : R.Nodup) (hRmem : ∀ h, h ∈ R ↔ T.H h ∧ IsTernary h) :
    sumListRat (R.map fun h =>
      (2 : Rat) ^ (m - ternarySupport h) * (ξ.val (T.lift h) : Rat) *
        (-1 : Rat) ^ ((List.finRange m).filter fun i => J i && h i != 0).length) =
    ((sumListInt ((allBools m).map fun x => sumListInt ((allBools m).map fun y =>
      if T.H (subInt (bitVec x) (bitVec y)) then
        bitSign J x * bitSign J y * ξ.val (T.lift (subInt (bitVec x) (bitVec y)))
      else 0))) : Rat) := by
  let f (h : IntVec m) := if T.H h then
      (ξ.val (T.lift h) : Rat) * (-1 : Rat) ^ ((List.finRange m).filter fun i => J i && h i != 0).length
    else 0
  have hp : R.Perm ((intBox m 1).filter (fun h => decide (T.H h))) := by
    apply (List.perm_ext_iff_of_nodup hR ((intBox_nodup _ _).filter _)).mpr
    intro h
    rw [hRmem, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun ⟨hh, ht⟩ => ⟨ht.mem_box, hh⟩,
      fun ⟨hm, hh⟩ => ⟨hh, isTernary_of_mem_box hm⟩⟩
  apply Eq.trans _ ((sum_ternary_eq_binary_pairs f).trans _)
  · rw [sumListRat_perm (hp.map _)]
    generalize intBox m 1 = I
    induction I with
    | nil => rfl
    | cons h I ih =>
      rw [List.filter_cons, List.map_cons, sumListRat_cons, ← ih]
      by_cases hh : T.H h <;> simp [f, hh, Rat.mul_assoc, Rat.zero_add]
  · simp only [sumListInt_cast_rat, List.map_map, Function.comp_def]
    apply sumListRat_map_congr
    intro x _
    apply sumListRat_map_congr
    intro y _
    unfold f
    split
    · rw [bitSign_product, Rat.intCast_mul, Rat.intCast_mul, Rat.mul_comm]
    · exact Rat.intCast_zero.symm

end FJ.Lattices.LongShadows.IntLattice
