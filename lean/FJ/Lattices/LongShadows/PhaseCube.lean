import FJ.Lattices.LongShadows.PhaseSquare
import FJ.Lattices.LongShadows.SupportBits

/-!
# Evaluation on the binary cube

Choose a minus sign exactly at the coordinates where the character
is nontrivial. Each factor in the product over coordinates is then
either two or one minus a nontrivial root.
-/
namespace FJ.Lattices.LongShadows.Phase

open IntLattice

variable {N m : Nat} (F : RootField N)

def signed (s : Int) (a : F.Carrier) := if s = 1 then a else F.neg a

theorem neg_neg (a : F.Carrier) : F.neg (F.neg a) = a := by
  calc
    _ = F.add (F.add a (F.neg a)) (F.neg (F.neg a)) := by rw [F.add_neg, F.zero_add]
    _ = a := by rw [F.add_assoc, F.add_neg, F.add_zero]

private theorem factor (a : F.Carrier) (b : Bool) (hb : b = true ↔ a ≠ F.one) :
    F.add F.one (if b then F.neg a else a) ≠ F.zero := by
  cases b with
  | false =>
    have he : a = F.one := Classical.byContradiction fun h => Bool.false_ne_true (hb.mpr h)
    rw [he]
    exact F.two_ne_zero
  | true =>
    intro h
    apply (hb.mp rfl)
    change F.add F.one (F.neg a) = F.zero at h
    have := congrArg (fun x => F.add x a) h
    rw [F.add_assoc, F.add_comm (F.neg a) a, F.add_neg, F.add_zero, F.zero_add] at this
    exact this.symm

theorem bit_pm (J x : Fin m → Bool) : bitSign J x = 1 ∨ bitSign J x = -1 := by
  unfold bitSign
  generalize ((List.finRange m).filter fun i => J i && x i).length = k
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih => rw [Int.pow_succ]; omega

private theorem signed_mul {s : Int} (hs : s = 1 ∨ s = -1) (b : Bool) (z a : F.Carrier) :
    signed F (if b then -s else s) (F.mul z a) =
      F.mul (if b then F.neg z else z) (signed F s a) := by
  have hm (x y : F.Carrier) : F.mul x (F.neg y) = F.neg (F.mul x y) := by
    rw [F.mul_comm, F.neg_mul, F.mul_comm]
  cases b <;> rcases hs with rfl | rfl <;> simp [signed, F.neg_mul, hm, neg_neg]

private def pad (v : IntVec m) : IntVec (m+1) := Fin.cases 0 v

private theorem pad_add (x y : IntVec m) :
    pad (addInt x y) = addInt (pad x) (pad y) := by
  funext i
  refine Fin.cases ?_ (fun _ => ?_) i <;> rfl

private theorem pad_unit (i : Fin m) : pad (unitInt i) = unitInt i.succ := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j <;> simp [pad, unitInt, Ne.symm (Fin.succ_ne_zero i)]

private theorem pad_false (x : Fin m → Bool) : bitVec (Fin.cases false x) = pad (bitVec x) := by
  funext i
  refine Fin.cases ?_ (fun _ => ?_) i <;> rfl

private theorem pad_true (x : Fin m → Bool) :
    bitVec (Fin.cases true x) = addInt (unitInt 0) (pad (bitVec x)) := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i <;> simp [bitVec, pad, unitInt, addInt, Fin.succ_ne_zero]
  rfl

private theorem bitSign_cons (J : Fin (m+1) → Bool) (b : Bool) (x : Fin m → Bool) :
    bitSign J (Fin.cases b x) =
      if J 0 && b then -bitSign (J ∘ Fin.succ) x else bitSign (J ∘ Fin.succ) x := by
  unfold bitSign
  rw [List.finRange_succ, List.filter_cons]
  cases b <;> cases J 0 <;> simp [List.filter_map, Function.comp_def, Int.pow_succ]

/-- Product expansion of a character on the binary cube, in nonvanishing form. -/
theorem cube_nonzero (J : Fin m → Bool) (g : IntVec m → F.Carrier) (hz : g (zeroInt m) = F.one)
    (hm : ∀ x y, g (addInt x y) = F.mul (g x) (g y))
    (hJ : ∀ i, J i = true ↔ g (unitInt i) ≠ F.one) :
    evalSum F (allBools m) (fun x => signed F (bitSign J x) (g (bitVec x))) ≠ F.zero := by
  induction m with
  | zero =>
    rw [allBools, evalSum_cons, evalSum_nil, F.add_zero,
      show bitVec (fun i : Fin 0 => Fin.elim0 i) = zeroInt 0 by funext i; exact Fin.elim0 i,
      hz]
    exact F.one_ne_zero
  | succ m ih =>
    let j := J ∘ Fin.succ
    let h (x : IntVec m) := g (pad x)
    let e := g (unitInt 0)
    let c := if J 0 then F.neg e else e
    let v (x : Fin m → Bool) := signed F (bitSign j x) (h (bitVec x))
    have ih' : evalSum F (allBools m) v ≠ F.zero := by
      apply ih j h
      · unfold h
        rw [show pad (zeroInt m) = zeroInt (m+1) by
          funext i; refine Fin.cases ?_ (fun _ => ?_) i <;> rfl, hz]
      · intro x y
        unfold h
        rw [pad_add, hm]
      · intro i
        unfold h
        rw [pad_unit]
        exact hJ i.succ
    have hfalse : (fun x : Fin m → Bool =>
        signed F (bitSign J (Fin.cases false x)) (g (bitVec (Fin.cases false x)))) = v := by
      funext x
      rw [bitSign_cons, pad_false, Bool.and_false]
      rfl
    have htrue : (fun x : Fin m → Bool =>
        signed F (bitSign J (Fin.cases true x)) (g (bitVec (Fin.cases true x)))) =
        fun x => F.mul c (v x) := by
      funext x
      rw [bitSign_cons, pad_true, Bool.and_true, hm, signed_mul F (bit_pm _ _)]
    rw [allBools, evalSum_append, evalSum_map, evalSum_map, hfalse, htrue, evalSum_mul]
    intro he
    have hp : F.mul (F.add F.one c) (evalSum F (allBools m) v) = F.zero := by
      rw [F.add_mul, F.one_mul, he]
    exact (F.mul_eq_zero _ _ hp).elim (factor F e (J 0) (hJ 0)) ih'

end FJ.Lattices.LongShadows.Phase
