import FJ.Lattices.LongShadows.AxisCleanup
import FJ.Lattices.LongShadows.CyclesPath
import FJ.Lattices.LongShadows.Units

/-!
# Original labels in the residual lattice

The map `F` sends combinations of the *original* axes to their current
projections. A combination has label in `J` exactly when this image is
integral. Unit lines subtracted from the lift remain in the ambient
lattice, which leaves this criterion unchanged.

To evaluate the current sign on `J`, multiply its value on the integral
image by the signs of the removed pivot coordinates. This last factor
is the character `offset`; it is one on each unremoved generator.
-/
namespace FJ.Lattices.LongShadows.IntLattice

open Classical

variable {m n : Nat} {L : IntLattice n} {J : IntVec m → Prop}

structure AxisMap (L : IntLattice n) (J : IntVec m → Prop) where
  F : IntVec m → RatVec n
  add : ∀ x y, F (addInt x y) = addRat (F x) (F y)
  smul : ∀ c x, F (smulInt c x) = smulRat (c : Rat) (F x)
  integral : ∀ x, J x ↔ ∃ z, ofInt z = F x
  coord : ∀ i, ¬J (unitInt i) → ∀ x, L.dotQ (F x) (F (unitInt i)) = (x i : Rat)
  offset : SignChar m
  fresh : ∀ i, ¬J (unitInt i) → offset.val (unitInt i) = 1

namespace LeadingList

variable {a b w : IntVec n} (T : L.LeadingList a b w m)

theorem axis_coord (ho : T.Orthonormal) (i : Fin m) (x : IntVec m) :
    L.dotQ (T.F x) (T.f i) = (x i : Rat) := by
  rw [T.F_dot, ← sumFinRat_single i (fun j => (x j : Rat))]
  apply sumFinRat_congr
  intro j
  rw [ho j i]
  by_cases h : j = i <;> simp [h]

theorem H_iff_integral (ho : T.Orthonormal) (x : IntVec m) :
    T.H x ↔ ∃ z, ofInt z = T.F x :=
  ⟨And.left, fun he => ⟨he, fun i => (L.dotQ_comm _ _).trans (T.axis_coord ho i x)⟩⟩

def initialMap (ho : T.Orthonormal) : AxisMap L T.H where
  F := T.F
  add := T.F_add
  smul := T.F_smul
  integral := T.H_iff_integral ho
  coord := fun i _ x => by rw [T.F_unit, T.axis_coord ho]
  offset := SignChar.trivial m
  fresh := fun _ _ => rfl

end LeadingList

namespace AxisMap

variable (A : AxisMap L J) {i j : Fin m} {x y : IntVec m}

theorem zero : A.F (zeroInt m) = zeroRat n := by
  rw [show zeroInt m = smulInt 0 (zeroInt m) by funext j; simp [zeroInt, smulInt],
    A.smul]
  funext j
  simp [smulRat, zeroRat]

theorem neg (x : IntVec m) : A.F (negInt x) = negRat (A.F x) := by
  rw [show negInt x = smulInt (-1) x by funext j; simp [negInt, smulInt], A.smul]
  funext j
  simp only [smulRat, negRat]
  grind

theorem sub (x y : IntVec m) : A.F (subInt x y) = subRat (A.F x) (A.F y) := by
  rw [show subInt x y = addInt x (negInt y) by
        funext j; simp only [subInt, addInt, negInt]; omega,
      A.add, A.neg]
  funext j
  simp only [addRat, negRat, subRat, Rat.sub_eq_add_neg]

include A in
theorem subgroup : IsIntSubgroup J where
  zero_mem := (A.integral _).mpr ⟨zeroInt n, by rw [ofInt_zero, A.zero]⟩
  add_mem := by
    intro x y hx hy
    obtain ⟨u, hu⟩ := (A.integral _).mp hx
    obtain ⟨v, hv⟩ := (A.integral _).mp hy
    exact (A.integral _).mpr ⟨addInt u v, by rw [ofInt_add, A.add, hu, hv]⟩
  neg_mem := by
    intro x hx
    obtain ⟨u, hu⟩ := (A.integral _).mp hx
    exact (A.integral _).mpr ⟨negInt u, by rw [ofInt_neg, A.neg, hu]⟩

theorem norm (hi : ¬J (unitInt i)) :
    L.dotQ (A.F (unitInt i)) (A.F (unitInt i)) = 1 := by
  rw [A.coord i hi, unitInt, if_pos rfl]
  rfl

theorem orth (hi : ¬J (unitInt i)) (hne : j ≠ i) :
    L.dotQ (A.F (unitInt j)) (A.F (unitInt i)) = 0 := by
  rw [A.coord i hi, unitInt, if_neg (Ne.symm hne)]
  rfl

theorem inj (hi : ¬J (unitInt i)) (he : A.F (unitInt i) = A.F (unitInt j)) : i = j := by
  by_cases h : i = j
  · exact h
  have hh := A.orth hi (Ne.symm h)
  rw [← he, A.norm hi] at hh
  contradiction

/-- On `J`, evaluate the sign on the integral projection and restore
the removed pivot factors. Its value outside `J` is immaterial. -/
noncomputable def sign (ξ : SignChar n) (x : IntVec m) : Int :=
  if hx : J x then A.offset.val x * ξ.val (choose ((A.integral x).mp hx)) else 1

variable (ξ : SignChar n)

theorem sign_eq {z : IntVec n} (he : ofInt z = A.F x) :
    A.sign ξ x = A.offset.val x * ξ.val z := by
  have hx := (A.integral _).mpr ⟨z, he⟩
  rw [sign, dif_pos hx, ofInt_inj ((choose_spec ((A.integral x).mp hx)).trans he.symm)]

theorem pm (x : IntVec m) : A.sign ξ x = 1 ∨ A.sign ξ x = -1 := by
  by_cases hx : J x
  · obtain ⟨z, hz⟩ := (A.integral _).mp hx
    rw [A.sign_eq ξ hz]
    rcases A.offset.pm x with h | h <;> rw [h] <;> have := ξ.pm z <;> omega
  · exact Or.inl (dif_neg hx)

theorem sign_zero : A.sign ξ (zeroInt m) = 1 := by
  rw [A.sign_eq ξ ((ofInt_zero n).trans A.zero.symm), ξ.val_zero, A.offset.val_zero]
  rfl

theorem sign_add (hx : J x) (hy : J y) :
    A.sign ξ (addInt x y) = A.sign ξ x * A.sign ξ y := by
  obtain ⟨u, hu⟩ := (A.integral _).mp hx
  obtain ⟨v, hv⟩ := (A.integral _).mp hy
  have h : ofInt (addInt u v) = A.F (addInt x y) := by rw [ofInt_add, A.add, hu, hv]
  rw [A.sign_eq ξ h, A.sign_eq ξ hu, A.sign_eq ξ hv, A.offset.add, ξ.add]
  grind

theorem sign_sub (hx : J x) (hy : J y) :
    A.sign ξ (subInt x y) = A.sign ξ x * A.sign ξ y := by
  obtain ⟨u, hu⟩ := (A.integral _).mp hx
  obtain ⟨v, hv⟩ := (A.integral _).mp hy
  have h : ofInt (subInt u v) = A.F (subInt x y) := by rw [ofInt_sub, A.sub, hu, hv]
  rw [A.sign_eq ξ h, A.sign_eq ξ hu, A.sign_eq ξ hv, A.offset.val_sub, ξ.val_sub]
  grind

theorem sign_double (hx : J x) : A.sign ξ (smulInt 2 x) = 1 := by
  rw [show smulInt 2 x = addInt x x by funext j; simp only [smulInt, addInt]; omega,
    A.sign_add ξ hx hx]
  rcases A.pm ξ x with h | h <;> rw [h] <;> decide

theorem sign_at_double {z : IntVec n} (he : ofInt z = smulRat 2 (A.F (unitInt i))) :
    A.sign ξ (smulInt 2 (unitInt i)) = ξ.val z := by
  have h : ofInt z = A.F (smulInt 2 (unitInt i)) := by rw [A.smul, he]; rfl
  rw [A.sign_eq ξ h, A.offset.val_two_mul, Int.one_mul]

theorem sign_trivial {a b w : IntVec n} (T : L.LeadingList a b w m)
    (ho : T.Orthonormal) (x : IntVec m) :
    (T.initialMap ho).sign (SignChar.trivial n) x = 1 := by
  unfold sign
  split <;> rfl

end AxisMap
end FJ.Lattices.LongShadows.IntLattice
