import FJ.Lattices.LongShadows.Lattice

/-!
# Data of a single orthogonal projection

The embedding identifies the new lattice with the projection of the
integral-coordinate sublattice. The bit `η` records the unique lift
with coordinate zero or one. Keeping the rational maps as well as the
integer data lets us transport the other forms in a leading list.
-/

namespace FJ.Lattices.LongShadows.IntLattice

variable {n : Nat}

/-- Projection off a unit vector of order two modulo the lattice. -/
structure AxisProjection (L : IntLattice n) (v : RatVec n) where
  unit : L.dotQ v v = 1
  twice : IntVec n
  twice_spec : ofInt twice = smulRat 2 v
  nonintegral : ¬ ∃ x, ofInt x = v
  r : Nat
  M : IntLattice r
  emb : RatVec r → RatVec n
  emb_add : ∀ x y, emb (addRat x y) = addRat (emb x) (emb y)
  emb_smul : ∀ c y, emb (smulRat c y) = smulRat c (emb y)
  emb_dot : ∀ x y, L.dotQ (emb x) (emb y) = M.dotQ x y
  emb_orth : ∀ x, L.dotQ (emb x) v = 0
  image : ∀ y, (∃ x, emb (ofInt x) = y) ↔
    L.dotQ y v = 0 ∧ ∃ (x : IntVec n) (l : Int), ofInt x = addRat y (smulRat (l : Rat) v)
  proj : RatVec n → RatVec r
  emb_proj : ∀ x, emb (proj x) = subRat x (smulRat (L.dotQ x v) v)
  proj_emb : ∀ y, proj (emb y) = y
  η : IntVec r → Int
  bit : ∀ y, η y = 0 ∨ η y = 1
  lift : IntVec r → IntVec n
  lift_spec : ∀ y, ofInt (lift y) = addRat (emb (ofInt y)) (smulRat (η y : Rat) v)

/-- Output of a projection in §5, including the two compatible characters.
The sign change on new unit parts uses the absence of unit parts before
projection. The remaining conclusions also hold in their presence. -/
structure ProjectStep (L : IntLattice n) (a b w : IntVec n) (v : RatVec n) (ξ : SignChar n)
    extends AxisProjection L v where
  A : IntVec r
  B : IntVec r
  W : IntVec r
  emb_A : emb (ofInt A) = ofInt a
  emb_B : emb (ofInt B) = ofInt b
  emb_W : emb (ofInt W) = subRat (ofInt w) v
  ha : M.ExternalFor A W
  hb : M.ExternalFor B W
  hab : M.dotI A B = 0
  hshort : M.IsShortest (addInt (addInt A B) W)
  norm : M.normNat W + 1 = L.normNat w
  loss_a : M.loss A = L.loss a
  loss_b : M.loss B = L.loss b
  w_sigma : L.sigma w ≤ M.sigma W + 1
  w_bij : ∀ y, y ∈ M.shortestLifts W ↔ ∃ x ∈ L.shortestLifts w, proj (ofInt x) = ofInt y
  w_surj : ∀ x ∈ L.shortestLifts w, ∃ y ∈ M.shortestLifts W, proj (ofInt x) = ofInt y
  w_sum : ∀ g : RatVec r → Rat,
    sumListRat ((M.shortestLifts W).map fun y => M.ordinarySign W y * g (ofInt y)) =
    sumListRat ((L.shortestLifts w).map fun x =>
      L.ordinarySign w x * L.dotQ (ofInt x) v * g (proj (ofInt x)))
  χ₀ : SignChar r
  χ₁ : SignChar r
  compat : ∀ (y : IntVec r) (x : IntVec n) (l : Int),
    ofInt x = addRat (emb (ofInt y)) (smulRat (l : Rat) v) →
      χ₀.val y = ξ.val x ∧ χ₁.val y = ξ.val x * (if l % 2 = 0 then 1 else -1)
  flip : L.NoUnitPart w → ∀ t, M.IsPart W t → M.normI t = 1 → χ₁.val t = -χ₀.val t
  R₀ : M.twistedDeficit χ₀ W ≤ L.twistedDeficit ξ w
  B₀ : M.twistedDeficit χ₀ (addInt B W) ≤ L.twistedDeficit ξ (addInt b w)
  R₁ : M.twistedDeficit χ₁ W + 1 ≤ L.twistedDeficit ξ w
  B₁ : M.twistedDeficit χ₁ (addInt B W) ≤ L.twistedDeficit ξ (addInt b w) + 1

end FJ.Lattices.LongShadows.IntLattice
