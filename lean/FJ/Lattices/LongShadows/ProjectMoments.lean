import FJ.Lattices.LongShadows.ProjectParts

/-!
# Signed moment transfer and the two branches

The linear coordinate multiplier cancels the parity change. For the
second character we keep that change, using a square only on the larger
class to eliminate the half-integral parts. Each argument uses polynomials
on the genuine projected lattice and its original counterpart.
-/

namespace FJ.Lattices.LongShadows.IntLattice.AxisProjection

variable {n : Nat} {L : IntLattice n} {v : RatVec n} (P : L.AxisProjection v)
    {z : IntVec n} {Z : IntVec P.r}

/-- Transfer with a multiplier in the coordinate of the shortest lift.
Its value at zero is irrelevant when the parts only have bit coordinates. -/
private theorem transfer (hz : P.emb (ofInt Z) = subRat (ofInt z) v) (hr : L.AxisRange z v)
    (ξ : SignChar n) (χ : SignChar P.r) (m : Rat → Rat)
    (hη : ∀ y, (χ.val y : Rat) = (1 - 2 * (P.η y : Rat)) * (ξ.val (P.lift y) : Rat) *
      m (1 - 2 * (P.η y : Rat))) (hhalf : m 0 = 0 ∨ L.AxisBits z v)
    (g : RatVec P.r → Rat) :
    sumListRat ((P.M.shortestLifts Z).map fun x => P.M.twistedSign χ Z x * g (ofInt x)) =
    sumListRat ((L.shortestLifts z).map fun x =>
      L.twistedSign ξ z x * m (L.dotQ (ofInt x) v) * g (P.proj (ofInt x))) := by
  rw [P.M.layer_sum_parts, L.layer_sum_parts]
  apply P.sum_parts hz hr
  · intro y _
    rw [P.M.twistedSign_part, L.twistedSign_part, P.representative_coord hz, P.lift_coord,
      P.proj_representative hz, P.lift_parity, hη]
    grind
  · intro p hp hc
    rw [P.representative_coord hz, hc, show (1 : Rat) - 2 * (1 / 2) = 0 by grind]
    rcases hhalf with h | h
    · rw [h, Rat.mul_zero, Rat.zero_mul]
    · rcases h p hp with h₀ | h₁ <;> grind

/-- A nonzero projected moment gives an original moment, at the degree
cost of its multiplier. -/
private theorem order_of_transfer (hz : P.emb (ofInt Z) = subRat (ofInt z) v)
    (hs : L.IsShortest z) {ξ : SignChar n} {χ : SignChar P.r}
    {d : Nat} {F : RatVec n → Rat} (hF : PolyFun n d F)
    (hsum : ∀ g : RatVec P.r → Rat,
      sumListRat ((P.M.shortestLifts Z).map fun x => P.M.twistedSign χ Z x * g (ofInt x)) =
      sumListRat ((L.shortestLifts z).map fun x =>
        L.twistedSign ξ z x * F (ofInt x) * g (P.proj (ofInt x)))) :
    L.twistedOrder ξ z ≤ P.M.twistedOrder χ Z + d := by
  obtain ⟨g, hg, hne⟩ := P.M.exists_twistedOrder_witness (P.shortest_ref hz hs) χ
  rw [hsum] at hne
  apply L.twistedOrder_le_of_nonzero hs ξ (PolyFun.mul (P.poly_proj hg) hF)
  intro h
  apply hne
  refine Eq.trans (sumListRat_map_congr _ ?_) h
  intro x _
  grind

/-- The extra unit of norm is present in all three cost comparisons. -/
private theorem deficit_of_order (hz : P.emb (ofInt Z) = subRat (ofInt z) v)
    (hs : L.IsShortest z) {ξ : SignChar n} {χ : SignChar P.r} {d : Nat}
    (ho : L.twistedOrder ξ z ≤ P.M.twistedOrder χ Z + d) :
    P.M.twistedDeficit χ Z + 1 ≤ L.twistedDeficit ξ z + d := by
  have := P.M.twistedOrder_le_norm (P.shortest_ref hz hs) χ
  have := P.ref_norm hz
  unfold twistedDeficit
  omega

variable (ξ : SignChar n) (ht : ξ.val P.twice = 1)

/-- The linear multiplier works on both classes for the first character. -/
theorem descend_sum (hz : P.emb (ofInt Z) = subRat (ofInt z) v) (hr : L.AxisRange z v)
    (g : RatVec P.r → Rat) :
    sumListRat ((P.M.shortestLifts Z).map fun x =>
      P.M.twistedSign (P.descend ξ ht) Z x * g (ofInt x)) =
    sumListRat ((L.shortestLifts z).map fun x =>
      L.twistedSign ξ z x * L.dotQ (ofInt x) v * g (P.proj (ofInt x))) := by
  apply P.transfer hz hr ξ (P.descend ξ ht) (fun u => u) _ (.inl rfl)
  intro y
  change (ξ.val (P.lift y) : Rat) = _
  rcases P.bit y with h | h <;> rw [h] <;> grind

theorem descend_order (hz : P.emb (ofInt Z) = subRat (ofInt z) v)
    (hs : L.IsShortest z) (hr : L.AxisRange z v) :
    L.twistedOrder ξ z ≤ P.M.twistedOrder (P.descend ξ ht) Z + 1 :=
  P.order_of_transfer hz hs (PolyFun.dot_form L.bilin v) (P.descend_sum ξ ht hz hr)

theorem descend_deficit (hz : P.emb (ofInt Z) = subRat (ofInt z) v)
    (hs : L.IsShortest z) (hr : L.AxisRange z v) :
    P.M.twistedDeficit (P.descend ξ ht) Z ≤ L.twistedDeficit ξ z :=
  Nat.le_of_succ_le_succ (P.deficit_of_order hz hs (P.descend_order ξ ht hz hs hr))

theorem ordinary_sum (hz : P.emb (ofInt Z) = subRat (ofInt z) v)
    (hr : L.AxisRange z v) (g : RatVec P.r → Rat) :
    sumListRat ((P.M.shortestLifts Z).map fun x => P.M.ordinarySign Z x * g (ofInt x)) =
    sumListRat ((L.shortestLifts z).map fun x =>
      L.ordinarySign z x * L.dotQ (ofInt x) v * g (P.proj (ofInt x))) := by
  have h := P.descend_sum (SignChar.trivial n) rfl hz hr g
  simpa [twistedSign, descend, SignChar.trivial] using h

theorem ordinary_order (hz : P.emb (ofInt Z) = subRat (ofInt z) v)
    (hs : L.IsShortest z) (hr : L.AxisRange z v) :
    L.sigma z ≤ P.M.sigma Z + 1 :=
  P.descend_order (SignChar.trivial n) rfl hz hs hr

/-- The second character retains the parity change itself. -/
private theorem switch_val (y : IntVec P.r) :
    ((P.switch ξ ht).val y : Rat) =
      (1 - 2 * (P.η y : Rat)) * (ξ.val (P.lift y) : Rat) := by
  change ((ξ.val (P.lift y) * (if P.η y = 0 then 1 else -1) : Int) : Rat) = _
  rw [Rat.intCast_mul]
  rcases P.bit y with h | h <;> simp [h] <;> grind

/-- All coordinates on the smaller class are already nonzero. -/
theorem switch_sum_bits (hz : P.emb (ofInt Z) = subRat (ofInt z) v) (hr : L.AxisBits z v)
    (g : RatVec P.r → Rat) :
    sumListRat ((P.M.shortestLifts Z).map fun x =>
      P.M.twistedSign (P.switch ξ ht) Z x * g (ofInt x)) =
    sumListRat ((L.shortestLifts z).map fun x =>
      L.twistedSign ξ z x * g (P.proj (ofInt x))) := by
  have he := P.transfer hz hr.range ξ (P.switch ξ ht) (fun _ => 1)
    (fun y => by rw [P.switch_val, Rat.mul_one]) (.inr hr) g
  simpa only [Rat.mul_one] using he

theorem switch_order_bits (hz : P.emb (ofInt Z) = subRat (ofInt z) v)
    (hs : L.IsShortest z) (hr : L.AxisBits z v) :
    L.twistedOrder ξ z ≤ P.M.twistedOrder (P.switch ξ ht) Z := by
  apply P.order_of_transfer hz hs (PolyFun.const 0 1)
  intro g
  simpa only [Rat.mul_one] using P.switch_sum_bits ξ ht hz hr g

theorem switch_deficit_bits (hz : P.emb (ofInt Z) = subRat (ofInt z) v)
    (hs : L.IsShortest z) (hr : L.AxisBits z v) :
    P.M.twistedDeficit (P.switch ξ ht) Z + 1 ≤ L.twistedDeficit ξ z :=
  P.deficit_of_order hz hs (d := 0) (P.switch_order_bits ξ ht hz hs hr)

/-- On the larger class the square kills exactly the unwanted half entries. -/
theorem switch_sum_square (hz : P.emb (ofInt Z) = subRat (ofInt z) v)
    (hr : L.AxisRange z v) (g : RatVec P.r → Rat) :
    sumListRat ((P.M.shortestLifts Z).map fun x =>
      P.M.twistedSign (P.switch ξ ht) Z x * g (ofInt x)) =
    sumListRat ((L.shortestLifts z).map fun x =>
      L.twistedSign ξ z x * (L.dotQ (ofInt x) v * L.dotQ (ofInt x) v) * g (P.proj (ofInt x))) := by
  apply P.transfer hz hr ξ (P.switch ξ ht) (fun u => u * u) _ (.inl (Rat.mul_zero _))
  intro y
  rw [P.switch_val]
  rcases P.bit y with h | h <;> rw [h] <;> grind

theorem switch_order_square (hz : P.emb (ofInt Z) = subRat (ofInt z) v)
    (hs : L.IsShortest z) (hr : L.AxisRange z v) :
    L.twistedOrder ξ z ≤ P.M.twistedOrder (P.switch ξ ht) Z + 2 :=
  P.order_of_transfer hz hs (PolyFun.mul (PolyFun.dot_form L.bilin v) (PolyFun.dot_form L.bilin v))
    (P.switch_sum_square ξ ht hz hr)

theorem switch_deficit_square (hz : P.emb (ofInt Z) = subRat (ofInt z) v)
    (hs : L.IsShortest z) (hr : L.AxisRange z v) :
    P.M.twistedDeficit (P.switch ξ ht) Z ≤ L.twistedDeficit ξ z + 1 :=
  Nat.le_of_succ_le_succ (P.deficit_of_order hz hs (P.switch_order_square ξ ht hz hs hr))

end FJ.Lattices.LongShadows.IntLattice.AxisProjection
