import FJ.Lattices.LongShadows.ProjectMap

/-!
# The two characters on the projected lattice

Two lifts differ by a multiple of the doubled axis. The first character
simply uses a lift. The second also records its coordinate modulo two.
The comparison formula holds for every integral lift.
-/

namespace FJ.Lattices.LongShadows.IntLattice.AxisProjection

variable {n : Nat} {L : IntLattice n} {v : RatVec n}
    (P : L.AxisProjection v) {x : IntVec n} {l : Int}

/-- A lattice vector which is an integral multiple of the axis has even
coefficient, since the axis itself is not in the lattice. -/
theorem kernel (h : ofInt x = smulRat (l : Rat) v) :
    l % 2 = 0 ∧ x = smulInt (l / 2) P.twice := by
  have he : ofInt (subInt x (smulInt (l / 2) P.twice)) = smulRat ((l % 2 : Int) : Rat) v := by
    have hc : (l : Rat) = ((l % 2 : Int) : Rat) + 2 * ((l / 2 : Int) : Rat) := by
      have hh := congrArg (fun z : Int => (z : Rat)) (show l = l % 2 + 2 * (l / 2) by omega)
      simp only [Rat.intCast_add, Rat.intCast_mul] at hh
      exact hh
    rw [ofInt_sub, h, ofInt_smul, P.twice_spec, hc]
    funext j
    simp only [subRat, smulRat]
    grind
  have hm : l % 2 = 0 := by
    by_cases hz : l % 2 = 0
    · exact hz
    · rw [show l % 2 = 1 by omega] at he
      exact (P.nonintegral ⟨_, he.trans (by funext j; simp [smulRat])⟩).elim
  rw [hm, ofInt_sub] at he
  refine ⟨hm, ofInt_inj ?_⟩
  funext j
  have hj := congrFun he j
  simp only [subRat, smulRat] at hj
  grind

/-- All lifts of a projected vector, with no restriction on the integral
coordinate. -/
theorem lift_decomposition {y : IntVec P.r}
    (h : ofInt x = addRat (P.emb (ofInt y)) (smulRat (l : Rat) v)) :
    P.η y = l % 2 ∧ x = addInt (P.lift y) (smulInt (l / 2) P.twice) := by
  have hh : ofInt (subInt x (P.lift y)) = smulRat ((l - P.η y : Int) : Rat) v := by
    rw [ofInt_sub, h, P.lift_spec, Rat.intCast_sub]
    funext j
    simp only [addRat, subRat, smulRat]
    grind
  obtain ⟨hm, he⟩ := P.kernel hh
  have hb := P.bit y
  have hd : (l - P.η y) / 2 = l / 2 := by omega
  rw [hd] at he
  refine ⟨by omega, ?_⟩
  funext j
  have hj := congrFun he j
  simp only [addInt, subInt] at hj ⊢
  omega

theorem lift_unique {y : IntVec P.r}
    (h : ofInt x = addRat (P.emb (ofInt y)) (smulRat (l : Rat) v))
    (hl : l = 0 ∨ l = 1) : P.lift y = x ∧ P.η y = l := by
  obtain ⟨hm, he⟩ := P.lift_decomposition h
  rw [show l / 2 = 0 by omega] at he
  refine ⟨?_, by omega⟩
  rw [he]
  funext j
  simp [addInt, smulInt]

private theorem lift_add_eq (y z : IntVec P.r) :
    ofInt (addInt (P.lift y) (P.lift z)) =
      addRat (P.emb (ofInt (addInt y z))) (smulRat ((P.η y + P.η z : Int) : Rat) v) := by
  rw [ofInt_add, ofInt_add, P.lift_spec, P.lift_spec, P.emb_add, Rat.intCast_add]
  funext i
  simp only [smulRat, addRat]
  grind

theorem eta_add (y z : IntVec P.r) : P.η (addInt y z) = (P.η y + P.η z) % 2 :=
  (P.lift_decomposition (P.lift_add_eq y z)).1

private theorem val_multiple {t : IntVec n} {ξ : SignChar n} (ht : ξ.val t = 1) (k : Int) :
    ξ.val (smulInt k t) = 1 := by
  have he : smulInt k t =
      addInt (smulInt 2 (smulInt (k / 2) t)) (smulInt (k % 2) t) := by
    funext j
    simp only [smulInt, addInt, ← Int.mul_assoc, ← Int.add_mul]
    rw [show 2 * (k / 2) + k % 2 = k by omega]
  rw [he, ξ.add, ξ.val_two_mul, Int.one_mul]
  rcases show k % 2 = 0 ∨ k % 2 = 1 by omega with hk | hk
  · rw [hk, show smulInt 0 t = zeroInt n by funext j; simp [smulInt, zeroInt], ξ.val_zero]
  · rw [hk, show smulInt 1 t = t by funext j; simp [smulInt], ht]

variable (ξ : SignChar n) (ht : ξ.val P.twice = 1)
include ht in
theorem lift_val {y : IntVec P.r}
    (h : ofInt x = addRat (P.emb (ofInt y)) (smulRat (l : Rat) v)) :
    ξ.val (P.lift y) = ξ.val x := by
  rw [(P.lift_decomposition h).2, ξ.add, val_multiple ht, Int.mul_one]

/-- The extension assigning the pivot the positive sign. -/
def descend (ht : ξ.val P.twice = 1) : SignChar P.r where
  val := fun y => ξ.val (P.lift y)
  pm := fun y => ξ.pm (P.lift y)
  add := fun y z => (P.lift_val ξ ht (P.lift_add_eq y z)).trans (ξ.add _ _)

/-- The extension assigning the pivot the negative sign. -/
def switch (ht : ξ.val P.twice = 1) : SignChar P.r where
  val := fun y => (P.descend ξ ht).val y * (if P.η y = 0 then 1 else -1)
  pm := by
    intro y
    have := (P.descend ξ ht).pm y
    split <;> omega
  add := by
    intro y z
    rw [(P.descend ξ ht).add, P.eta_add]
    rcases P.bit y with hy | hy <;> rcases P.bit z with hz | hz <;> rw [hy, hz] <;> grind

theorem compatible (y : IntVec P.r) (x : IntVec n) (l : Int)
    (h : ofInt x = addRat (P.emb (ofInt y)) (smulRat (l : Rat) v)) :
    (P.descend ξ ht).val y = ξ.val x ∧
    (P.switch ξ ht).val y = ξ.val x * (if l % 2 = 0 then 1 else -1) := by
  have he : (P.descend ξ ht).val y = ξ.val x := P.lift_val ξ ht h
  refine ⟨he, ?_⟩
  change (P.descend ξ ht).val y * (if P.η y = 0 then 1 else -1) = _
  rw [he, (P.lift_decomposition h).1]

end FJ.Lattices.LongShadows.IntLattice.AxisProjection
