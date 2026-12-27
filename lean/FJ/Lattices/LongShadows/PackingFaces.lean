import FJ.Lattices.LongShadows.PackingMasks
import FJ.Lattices.LongShadows.PackingSum

/-!
# Lifting the two projected classes

Adding the indicated axes contributes exactly the bit weight to the
norm and to the pairing with the reference. The part equation therefore
holds on one side precisely when it holds on the other.
-/

namespace FJ.Lattices.LongShadows.IntLattice.LeadingList.Bulk

open Classical FJ.BinaryShadows Circuits

variable {m n : Nat} {L : IntLattice n} {a b w : IntVec n}
  {T : L.LeadingList a b w m} {P : List (Fin m)}

variable (D : Bulk T P)

/-- Common data for the classes of `w` and `b + w`. -/
structure Face (Z : IntVec D.r) (z : IntVec n) : Prop where
  short : D.M.IsShortest Z
  old : L.IsShortest z
  orth : Perp T P (D.emb (ofInt Z))
  ref : addRat (D.emb (ofInt Z)) (T.F (bits (flag P))) = ofInt z
  allowed : ∀ p, L.IsPart z p → Allowed T P p

theorem face_W : D.Face D.W w where
  short := D.S.hw
  old := T.hw
  orth := D.perp_W
  ref := D.emb_W
  allowed := fun p hp i _ => (T.axis_bits i).range p hp

theorem face_BW : D.Face (addInt D.B D.W) (addInt b w) where
  short := D.S.hb.1
  old := T.hb.1
  orth := D.perp_BW
  ref := D.emb_BW
  allowed := fun p hp i hi => T.pivot_range_b (D.two i hi) p hp

/-- An original lattice vector with the prescribed bit coordinates. -/
def Restores (y : IntVec D.r) (d : Word m) (p : IntVec n) : Prop :=
  ofInt p = addRat (D.emb (ofInt y)) (T.F (bits d))

variable {D} {y y' Z : IntVec D.r} {d e : Word m} {p z : IntVec n}

theorem Restores.coord (h : D.Restores y d p) (hy : Perp T P (D.emb (ofInt y)))
    {i : Fin m} (hi : i ∈ P) : L.dotQ (ofInt p) (T.f i) = (bits d i : Rat) := by
  rw [h, L.dotQ_add_left, hy i hi, Rat.zero_add, L.dotQ_comm, D.ortho.coord]

theorem Restores.whole (h : D.Restores y d p) (hy : Perp T P (D.emb (ofInt y))) :
    Whole T P p := by
  intro i hi
  rw [h.coord hy hi]
  rcases bit_cases d i with hd | hd <;> simp [hd]

theorem Restores.unique (h : D.Restores y d p) (h' : D.Restores y' e p)
    (hy : Perp T P (D.emb (ofInt y))) (hy' : Perp T P (D.emb (ofInt y')))
    (hd : On P d) (he : On P e) : y = y' ∧ d = e := by
  have heq : d = e := by
    apply bits_inj
    funext i
    by_cases hi : i ∈ P
    · exact Rat.intCast_inj.mp ((h.coord hy hi).symm.trans (h'.coord hy' hi))
    · simp [bits, bit_false hd hi, bit_false he hi]
  subst e
  refine ⟨ofInt_inj (D.emb_inj ?_), rfl⟩
  funext i
  have hi := congrFun (Eq.trans (Eq.symm h) h') i
  simp only [addRat] at hi
  grind

/-- Restricting to integral coordinates is exactly the part of the old
class to which the image condition applies. -/
theorem whole_image (D : Bulk T P) (hp : Whole T P p) :
    ∃ y, Perp T P (D.emb (ofInt y)) ∧ D.Restores y (fixedBits T P p) p := by
  let d := fixedBits T P p
  let v := subRat (ofInt p) (T.F (bits d))
  have hv : Perp T P v := by
    intro i hi
    unfold v d
    rw [L.dotQ_sub_left, L.dotQ_comm (T.F _), D.ortho.coord, hp.fixed hi, Rat.sub_self]
  have hl : BitLift T v d := by
    refine ⟨p, ?_⟩
    funext i
    simp only [v, subRat, addRat]
    grind
  obtain ⟨y, hy⟩ := D.image v hv d (fixed_on _ _ _) hl
  refine ⟨y, by rw [hy]; exact hv, ?_⟩
  rw [Restores, hy]
  funext i
  simp only [v, d, subRat, addRat]
  grind

theorem Restores.norm (h : D.Restores y d p) (hy : Perp T P (D.emb (ofInt y))) (hd : On P d) :
    L.normI p = D.M.normI y + (weight d : Int) := by
  apply Rat.intCast_inj.mp
  rw [Rat.intCast_add, Rat.intCast_natCast, ← L.dotQ_ofInt, h, L.dotQ_add_left,
    L.dotQ_add_right, L.dotQ_add_right, D.emb_dotI, L.dotQ_comm (D.emb _),
    hy.dot_F hd, F_square D.ortho, Rat.zero_add, Rat.add_zero]

theorem Restores.normNat (h : D.Restores y d p) (hy : Perp T P (D.emb (ofInt y))) (hd : On P d) :
    L.normNat p = D.M.normNat y + weight d := by
  have := h.norm hy hd
  have := L.normNat_cast p
  have := D.M.normNat_cast y
  omega

namespace Face

variable (C : D.Face Z z)
include C

theorem hasOnes : HasOnes T P z := by
  intro i hi
  rw [← C.ref, L.dotQ_add_right, D.ortho.coord, L.dotQ_comm, C.orth i hi, Rat.zero_add]
  simp [bits, flag, hi]

theorem perp {y : IntVec D.r} (hy : D.M.IsPart Z y) : Perp T P (D.emb (ofInt y)) :=
  D.perp_part C.short C.orth hy

theorem norm : D.M.normNat Z + P.length = L.normNat z := by
  have hr : D.Restores Z (flag P) z := C.ref.symm
  have hw : weight (flag P) = P.length := by
    rw [← size_of_list P D.nodup]
    apply size_eq
    intro i
    simp [flag]
  rw [hr.normNat C.orth (flag_on _), hw]

theorem part_iff (h : D.Restores y d p) (hy : Perp T P (D.emb (ofInt y))) (hd : On P d) :
    L.IsPart z p ↔ D.M.IsPart Z y := by
  have he : L.dotI z p = D.M.dotI Z y + (weight d : Int) := by
    apply Rat.intCast_inj.mp
    rw [Rat.intCast_add, Rat.intCast_natCast, ← L.dotQ_ofInt, ← C.ref, h,
      L.dotQ_add_left, L.dotQ_add_right, L.dotQ_add_right, D.emb_dotI,
      L.dotQ_comm (D.emb _), C.orth.dot_F hd, hy.dot_F (flag_on _),
      L.dotQ_comm (T.F _), flag_dot_bits D.ortho hd, Rat.zero_add, Rat.add_zero]
  unfold IsPart
  rw [he, h.norm hy hd]
  omega

theorem exists_preimage (hp : L.IsPart z p) (hw : Whole T P p) :
    ∃ y, D.M.IsPart Z y ∧ D.Restores y (fixedBits T P p) p := by
  obtain ⟨y, hy, he⟩ := D.whole_image hw
  exact ⟨y, (C.part_iff he hy (fixed_on _ _ _)).mp hp, he⟩

/-- The selected integral-coordinate part sum differs from the projected
sum by the size of the kernel of the bit-to-label map. -/
theorem sum_parts (f : IntVec D.r → Rat) (g : IntVec n → Rat)
    (agree : ∀ y, D.M.IsPart Z y → ∀ d, On P d → ∀ p, D.Restores y d p → f y = g p)
    (half : ∀ p, L.IsPart z p → ¬ Whole T P p → g p = 0) :
    (card (kernel T P) : Rat) * sumListRat ((D.M.partsOf Z).map f) =
      sumListRat ((L.partsOf z).map g) := by
  apply sum_fibers _ _ (wlist (kernel T P)) (D.M.partsOf_nodup Z) (L.partsOf_nodup z)
    (nodup_wlist _) (fun y d p => D.Restores y (D.η y ⊞ d) p)
  · intro y hy d hd
    have hm := D.M.mem_partsOf.mp hy
    have hk := mem_wlist.mp hd
    obtain ⟨q, hq⟩ := D.bitlift_shift (D.η_on y) (D.η_lifts y) hk
    have hr : D.Restores y (D.η y ⊞ d) q := hq
    exact ⟨q, L.mem_partsOf.mpr ((C.part_iff hr (C.perp hm)
      (on_plus (D.η_on y) hk.1)).mpr hm), hq⟩
  · intro p hp hg
    have hm := L.mem_partsOf.mp hp
    have hw : Whole T P p := by
      exact Classical.byContradiction fun h => hg (half _ hm h)
    obtain ⟨y, hy, he⟩ := C.exists_preimage hm hw
    have hk := D.bitlift_same (D.η_on y) (fixed_on T P p) (D.η_lifts y) ⟨p, he⟩
    exact ⟨y, D.M.mem_partsOf.mpr hy, _, mem_wlist.mpr hk, by simpa [← plus_assoc] using he⟩
  · intro y d p q h h'
    exact ofInt_inj (Eq.trans h (Eq.symm h'))
  · intro p _ y hy d hd y' hy' d' hd' h h'
    obtain ⟨he, he'⟩ := Restores.unique h h' (C.perp (D.M.mem_partsOf.mp hy))
      (C.perp (D.M.mem_partsOf.mp hy')) (on_plus (D.η_on _) (mem_wlist.mp hd).1)
        (on_plus (D.η_on _) (mem_wlist.mp hd').1)
    subst y'
    exact ⟨rfl, (plus_cancel_left _ _ _).mp he'⟩
  · intro y hy d hd p _ h
    exact agree y (D.M.mem_partsOf.mp hy) _ (on_plus (D.η_on _) (mem_wlist.mp hd).1) p h

end Face

theorem kernel_card_ne (D : Bulk T P) : (card (kernel T P) : Rat) ≠ 0 :=
  rat_natCast_ne_zero (Nat.ne_of_gt (card_pos.mpr ⟨_, D.kernel_linear.zero_mem⟩))

end FJ.Lattices.LongShadows.IntLattice.LeadingList.Bulk
