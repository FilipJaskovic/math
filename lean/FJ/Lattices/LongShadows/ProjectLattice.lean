import FJ.Lattices.LongShadows.ProjectMap

/-!
# The lattice projected off a half-integral unit vector

We use the integral subgroup of the rational hyperplane consisting of
vectors that lift to the lattice after adding an integral multiple of
the chosen axis. Its denominator divides two. The integer basis supplied
by `latticeOfDiscreteSubgroup` extends to an isometry of rational spaces.
-/

namespace FJ.Lattices.LongShadows.IntLattice

open Classical

variable {n r : Nat} {L : IntLattice n} {v : RatVec n} {t : IntVec n}

namespace AxisProjection

/-! ### Extending the isometry of lattices -/

private def extend (e : IntVec r → RatVec n) (x : RatVec r) : RatVec n :=
  linCombRat x (fun i => e (unitInt i))

private theorem extend_id (x : RatVec r) : extend ofInt x = x := by
  funext j
  apply Eq.trans _ (sumFinRat_single j x)
  apply sumFinRat_congr
  intro i
  by_cases h : i = j
  · subst i; simp [ofInt, unitInt]
  · have h' : j ≠ i := Ne.symm h
    simp [ofInt, unitInt, h, h']

private theorem dot_extend (L : IntLattice n) (e : IntVec r → RatVec n)
    (x : RatVec r) (y : RatVec n) :
    L.dotQ (extend e x) y = sumFinRat (fun i => x i * L.dotQ (e (unitInt i)) y) := by
  apply Eq.trans (L.bilin.dot_fin_sum_left (fun i => smulRat (x i) (e (unitInt i))) y)
  exact sumFinRat_congr (fun _ => L.dotQ_smul_left _ _ _)

private theorem dot_expand (L : IntLattice n) (x y : RatVec n) :
    L.dotQ x y = sumFinRat (fun i => x i * L.dotQ (ofInt (unitInt i)) y) := by
  have he := dot_extend L ofInt x y
  rwa [extend_id] at he

private theorem extend_add (e : IntVec r → RatVec n) (x y : RatVec r) :
    extend e (addRat x y) = addRat (extend e x) (extend e y) := by
  funext j
  simp only [extend, linCombRat, addRat, Rat.add_mul, sumFinRat_add]

private theorem extend_smul (e : IntVec r → RatVec n) (c : Rat) (x : RatVec r) :
    extend e (smulRat c x) = smulRat c (extend e x) := by
  funext j
  simp only [extend, linCombRat, smulRat, Rat.mul_assoc, sumFinRat_mul_left]

section
variable {M : IntLattice r} {e : IntVec r → RatVec n}
    (hdot : ∀ u u', L.dotQ (e u) (e u') = (M.dotI u u' : Rat))
include hdot

private theorem extend_dot_lattice (x : RatVec r) (y : IntVec r) :
    L.dotQ (extend e x) (e y) = M.dotQ x (ofInt y) := by
  rw [dot_extend, dot_expand M]
  exact sumFinRat_congr fun _ => by rw [hdot, M.dotQ_ofInt]

private theorem extend_dot (x y : RatVec r) :
    L.dotQ (extend e x) (extend e y) = M.dotQ x y := by
  rw [dot_extend, dot_expand M]
  apply sumFinRat_congr
  intro i
  rw [L.dotQ_comm, extend_dot_lattice hdot, M.dotQ_comm]

private theorem extend_ofInt (u : IntVec r) : extend e (ofInt u) = e u := by
  have hz : subRat (extend e (ofInt u)) (e u) = zeroRat n := by
    apply (L.bilin.qform_eq_zero_iff _).mp
    change L.dotQ _ _ = 0
    rw [L.dotQ_sub_left, L.dotQ_sub_right, L.dotQ_sub_right, L.dotQ_comm (e u) (extend _ _),
      extend_dot hdot, extend_dot_lattice hdot, M.dotQ_ofInt, hdot]
    grind
  funext i
  have hi : extend e (ofInt u) i - e u i = 0 := congrFun hz i
  grind

private theorem extend_inj {x y : RatVec r} (h : extend e x = extend e y) : x = y := by
  have hz : subRat x y = zeroRat r := by
    apply (M.bilin.qform_eq_zero_iff _).mp
    change M.dotQ _ _ = 0
    rw [M.dotQ_sub_left, M.dotQ_sub_right, M.dotQ_sub_right]
    simp only [← extend_dot hdot, h]
    grind
  funext i
  have hi : x i - y i = 0 := congrFun hz i
  grind

end

/-! ### Integral lifts of points in the hyperplane -/

private def imageSet (L : IntLattice n) (v : RatVec n) (y : RatVec n) : Prop :=
  L.dotQ y v = 0 ∧ ∃ (x : IntVec n) (l : Int), ofInt x = addRat y (smulRat (l : Rat) v)

private theorem image_zero : imageSet L v (zeroRat n) := by
  refine ⟨L.bilin.dot_zero_left _, zeroInt n, 0, ?_⟩
  funext i
  simp [ofInt, zeroInt, addRat, smulRat, zeroRat, Rat.add_zero]

private theorem image_add {x y : RatVec n} (hx : imageSet L v x) (hy : imageSet L v y) :
    imageSet L v (addRat x y) := by
  obtain ⟨hx, p, k, hp⟩ := hx
  obtain ⟨hy, q, l, hq⟩ := hy
  refine ⟨by rw [L.dotQ_add_left, hx, hy, Rat.add_zero], addInt p q, k+l, ?_⟩
  rw [ofInt_add, hp, hq, Rat.intCast_add]
  funext i
  simp only [addRat, smulRat]
  grind

private theorem image_neg {x : RatVec n} (hx : imageSet L v x) : imageSet L v (negRat x) := by
  obtain ⟨hx, p, k, hp⟩ := hx
  refine ⟨(L.bilin.dot_neg_left x v).trans ?_, negInt p, -k, ?_⟩
  · change -L.dotQ x v = 0
    rw [hx]; grind
  · rw [ofInt_neg, hp, Rat.intCast_neg]
    funext i
    simp only [negRat, addRat, smulRat]
    grind

private theorem image_discrete (ht : ofInt t = smulRat 2 v) (x : RatVec n)
    (hx : imageSet L v x) : ∃ z, smulRat 2 x = ofInt z := by
  obtain ⟨_, p, k, hp⟩ := hx
  refine ⟨subInt (smulInt 2 p) (smulInt k t), ?_⟩
  rw [ofInt_sub, ofInt_smul, ofInt_smul, hp, ht]
  funext i
  simp only [addRat, subRat, smulRat]
  grind

private theorem image_integral (hv : L.dotQ v v = 1) {x y : RatVec n}
    (hx : imageSet L v x) (hy : imageSet L v y) : ∃ z : Int, L.dotQ x y = (z : Rat) := by
  obtain ⟨hx, p, k, hp⟩ := hx
  obtain ⟨hy, q, l, hq⟩ := hy
  refine ⟨L.dotI p q - k*l, ?_⟩
  rw [Rat.intCast_sub, Rat.intCast_mul, ← L.dotQ_ofInt, hp, hq]
  simp only [L.dotQ_add_left, L.dotQ_add_right, L.dotQ_smul_left, L.dotQ_smul_right,
    L.dotQ_comm v y, hx, hy, hv]
  grind

private theorem image_bit (ht : ofInt t = smulRat 2 v) {x : RatVec n}
    (hx : imageSet L v x) :
    ∃ (l : Int) (z : IntVec n), (l = 0 ∨ l = 1) ∧ ofInt z = addRat x (smulRat (l : Rat) v) := by
  obtain ⟨_, p, k, hp⟩ := hx
  refine ⟨k % 2, subInt p (smulInt (k / 2) t), by omega, ?_⟩
  have he : (k : Rat) = ((k % 2 : Int) : Rat) + 2 * ((k / 2 : Int) : Rat) := by
    have h := congrArg (fun z : Int => (z : Rat)) (show k = k % 2 + 2 * (k / 2) by omega)
    simp only [Rat.intCast_add, Rat.intCast_mul] at h
    exact h
  rw [ofInt_sub, ofInt_smul, hp, ht, he]
  funext i
  simp only [subRat, addRat, smulRat]
  grind

/-- Rational surjectivity onto the hyperplane follows by clearing denominators. -/
private theorem extend_onto (e : IntVec r → RatVec n)
    (he : ∀ x, imageSet L v x ↔ ∃ u, e u = x) (M : IntLattice r)
    (hdot : ∀ u u', L.dotQ (e u) (e u') = (M.dotI u u' : Rat))
    (y : RatVec n) (hy : L.dotQ y v = 0) : ∃ x, extend e x = y := by
  obtain ⟨d, z, hd, hz⟩ := clear_denoms y
  have hs : imageSet L v (smulRat (d : Rat) y) := by
    refine ⟨by rw [L.dotQ_smul_left, hy, Rat.mul_zero], z, 0, ?_⟩
    rw [hz]
    funext j
    simp [addRat, smulRat, Rat.add_zero]
  obtain ⟨u, hu⟩ := (he _).mp hs
  refine ⟨smulRat (d : Rat)⁻¹ (ofInt u), ?_⟩
  rw [extend_smul, extend_ofInt hdot, hu]
  funext j
  simp only [smulRat, ← Rat.mul_assoc, Rat.inv_mul_cancel _ (rat_natCast_ne_zero (Nat.ne_of_gt hd)),
    Rat.one_mul]

end AxisProjection

open AxisProjection in
/-- The actual projected lattice, with a choice of integral basis and
a distinguished lift of every projected lattice point. -/
theorem exists_axisProjection (L : IntLattice n) (hv : L.dotQ v v = 1)
    (ht : ofInt t = smulRat 2 v) (hni : ¬ ∃ x, ofInt x = v) :
    Nonempty (L.AxisProjection v) := by
  obtain ⟨r, M, e, _, hmem, he, _, hdot, _⟩ :=
    latticeOfDiscreteSubgroup L.bilin (imageSet L v) image_zero image_add image_neg
      ⟨2, by omega, image_discrete ht⟩ (image_integral hv)
  have he' : ∀ y, L.dotQ (extend e y) v = 0 := by
    intro y
    rw [dot_extend]
    exact sumFinRat_zero _ fun i => by rw [(hmem (unitInt i)).1, Rat.mul_zero]
  have hproj : ∀ x, ∃ y, extend e y = subRat x (smulRat (L.dotQ x v) v) := by
    intro x
    apply extend_onto e he M hdot
    rw [L.dotQ_sub_left, L.dotQ_smul_left, hv, Rat.mul_one, Rat.sub_self]
  let π := fun x => choose (hproj x)
  have hπ : ∀ x, extend e (π x) = subRat x (smulRat (L.dotQ x v) v) :=
    fun x => choose_spec (hproj x)
  have hbit := fun y => image_bit ht (hmem y)
  let η := fun y => choose (hbit y)
  let lift := fun y => choose (choose_spec (hbit y))
  refine ⟨{
    unit := hv
    twice := t
    twice_spec := ht
    nonintegral := hni
    r := r
    M := M
    emb := extend e
    emb_add := extend_add e
    emb_smul := extend_smul e
    emb_dot := extend_dot hdot
    emb_orth := he'
    image := ?_
    proj := π
    emb_proj := hπ
    proj_emb := ?_
    η := η
    bit := fun y => (choose_spec (choose_spec (hbit y))).1
    lift := lift
    lift_spec := ?_
  }⟩
  · intro y
    simp only [extend_ofInt hdot]
    exact (he y).symm
  · intro y
    apply extend_inj hdot
    rw [hπ, he']
    funext j
    simp only [subRat, smulRat]
    grind
  · intro y
    rw [extend_ofInt hdot]
    exact (choose_spec (choose_spec (hbit y))).2

end FJ.Lattices.LongShadows.IntLattice
