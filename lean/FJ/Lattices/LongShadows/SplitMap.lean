import FJ.Lattices.LongShadows.ModelBasic

/-!
# Integral isometries

Preservation of all pairings implies additivity and injectivity by
positive definiteness. Extending an integral map along the coordinate
basis makes the action on dual and characteristic covectors explicit.
-/

namespace FJ.Lattices.LongShadows.IntLattice

variable {n m k : Nat} {L : IntLattice n} {M : IntLattice m}
  {f : IntVec n → IntVec m} {g : IntVec m → IntVec n}

/-- An integral isometric embedding. -/
def PreservesDot (L : IntLattice n) (M : IntLattice m) (f : IntVec n → IntVec m) : Prop :=
  ∀ x y, M.dotI (f x) (f y) = L.dotI x y

/-- An isometry carrying a specified lift to a specified lift. -/
def LatticeEquivAt (L : IntLattice n) (w : IntVec n) (M : IntLattice m) (v : IntVec m) : Prop :=
  ∃ (f : IntVec n → IntVec m) (g : IntVec m → IntVec n),
    (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y) ∧
    (∀ x y, f (addInt x y) = addInt (f x) (f y)) ∧
    (∀ x y, M.dotI (f x) (f y) = L.dotI x y) ∧ f w = v

theorem normI_as_dotI (L : IntLattice n) (x : IntVec n) : L.normI x = L.dotI x x := rfl

theorem eq_of_normI_sub (L : IntLattice n) (x y : IntVec n)
    (h : L.normI x - 2 * L.dotI x y + L.normI y = 0) : x = y := by
  rw [← L.normI_sub, L.normI_eq_zero_iff] at h
  funext i
  have := congrFun h i
  simp only [subInt, zeroInt] at this
  omega

theorem linCombInt_basis (x : IntVec n) : linCombInt x unitInt = x := by
  funext i
  unfold linCombInt
  rw [sumFinInt_congr (g := fun j => if j = i then x j else 0)
    (fun j => by by_cases h : j = i <;> simp [h, Ne.symm, unitInt])]
  exact sumFinInt_single i x

namespace PreservesDot

variable (hf : PreservesDot L M f)

include hf

theorem norm (x : IntVec n) : M.normI (f x) = L.normI x := hf x x

theorem normNat (x : IntVec n) : M.normNat (f x) = L.normNat x :=
  congrArg Int.toNat (hf.norm x)

theorem map_zero : f (zeroInt n) = zeroInt m := by
  rw [← M.normI_eq_zero_iff, hf.norm, L.normI_eq_zero_iff]

theorem injective : Function.Injective f := by
  intro x y he
  apply L.eq_of_normI_sub
  rw [← hf.norm, ← hf.norm, ← hf x y, he]
  simp only [normI_as_dotI]
  omega

theorem map_add (x y : IntVec n) : f (addInt x y) = addInt (f x) (f y) := by
  apply M.eq_of_normI_sub
  rw [hf.norm, M.normI_add, M.dotI_add_right, hf.norm, hf.norm, hf,
    hf, hf, L.normI_add, L.dotI_add_left, L.dotI_add_left, L.dotI_comm y x]
  simp only [normI_as_dotI]
  omega

theorem map_sub (x y : IntVec n) : f (subInt x y) = subInt (f x) (f y) := by
  have h : addInt (subInt x y) y = x := by funext i; simp [addInt, subInt]
  have h' := hf.map_add (subInt x y) y
  rw [h] at h'
  funext i
  have := congrFun h' i
  simp only [addInt, subInt] at this ⊢
  omega

theorem map_neg (x : IntVec n) : f (negInt x) = negInt (f x) := by
  have e : negInt x = subInt (zeroInt n) x := by funext i; simp [negInt, subInt, zeroInt]
  rw [e, hf.map_sub, hf.map_zero]
  funext i; simp [subInt, zeroInt, negInt]

theorem map_smul (t : Int) (x : IntVec n) : f (smulInt t x) = smulInt t (f x) := by
  apply M.eq_of_normI_sub
  rw [hf.norm, M.normI_smul, hf.norm, M.dotI_smul_right, hf,
    L.dotI_smul_left, L.normI_smul, ← Int.mul_assoc t]
  simp only [normI_as_dotI]
  omega

theorem map_linComb (c : IntVec k) (b : Fin k → IntVec n) :
    f (linCombInt c b) = linCombInt c (fun i => f (b i)) := by
  have pair : ∀ z, M.dotI (f z) (linCombInt c (fun i => f (b i))) =
      L.dotI z (linCombInt c b) := by
    intro z
    rw [M.dotI_linComb_right, L.dotI_linComb_right]
    exact sumFinInt_congr fun i => by rw [hf]
  have hn : M.normI (linCombInt c (fun i => f (b i))) = L.normI (linCombInt c b) := by
    simp only [normI_as_dotI]
    rw [M.dotI_linComb_left, L.dotI_linComb_left]
    exact sumFinInt_congr fun i => by rw [pair]
  apply M.eq_of_normI_sub
  rw [hf.norm, pair, hn]
  simp only [normI_as_dotI]
  omega

theorem map_basis (x : IntVec n) :
    f x = linCombInt x (fun i => f (unitInt i)) := by
  rw [← hf.map_linComb, linCombInt_basis]

theorem inverse (h : ∀ y, f (g y) = y) : PreservesDot M L g := by
  intro x y
  rw [← hf (g x) (g y), h, h]

theorem equivAt (hs : Function.Surjective f) (w : IntVec n) :
    LatticeEquivAt L w M (f w) := by
  let g y := Classical.choose (hs y)
  have hg : ∀ y, f (g y) = y := fun y => Classical.choose_spec (hs y)
  exact ⟨f, g, fun _ => hf.injective (hg _), hg, hf.map_add, hf, rfl⟩

end PreservesDot

variable {w : IntVec n} {v : IntVec m}

theorem LatticeEquivAt.equiv (e : LatticeEquivAt L w M v) : LatticeEquiv L M := by
  obtain ⟨f, g, hl, hr, ha, hd, _⟩ := e
  exact ⟨f, g, hl, hr, ha, hd⟩

theorem LatticeEquivAt.symm (e : LatticeEquivAt L w M v) : LatticeEquivAt M v L w := by
  obtain ⟨f, g, hl, hr, _, hd, rfl⟩ := e
  have hg : PreservesDot M L g := PreservesDot.inverse hd hr
  exact ⟨g, f, hr, hl, hg.map_add, hg, hl w⟩

theorem LatticeEquivAt.trans {N : IntLattice k} {u : IntVec k}
    (e : LatticeEquivAt L w M v) (e' : LatticeEquivAt M v N u) :
    LatticeEquivAt L w N u := by
  obtain ⟨f, g, hl, hr, ha, hd, rfl⟩ := e
  obtain ⟨p, q, hl', hr', ha', hd', rfl⟩ := e'
  exact ⟨fun x => p (f x), fun y => g (q y),
    fun x => by dsimp only; rw [hl', hl], fun y => by dsimp only; rw [hr, hr'],
    fun x y => by dsimp only; rw [ha, ha'], fun x y => by dsimp only; rw [hd', hd], rfl⟩

theorem LatticeEquivAt.normNat_eq (e : LatticeEquivAt L w M v) :
    L.normNat w = M.normNat v := by
  obtain ⟨_, _, _, _, _, hd, rfl⟩ := e
  exact (PreservesDot.normNat hd w).symm

private theorem rank_eq_of_le (e : LatticeEquiv L M) (h : n ≤ m) : n = m := by
  obtain ⟨f, g, _, hr, _, hd⟩ := e
  apply int_basis_full_rank (b := fun i => f (unitInt i)) h
  refine ⟨1, Nat.one_pos, fun y => ⟨g y, ?_⟩⟩
  rw [← PreservesDot.map_basis hd, hr]
  funext i; simp [smulInt]

theorem LatticeEquiv.rank_eq (e : LatticeEquiv L M) : n = m := by
  rcases Nat.le_total n m with h | h
  · exact rank_eq_of_le e h
  · exact (rank_eq_of_le e.symm h).symm

/-- Rational extension by the images of the coordinate vectors. -/
def extendRat (f : IntVec n → IntVec m) (x : RatVec n) : RatVec m :=
  fun j => sumFinRat fun i => (f (unitInt i) j : Rat) * x i

theorem extendRat_smul (f : IntVec n → IntVec m) (c : Rat) (x : RatVec n) :
    extendRat f (smulRat c x) = smulRat c (extendRat f x) := by
  funext j
  unfold extendRat smulRat
  rw [← sumFinRat_mul_left]
  exact sumFinRat_congr fun _ => by grind

private theorem scale_integral (x : RatVec n) :
    ∃ (q : Rat) (v : IntVec n), x = smulRat q (ofInt v) := by
  obtain ⟨d, v, hd, he⟩ := clear_denoms x
  refine ⟨(d : Rat)⁻¹, v, ?_⟩
  rw [← he]
  funext i
  simp only [smulRat, ← Rat.mul_assoc, Rat.inv_mul_cancel _ (rat_natCast_ne_zero
    (Nat.ne_of_gt hd)), Rat.one_mul]

namespace PreservesDot

variable (hf : PreservesDot L M f)

include hf

theorem extend_ofInt (x : IntVec n) : extendRat f (ofInt x) = ofInt (f x) := by
  rw [hf.map_basis]
  funext j
  unfold extendRat ofInt linCombInt
  rw [sumFinInt_cast_rat]
  exact sumFinRat_congr fun i => by rw [Rat.intCast_mul, Rat.mul_comm]

theorem extend_dot (x y : RatVec n) :
    M.dotQ (extendRat f x) (extendRat f y) = L.dotQ x y := by
  obtain ⟨p, a, rfl⟩ := scale_integral x
  obtain ⟨q, b, rfl⟩ := scale_integral y
  rw [extendRat_smul, extendRat_smul, hf.extend_ofInt, hf.extend_ofInt]
  have h : M.bilin.dot (ofInt (f a)) (ofInt (f b)) = L.bilin.dot (ofInt a) (ofInt b) := by
    change M.dotQ _ _ = L.dotQ _ _
    rw [M.dotQ_ofInt, L.dotQ_ofInt, hf]
  unfold dotQ
  rw [M.bilin.dot_smul_left, M.bilin.dot_smul_right,
    L.bilin.dot_smul_left, L.bilin.dot_smul_right, h]

theorem extend_norm (x : RatVec n) :
    M.normQ (extendRat f x) = L.normQ x := hf.extend_dot x x

theorem extend_inverse (hg : PreservesDot M L g) (hl : ∀ x, g (f x) = x) (x : RatVec n) :
    extendRat g (extendRat f x) = x := by
  obtain ⟨q, a, rfl⟩ := scale_integral x
  rw [extendRat_smul, extendRat_smul, hf.extend_ofInt, hg.extend_ofInt, hl]

theorem extend_dual (hs : Function.Surjective f) {x : RatVec n} (hx : L.DualMem x) :
    M.DualMem (extendRat f x) := by
  intro y
  obtain ⟨z, rfl⟩ := hs y
  rw [← hf.extend_ofInt, hf.extend_dot]
  exact hx z

theorem extend_char (hs : Function.Surjective f) {x : RatVec n} (hx : L.IsCharCovector x) :
    M.IsCharCovector (extendRat f x) := by
  refine ⟨hf.extend_dual hs hx.1, fun y => ?_⟩
  obtain ⟨z, rfl⟩ := hs y
  rw [← hf.extend_ofInt, hf.extend_dot, hf.norm]
  exact hx.2 z

theorem preimage_subgroup {S : IntVec m → Prop} (hS : IsIntSubgroup S) :
    IsIntSubgroup fun x => S (f x) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hf.map_zero]; exact hS.zero_mem
  · intro x y hx hy
    rw [hf.map_add]; exact hS.add_mem hx hy
  · intro x hx
    rw [hf.map_neg]; exact hS.neg_mem hx

end PreservesDot

theorem GeneratedUpTo.image {D : Nat} (h : L.GeneratedUpTo D) (hf : PreservesDot L M f)
    {S : IntVec m → Prop} (hS : IsIntSubgroup S) (hs : ∀ v, M.normNat v ≤ D → S v)
    (x : IntVec n) : S (f x) :=
  h _ (hf.preimage_subgroup hS) (fun u hu => hs _ (by rw [hf.normNat]; exact hu)) x

namespace LatticeEquiv

private theorem charMin_le_of_equiv (e : LatticeEquiv L M) : M.charMin ≤ L.charMin := by
  obtain ⟨f, g, _, hr, _, hd⟩ := e
  have hf : PreservesDot L M f := hd
  obtain ⟨x, hx, hn⟩ := L.exists_charMin_witness
  rw [← hn, ← hf.extend_norm]
  exact M.charMin_le (hf.extend_char (fun y => ⟨g y, hr y⟩) hx)

theorem charMin_eq (e : LatticeEquiv L M) : L.charMin = M.charMin :=
  Rat.le_antisymm (charMin_le_of_equiv e.symm) (charMin_le_of_equiv e)

private theorem unimodular (e : LatticeEquiv L M) (hL : L.IsUnimodular) :
    M.IsUnimodular := by
  obtain ⟨f, g, hl, hr, _, hd⟩ := e
  have hf : PreservesDot L M f := hd
  have hg := hf.inverse hr
  intro x hx
  obtain ⟨u, hu⟩ := hL _ (hg.extend_dual (fun x => ⟨f x, hl x⟩) hx)
  exact ⟨f u, by rw [← hf.extend_ofInt, ← hu, hg.extend_inverse hf hr]⟩

theorem isUnimodular_iff (e : LatticeEquiv L M) : L.IsUnimodular ↔ M.IsUnimodular :=
  ⟨unimodular e, unimodular e.symm⟩

private theorem generated {D : Nat} (e : LatticeEquiv L M) (hL : L.GeneratedUpTo D) :
    M.GeneratedUpTo D := by
  obtain ⟨f, g, _, hr, _, hd⟩ := e
  intro S hS hs v
  rw [← hr v]
  exact hL.image (f := f) hd hS hs _

theorem generatedUpTo_iff (e : LatticeEquiv L M) (D : Nat) :
    L.GeneratedUpTo D ↔ M.GeneratedUpTo D := ⟨generated e, generated e.symm⟩

private theorem no_units (e : LatticeEquiv L M) (hL : ∀ v, ¬L.IsUnit v) :
    ∀ v, ¬M.IsUnit v := by
  obtain ⟨f, g, _, hr, _, hd⟩ := e
  intro v hv
  apply hL (g v)
  unfold IsUnit
  rw [← PreservesDot.norm hd, hr]
  exact hv

theorem no_units_iff (e : LatticeEquiv L M) :
    (∀ v, ¬L.IsUnit v) ↔ ∀ v, ¬M.IsUnit v := ⟨no_units e, no_units e.symm⟩

end LatticeEquiv

end FJ.Lattices.LongShadows.IntLattice
