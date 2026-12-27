import FJ.Lattices.LongShadows.TransferGraph
import FJ.Lattices.LongShadows.SplitProperties

/-!
# Passing from rows to ordinary lattice coordinates

The orthogonal power in the lattice library is an iterated binary sum.
Reading off its blocks identifies the graph pairing with that Gram form.
A self-dual subgroup containing the base is automatically discrete.
-/

namespace FJ.Lattices.LongShadows.Transfer

open Rows

variable {n k m r D : Nat} {L : IntLattice n}

/-- Read off the k summands of the orthogonal power. -/
def unpack (n : Nat) : (k : Nat) → RatVec (n*k) → Rows k n
  | 0, _ => zero 0 n
  | k+1, x => Fin.lastCases (motive := fun _ => RatVec n)
      (right (k := n*k) (l := n) x) (unpack n k (left (k := n*k) (l := n) x))

theorem unpack_last (x : RatVec (n*k+n)) :
    unpack n (k+1) x (Fin.last k) = right x := by
  rw [unpack, Fin.lastCases_last]

theorem unpack_castSucc (x : RatVec (n*k+n)) (i : Fin k) :
    unpack n (k+1) x i.castSucc = unpack n k (left x) i := by
  rw [unpack, Fin.lastCases_castSucc]

theorem unpack_onto (p : Rows k n) : ∃ x : RatVec (n*k), unpack n k x = p := by
  induction k with
  | zero => exact ⟨zeroRat 0, funext fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨x, hx⟩ := ih (fun i => p i.castSucc)
    refine ⟨join x (p (Fin.last k)), ?_⟩
    funext j
    refine Fin.lastCases (motive := fun j =>
      unpack n (k+1) (join x (p (Fin.last k))) j = p j) ?_ ?_ j
    · rw [unpack_last, right_join]
    · intro i
      rw [unpack_castSucc, left_join, hx]

theorem unpack_dot (L : IntLattice n) (k : Nat) (x y : RatVec (n*k)) :
    dot L (unpack n k x) (unpack n k y) = (L.orthPow k).dotQ x y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [IntLattice.orthPow, IntLattice.dotQ_orthSum, ← ih]
    unfold dot
    rw [sumFinRat_succ_last]
    simp only [unpack_last, unpack_castSucc]

theorem whole_split {x : RatVec (n+m)} :
    Whole x ↔ Whole (left x) ∧ Whole (right x) := by
  exact ⟨fun h => ⟨fun i => h (Fin.castAdd m i), fun i => h (Fin.natAdd n i)⟩,
    fun h j => Fin.addCases (motive := fun j => Integral (x j)) h.1 h.2 j⟩

theorem unpack_base (x : RatVec (n*k)) : Base (unpack n k x) ↔ Whole x := by
  induction k with
  | zero => exact ⟨fun _ i => i.elim0, fun _ i => i.elim0⟩
  | succ k ih =>
    rw [whole_split (n := n*k) (m := n), ← ih]
    constructor
    · intro h
      exact ⟨fun i => (unpack_castSucc x i) ▸ h i.castSucc, (unpack_last x) ▸ h (Fin.last k)⟩
    · rintro ⟨hl, hr⟩ i
      refine Fin.lastCases (motive := fun j => Whole (unpack n (k+1) x j)) ?_ ?_ i
      · rw [unpack_last]; exact hr
      · intro j; rw [unpack_castSucc]; exact hl j

/-- A self-dual extension in the rational span of the given lattice. -/
structure Extension (L : IntLattice n) (D : Nat) (T : RatVec n → Prop) : Prop where
  base : ∀ {x}, Whole x → T x
  selfdual : ∀ x, (∀ y, T y → Integral (L.dotQ x y)) ↔ T x
  short : ∀ {x}, T x → L.normQ x ≤ D → Whole x

theorem Glue.extension {S : Rows k n → Prop} (h : Glue L D S) :
    Extension (L.orthPow k) D (fun x => S (unpack n k x)) := by
  refine ⟨fun hx => h.base ((unpack_base _).mpr hx), fun x => ?_, ?_⟩
  · constructor
    · intro ht
      apply (h.selfdual _).mp
      intro q hq
      obtain ⟨y, rfl⟩ := unpack_onto q
      rw [unpack_dot]
      exact ht y hq
    · intro hx y hy
      rw [← unpack_dot]
      exact h.integral hx hy
  · intro x hx hD
    apply (unpack_base _).mp
    apply h.short hx
    rw [unpack_dot]
    exact hD

variable {T : RatVec n → Prop}

theorem Extension.dual (h : Extension L D T) {x : RatVec n} (hx : T x) : L.DualMem x :=
  fun v => (h.selfdual _).mpr hx _ (h.base (Whole.of_int v))

theorem Extension.integral (h : Extension L D T) {x y : RatVec n} (hx : T x) (hy : T y) :
    Integral (L.dotQ x y) :=
  (h.selfdual _).mpr hx _ hy

theorem Extension.add (h : Extension L D T) {x y : RatVec n} (hx : T x) (hy : T y) :
    T (addRat x y) := by
  apply (h.selfdual _).mp
  intro z hz
  unfold IntLattice.dotQ
  rw [L.bilin.dot_add_left]
  exact (h.integral hx hz).add (h.integral hy hz)

theorem Extension.neg (h : Extension L D T) {x : RatVec n} (hx : T x) : T (negRat x) := by
  apply (h.selfdual _).mp
  intro z hz
  unfold IntLattice.dotQ
  rw [L.bilin.dot_neg_left]
  exact (h.integral hx hz).neg

/-! ### Realizing a self-dual subgroup as a full-rank unimodular lattice -/

open IntLattice

/-- An isometric parametrization of the extension in the ambient space. -/
structure Coordinates (L : IntLattice n) (T : RatVec n → Prop)
    (U : IntLattice r) (F : IntVec r → RatVec n) : Prop where
  range : ∀ x, T x ↔ ∃ v, F v = x
  pair : ∀ u v, L.dotQ (F u) (F v) = (U.dotI u v : Rat)
  inj : ∀ u v, F u = F v → u = v

variable {U : IntLattice r} {F : IntVec r → RatVec n}

/-- Clearing a single denominator extends the isometry to each rational vector. -/
theorem Coordinates.lift (h : Coordinates L T U F) (x : RatVec r) :
    ∃ y : RatVec n, (∀ v, L.dotQ y (F v) = U.dotQ x (ofInt v)) ∧ L.normQ y = U.normQ x := by
  obtain ⟨d, u, hd, hu⟩ := clear_denoms x
  let c := (d : Rat)⁻¹
  have he : x = smulRat c (ofInt u) := by
    rw [← hu]
    funext j
    simp only [smulRat, c, ← Rat.mul_assoc, Rat.inv_mul_cancel _ (rat_natCast_ne_zero
      (Nat.ne_of_gt hd)), Rat.one_mul]
  rw [he]
  refine ⟨smulRat c (F u), ?_, ?_⟩
  · intro v
    unfold IntLattice.dotQ
    rw [L.bilin.dot_smul_left, U.bilin.dot_smul_left]
    exact congrArg (c * ·) ((h.pair u v).trans (U.dotQ_ofInt u v).symm)
  · unfold IntLattice.normQ
    rw [L.bilin.qform_smul, U.bilin.qform_smul]
    exact congrArg (c * c * ·) ((h.pair u u).trans (U.normQ_ofInt u).symm)

theorem Coordinates.unimodular (h : Coordinates L T U F) (ht : Extension L D T) :
    U.IsUnimodular := by
  intro x hx
  obtain ⟨y, hy, _⟩ := h.lift x
  have hmem : T y := by
    apply (ht.selfdual _).mp
    intro z hz
    obtain ⟨v, rfl⟩ := (h.range _).mp hz
    rw [hy]
    exact hx v
  obtain ⟨u, rfl⟩ := (h.range _).mp hmem
  have hp : ∀ v, U.dotQ x (ofInt v) = U.dotQ (ofInt u) (ofInt v) := by
    intro v
    rw [← hy, h.pair, U.dotQ_ofInt]
  refine ⟨u, ?_⟩
  calc
    x = fun j => sumFinRat fun i =>
        U.dotQ x (ofInt (unitInt i)) * U.dualBasisVec i j := U.dual_coords_expand _
    _ = fun j => sumFinRat fun i =>
        U.dotQ (ofInt u) (ofInt (unitInt i)) * U.dualBasisVec i j := by
      funext j; exact sumFinRat_congr fun _ => by rw [hp]
    _ = ofInt u := (U.dual_coords_expand _).symm

/-- Restricting a characteristic covector gives one of the same norm on the base. -/
theorem Coordinates.charMin_le (h : Coordinates L T U F) (ht : Extension L D T) :
    L.charMin ≤ U.charMin := by
  obtain ⟨x, hx, hn⟩ := U.exists_charMin_witness
  obtain ⟨y, hy, hnorm⟩ := h.lift x
  have he : ∀ v, ∃ u, F u = ofInt v :=
    fun v => (h.range _).mp (ht.base (Whole.of_int v))
  rw [← hn, ← hnorm]
  apply L.charMin_le
  constructor
  · intro v
    obtain ⟨u, hu⟩ := he v
    rw [← hu, hy]
    exact hx.1 u
  · intro v
    obtain ⟨u, hu⟩ := he v
    have eq : (L.normI v : Rat) = U.normI u := by
      rw [← L.normQ_ofInt, ← hu]
      exact h.pair u u
    rw [eq, ← hu, hy]
    exact hx.2 u

/-- The basis of the original lattice maps isometrically into the new one. -/
theorem Coordinates.inclusion (h : Coordinates L T U F) (ht : Extension L D T) :
    ∃ e : IntVec n → IntVec r, PreservesDot L U e ∧
      ∀ u, U.normNat u ≤ D → ∃ v, e v = u := by
  have he : ∀ v, ∃ u, F u = ofInt v :=
    fun v => (h.range _).mp (ht.base (Whole.of_int v))
  let e v := Classical.choose (he v)
  have heq : ∀ v, F (e v) = ofInt v := fun v => Classical.choose_spec (he v)
  refine ⟨e, ?_, ?_⟩
  · intro v w
    apply Rat.intCast_inj.mp
    rw [← h.pair, heq, heq, L.dotQ_ofInt]
  · intro u hu
    have hq : L.normQ (F u) ≤ D := by
      have hnorm : L.normQ (F u) = (U.normNat u : Rat) := by
        rw [← Rat.intCast_natCast, U.normNat_cast]
        exact h.pair _ _
      rw [hnorm]
      exact Rat.natCast_le_natCast.mpr hu
    obtain ⟨v, hv⟩ := (ht.short ((h.range _).mpr ⟨u, rfl⟩) hq).to_int
    exact ⟨v, h.inj _ _ ((heq _).trans hv.symm)⟩

theorem Extension.realize (ht : Extension L D T) :
    ∃ U : IntLattice n, U.IsUnimodular ∧ L.charMin ≤ U.charMin ∧
      ∃ e : IntVec n → IntVec n, PreservesDot L U e ∧
        ∀ u, U.normNat u ≤ D → ∃ v, e v = u := by
  obtain ⟨m, hm⟩ := exists_exponent L
  obtain ⟨r, U, F, hr, _, hF, _, hpair, hinj⟩ :=
    latticeOfDiscreteSubgroup L.bilin T (ht.base Whole.zero) ht.add ht.neg
      ⟨m, hm.pos, fun _ hx => (hm.clears (ht.dual hx)).to_int⟩ ht.integral
  have h : Coordinates L T U F := ⟨hF, hpair, hinj⟩
  obtain ⟨e, he, hs⟩ := h.inclusion ht
  have hrank := Nat.le_antisymm hr he.rank_le
  subst r
  exact ⟨U, h.unimodular ht, h.charMin_le ht, e, he, hs⟩

end FJ.Lattices.LongShadows.Transfer
