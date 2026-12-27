import FJ.Lattices.LongShadows.Lattice

/-!
# First layers and normalized tests

The span of the shortest lifts is a rational subspace. A normalized test
belongs to the external part alone. In particular its first-layer weights
have no parameter for the complementary part.
-/

namespace FJ.Lattices.LongShadows.IntLattice

open Classical

variable {n : Nat} (L : IntLattice n)

/-- The rational span of all shortest representatives, specified by its universal property. -/
def U (w : IntVec n) : RatSubspace n := fun z =>
  ∀ V : RatSubspace n, IsRatSubspace V →
    (∀ x ∈ L.shortestLifts w, V (ofInt x)) → V z

theorem isSubspace_U (w : IntVec n) : IsRatSubspace (L.U w) where
  zero_mem := fun _ h _ => h.zero_mem
  add_mem := fun hx hy V h hX => h.add_mem (hx V h hX) (hy V h hX)
  smul_mem := fun c {_} hx V h hX => h.smul_mem c (hx V h hX)

theorem U_of_lift {w x : IntVec n} (hx : x ∈ L.shortestLifts w) : L.U w (ofInt x) :=
  fun _ _ h => h x hx

theorem U_self (w : IntVec n) : L.U w (ofInt w) := L.U_of_lift (L.self_mem_shortestLifts w)

theorem U_of_part {w p : IntVec n} (hp : L.IsPart w p) : L.U w (ofInt p) := by
  have hx := L.U_of_lift (w := w) (x := subInt w (smulInt 2 p))
    (L.mem_shortestLifts.mpr ⟨⟨p, rfl⟩, L.part_to_lift_iff.mp hp⟩)
  have heq : smulRat (1/2) (subRat (ofInt w) (ofInt (subInt w (smulInt 2 p)))) = ofInt p := by
    funext j
    simp only [smulRat, subRat, ofInt, subInt, smulInt, Rat.intCast_sub, Rat.intCast_mul]
    grind
  rw [← heq]
  exact (L.isSubspace_U w).smul_mem _ ((L.isSubspace_U w).sub_mem (L.U_self w) hx)

/-- Orthogonal projection to the rational span of the shortest lifts. -/
noncomputable def projU (w : IntVec n) (x : RatVec n) : RatVec n :=
  projSubspace L.bilin (L.isSubspace_U w) x

theorem projU_mem (w : IntVec n) (x : RatVec n) : L.U w (L.projU w x) :=
  projSubspace_mem L.bilin (L.isSubspace_U w) x

theorem projU_eq_self {w : IntVec n} {x : RatVec n} (hx : L.U w x) : L.projU w x = x :=
  projSubspace_eq_self L.bilin (L.isSubspace_U w) hx

theorem projU_dot {w : IntVec n} (x : RatVec n) {y : RatVec n} (hy : L.U w y) :
    L.dotQ (L.projU w x) y = L.dotQ x y := by
  unfold projU dotQ
  rw [projSubspace_dot_self_adjoint, projSubspace_eq_self _ _ hy]

/-- A first-layer point of the family supplied by `a` at `w`. -/
def FirstLayer (a w p : IntVec n) : Prop :=
  L.IsPart (addInt a w) p ∧ L.dotI p w = 1

noncomputable def firstLayer (a w : IntVec n) : List (IntVec n) :=
  (L.partsOf (addInt a w)).filter fun p => decide (L.dotI p w = 1)

theorem mem_firstLayer {a w p : IntVec n} : p ∈ L.firstLayer a w ↔ L.FirstLayer a w p := by
  simp only [firstLayer, List.mem_filter, L.mem_partsOf, decide_eq_true_eq, FirstLayer]

theorem firstLayer_nodup (a w : IntVec n) : (L.firstLayer a w).Nodup :=
  (L.partsOf_nodup _).filter _

/-- A normalized signed-moment witness on the external span. -/
structure LayerTest (a : IntVec n) where
  Q : RatVec n → Rat
  poly : PolyFun n (L.sigma a) Q
  invariant : ∀ (x y : RatVec n), (∀ u, L.U a u → L.dotQ y u = 0) → Q (addRat x y) = Q x
  mass : sumListRat ((L.shortestLifts a).map fun x => L.ordinarySign a x * Q (ofInt x)) = 1

variable {L} {a : IntVec n}

/-- The measure on `X_(a+w)` defined by this test. -/
def LayerTest.measure (t : L.LayerTest a) (w v : IntVec n) : Rat :=
  L.ordinarySign (addInt a w) v * t.Q (ofInt v)

/-- First-layer weight. The sign accounts for the layer number one. -/
def LayerTest.weight (t : L.LayerTest a) (p : IntVec n) : Rat :=
  -((-1 : Rat) ^ L.normNat p * t.Q (ofInt (subInt a (smulInt 2 p))))

end FJ.Lattices.LongShadows.IntLattice
