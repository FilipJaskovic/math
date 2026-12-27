import FJ.Lattices.LongShadows.AxisBasic

/-!
# Transporting a leading list through a projection

Only the pivot must be nonintegral. In particular these results also
apply during successive projections when other unit parts are present.
-/
namespace FJ.Lattices.LongShadows.IntLattice

open Classical

variable {m n : Nat} {L : IntLattice n} {a b w : IntVec n}
  {v : RatVec n} {ξ : SignChar n}

private theorem sub_zero_rat (x : Rat) : x - 0 = x := by grind

namespace ProjectStep

variable (P : L.ProjectStep a b w v ξ)

/-- The projection takes the span of the old lifts into the span of the new ones. -/
theorem proj_mem_U {x : RatVec n} (hx : L.U w x) : P.M.U P.W (P.proj x) := by
  refine hx (fun z => P.M.U P.W (P.proj z)) ?_ ?_
  · constructor
    · have hzero : P.proj (zeroRat n) = zeroRat P.r := by
        rw [← P.emb_zero, P.proj_emb]
      rw [hzero]
      exact (P.M.isSubspace_U P.W).zero_mem
    · intro u y hu hy
      rw [P.proj_add]
      exact (P.M.isSubspace_U P.W).add_mem hu hy
    · intro c y hy
      rw [P.proj_smul]
      exact (P.M.isSubspace_U P.W).smul_mem _ hy
  · intro y hy
    obtain ⟨z, hz, he⟩ := P.w_surj y hy
    rw [he]
    exact P.M.U_of_lift hz

/-- Projecting to the span of the lifts commutes with removal of a pivot
in that span. -/
theorem proj_projU (hv : L.U w v) (x : RatVec n) :
    P.M.projU P.W (P.proj x) = P.proj (L.projU w x) := by
  apply P.M.U_ext_lifts (P.M.projU_mem _ _) (P.proj_mem_U (L.projU_mem _ _))
  intro y hy
  rw [P.M.projU_dot _ (P.M.U_of_lift hy)]
  obtain ⟨z, hz, he⟩ := (P.w_bij y).mp hy
  rw [← he, P.proj_dot, P.proj_dot, L.projU_dot _ (L.U_of_lift hz), L.projU_dot _ hv]

/-- Points perpendicular to the pivot are unchanged in the embedded lattice. -/
theorem orth_image {x : IntVec n} (hx : L.dotQ (ofInt x) v = 0) :
    ∃ y, P.emb (ofInt y) = ofInt x := by
  refine (P.image _).mpr ⟨hx, x, 0, ?_⟩
  funext j
  simp [addRat, smulRat, Rat.add_zero]

theorem first_orth {c x : IntVec n} {d y : IntVec P.r} (hc : P.emb (ofInt d) = ofInt c)
    (hx : L.FirstLayer c w x) (hy : P.emb (ofInt y) = ofInt x) :
    P.M.FirstLayer d P.W y := by
  have ho : L.dotQ (ofInt x) v = 0 := hy ▸ P.emb_orth (ofInt y)
  constructor
  · apply Rat.intCast_inj.mp
    change (P.M.dotI (addInt d P.W) y : Rat) = (P.M.dotI y y : Rat)
    rw [← P.M.dotQ_ofInt, ← P.M.dotQ_ofInt, ← P.emb_dot, ← P.emb_dot,
      ofInt_add, P.emb_add, hc, hy, P.emb_W, L.dotQ_add_left, L.dotQ_sub_left,
      L.dotQ_comm v, ho, sub_zero_rat, ← L.dotQ_add_left, ← ofInt_add,
      L.dotQ_ofInt, L.dotQ_ofInt]
    exact congrArg (fun z : Int => (z : Rat)) hx.1
  · apply Rat.intCast_inj.mp
    rw [← P.M.dotQ_ofInt, ← P.emb_dot, hy, P.emb_W, L.dotQ_sub_right,
      ho, sub_zero_rat, L.dotQ_ofInt, hx.2]

end ProjectStep

namespace LeadingList

variable (T : L.LeadingList a b w (m+1)) (i : Fin (m+1))
  (P : L.ProjectStep a b w (T.f i) ξ)

/-- The new signed product is exactly the original product with its pivot deleted. -/
theorem project_moment (ho : ∀ j, j ≠ i → L.dotQ (T.f j) (T.f i) = 0) :
    sumListRat ((P.M.shortestLifts P.W).map fun x =>
      P.M.ordinarySign P.W x * finProdRat (fun j =>
        P.M.dotQ (P.proj (T.f (finSuccAbove i j))) (ofInt x))) ≠ 0 := by
  let g : RatVec P.r → Rat := fun y =>
    finProdRat (fun j => P.M.dotQ (P.proj (T.f (finSuccAbove i j))) y)
  change sumListRat ((P.M.shortestLifts P.W).map fun x =>
    P.M.ordinarySign P.W x * g (ofInt x)) ≠ 0
  rw [P.w_sum g]
  intro hz
  apply T.moment
  refine Eq.trans (sumListRat_map_congr _ ?_) hz
  intro x _
  rw [axis_prod_skip i, L.dotQ_comm (ofInt x), Rat.mul_assoc]
  have h : g (P.proj (ofInt x)) =
      finProdRat (fun j => L.dotQ (T.f (finSuccAbove i j)) (ofInt x)) := by
    apply congrArg finProdRat
    funext j
    rw [P.proj_dot, ho _ (finSuccAbove_ne i j), Rat.zero_mul, sub_zero_rat]
  rw [h]

/-- One step preserves the ordinary loss and carries the remaining
representatives to a leading list. -/
theorem project_list (ho : ∀ j, j ≠ i → L.dotQ (T.f j) (T.f i) = 0) :
    P.M.loss P.W = L.loss w ∧ ∃ S : P.M.LeadingList P.A P.B P.W m,
      ∀ j, S.f j = P.proj (T.f (finSuccAbove i j)) := by
  let k := finSuccAbove i
  have hp (j : Fin m) : ∃ y, P.emb (ofInt y) = ofInt (T.p (k j)) := by
    apply P.orth_image
    rw [T.p_dot _ (T.f_mem i), ho _ (finSuccAbove_ne i j)]
  have hq (j : Fin m) : ∃ y, P.emb (ofInt y) = ofInt (T.q (k j)) := by
    apply P.orth_image
    rw [T.q_dot _ (T.f_mem i), ho _ (finSuccAbove_ne i j)]
  let p := fun j => choose (hp j)
  let q := fun j => choose (hq j)
  have ep (j : Fin m) : P.emb (ofInt (p j)) = ofInt (T.p (k j)) := choose_spec (hp j)
  have eq (j : Fin m) : P.emb (ofInt (q j)) = ofInt (T.q (k j)) := choose_spec (hq j)
  have hm := T.project_moment i P ho
  have hs : m = P.M.sigma P.W := by
    have := P.M.sigma_le_of_axis_moment P.ha.right_shortest _ hm
    have := P.w_sigma
    have := T.length_eq
    omega
  constructor
  · have := P.norm
    have := T.length_eq
    unfold loss
    omega
  refine ⟨⟨P.ha, P.hb, P.hab, P.hshort, hs, p, q, fun j => P.proj (T.f (k j)),
    fun j => P.first_orth P.emb_A (T.p_first _) (ep j),
    fun j => P.first_orth P.emb_B (T.q_first _) (eq j), ?_, ?_, ?_, hm⟩, fun j => rfl⟩
  · intro j
    apply Rat.intCast_inj.mp
    rw [← P.M.dotQ_ofInt, ← P.emb_dot, ep, eq, L.dotQ_ofInt, T.matched]
  · intro j
    rw [← P.proj_emb (ofInt (p j)), ep, P.proj_projU (T.f_mem i), T.p_proj]
  · intro j
    rw [← P.proj_emb (ofInt (q j)), eq, P.proj_projU (T.f_mem i), T.q_proj]

end LeadingList
end FJ.Lattices.LongShadows.IntLattice
