import FJ.Lattices.LongShadows.BlocksBasic
import FJ.Lattices.LongShadows.SupportLaurent

/-!
# Flipping a relation

Reflect a shortest lift across the perpendicular complement of the selected
axes. On those axes its coordinates are signs. The signed sum of the axes
therefore differs from their unsigned sum by an integral vector. For a
relation this gives an involution of the lifts in the original lattice.
-/

namespace FJ.Lattices.LongShadows.IntLattice.Blocks

open Classical
open PairLaurent (parity parity_nat parity_sub)

variable {n : Nat} {L : IntLattice n} {a w x : IntVec n}
  {v : RatVec n} {s t : List (RatVec n)}

private def signed (L : IntLattice n) (s : List (RatVec n)) (x : IntVec n) : RatVec n :=
  fun i => sumListRat (s.map fun v => L.dotQ v (ofInt x) * v i)

private theorem signed_dot (L : IntLattice n) (s : List (RatVec n)) (x : IntVec n)
    (u : RatVec n) :
    L.dotQ (signed L s x) u = sumListRat (s.map fun v => L.dotQ v (ofInt x) * L.dotQ v u) := by
  apply Eq.trans (L.bilin.dot_list_sum_left s (fun v => smulRat (L.dotQ v (ofInt x)) v) u)
  exact sumListRat_map_congr s fun _ _ => L.dotQ_smul_left _ _ _

private def correction (L : IntLattice n) (s : List (RatVec n)) (x : IntVec n) : IntVec n :=
  fun i => (signed L s x i).num

private def reflect (L : IntLattice n) (s : List (RatVec n)) (x : IntVec n) : IntVec n :=
  subInt x (smulInt 2 (correction L s x))

namespace Geometry

variable (G : Geometry L a w)

include G

private theorem coord_signed (hs : Axes L a w s) (hv : Form L a w v) (x : IntVec n) :
    L.dotQ v (signed L s x) = if v ∈ s then L.dotQ v (ofInt x) else 0 := by
  rw [L.dotQ_comm, signed_dot]
  apply Eq.trans _ (sumListRat_map_single_eq s hs.nodup v (fun _ => L.dotQ v (ofInt x)))
  apply sumListRat_map_congr
  intro u hu
  rw [L.dotQ_comm u v, G.orth v u hv (hs.active u hu)]
  by_cases h : v = u <;> simp [h]

private theorem signed_spec (hs : Axes L a w s) (hx : x ∈ L.shortestLifts w) :
    L.dotQ (signed L s x) (ofInt x) = (s.length : Rat) ∧
    L.normQ (signed L s x) = (s.length : Rat) := by
  constructor
  · rw [signed_dot, sumListRat_map_congr s (g := fun _ => 1) (fun u hu => by
      rcases (hs.active u hu).form.sign G.ha hx with h | h <;> rw [h] <;> grind),
      sumListRat_map_const, Rat.mul_one]
  · change L.dotQ (signed L s x) (signed L s x) = _
    rw [signed_dot, sumListRat_map_congr s (g := fun _ => 1) (fun u hu => by
      have hv := (hs.active u hu).form
      rw [G.coord_signed hs hv, if_pos hu]
      rcases hv.sign G.ha hx with h | h <;> rw [h] <;> grind),
      sumListRat_map_const, Rat.mul_one]

private theorem signed_difference (hs : ∀ v ∈ s, Active L a w v)
    (hx : x ∈ L.shortestLifts w) :
    ∃ z, ofInt z = subRat (signed L s x) (total s) := by
  induction s with
  | nil =>
    refine ⟨zeroInt n, ?_⟩
    funext j
    simp [signed, total, zeroInt, ofInt, subRat, Rat.sub_self]
  | cons v s ih =>
    have hv := hs v (by simp)
    obtain ⟨y, hy⟩ := ih (fun u hu => hs u (List.mem_cons_of_mem _ hu))
    rcases hv.form.sign G.ha hx with h | h
    · refine ⟨y, ?_⟩
      rw [hy]
      funext j
      simp only [signed, total, subRat, List.map_cons, sumListRat_cons, h]
      grind
    · obtain ⟨z, hz⟩ := G.double v hv
      refine ⟨subInt y z, ?_⟩
      rw [ofInt_sub, hy, hz]
      funext j
      simp only [signed, total, subRat, smulRat, List.map_cons, sumListRat_cons, h]
      grind

private theorem correction_spec (hs : Axes L a w s) (hr : Rel s)
    (hx : x ∈ L.shortestLifts w) :
    ofInt (correction L s x) = signed L s x := by
  obtain ⟨y, hy⟩ := G.signed_difference hs.active hx
  obtain ⟨z, hz⟩ := hr
  have he : signed L s x = ofInt (addInt y z) := by
    rw [ofInt_add, hy, hz]
    funext j
    simp only [addRat, subRat]
    grind
  unfold correction
  rw [he]
  rfl

private theorem correction_norm (hs : Axes L a w s) (hr : Rel s)
    (hx : x ∈ L.shortestLifts w) : L.normNat (correction L s x) = s.length := by
  apply Rat.natCast_inj.mp
  rw [← norm_cast, G.correction_spec hs hr hx]
  exact (G.signed_spec hs hx).2

private theorem reflect_mem (hs : Axes L a w s) (hr : Rel s)
    (hx : x ∈ L.shortestLifts w) : reflect L s x ∈ L.shortestLifts w := by
  obtain ⟨hm, hn⟩ := L.mem_shortestLifts.mp hx
  refine L.mem_shortestLifts.mpr ⟨hm.trans ⟨correction L s x, rfl⟩, ?_⟩
  have hpart : L.IsPart x (correction L s x) := by
    apply Rat.intCast_inj.mp
    rw [L.dotI_comm, ← L.dotQ_ofInt, ← L.normQ_ofInt, G.correction_spec hs hr hx]
    exact (G.signed_spec hs hx).1.trans (G.signed_spec hs hx).2.symm
  exact (L.part_to_lift_iff.mp hpart).trans hn

private theorem coord_reflect (hs : Axes L a w s) (hr : Rel s)
    (hx : x ∈ L.shortestLifts w) (hv : Form L a w v) :
    L.dotQ v (ofInt (reflect L s x)) =
      if v ∈ s then -L.dotQ v (ofInt x) else L.dotQ v (ofInt x) := by
  rw [reflect, ofInt_sub, ofInt_smul, G.correction_spec hs hr hx,
    L.dotQ_sub_right, L.dotQ_smul_right, G.coord_signed hs hv]
  split <;> grind

private theorem reflect_twice (hs : Axes L a w s) (hr : Rel s)
    (hx : x ∈ L.shortestLifts w) : reflect L s (reflect L s x) = x := by
  have he : signed L s (reflect L s x) = negRat (signed L s x) := by
    funext j
    unfold signed negRat
    rw [← sumListRat_map_neg]
    apply sumListRat_map_congr
    intro v hv
    rw [G.coord_reflect hs hr hx (hs.active v hv).form, if_pos hv, Rat.neg_mul]
  have hc : correction L s (reflect L s x) = negInt (correction L s x) := by
    apply ofInt_inj
    rw [G.correction_spec hs hr (G.reflect_mem hs hr hx), ofInt_neg, G.correction_spec hs hr hx, he]
  change subInt _ (smulInt 2 (correction L s (reflect L s x))) = x
  rw [hc]
  funext j
  simp only [reflect, subInt, smulInt, negInt]
  omega

private theorem reflect_sign (hs : Axes L a w s) (hr : Rel s) (hx : x ∈ L.shortestLifts w) :
    L.ordinarySign w (reflect L s x) = (-1 : Rat) ^ s.length * L.ordinarySign w x := by
  have hn := G.correction_norm hs hr hx
  obtain ⟨p, rfl⟩ := (L.mem_shortestLifts.mp hx).1
  let z := correction L s (subInt w (smulInt 2 p))
  have he : reflect L s (subInt w (smulInt 2 p)) = subInt w (smulInt 2 (addInt p z)) := by
    funext j
    simp only [reflect, subInt, smulInt, addInt, z]
    omega
  rw [he, L.ordinarySign_part, L.ordinarySign_part, ← parity_sub, ← parity_nat]
  change L.normNat z = s.length at hn
  have hn' := L.normNat_cast (addInt p z)
  rw [L.normI_add, ← L.normNat_cast p, ← L.normNat_cast z, hn] at hn'
  unfold parity
  split <;> split <;> first | rfl | omega

private theorem reflect_product (hs : Axes L a w s) (hr : Rel s)
    (hx : x ∈ L.shortestLifts w) (ht : ∀ v ∈ t, Form L a w v) :
    product L t (reflect L s x) =
      (-1 : Rat) ^ (t.filter fun v => decide (v ∈ s)).length * product L t x := by
  unfold product
  induction t with
  | nil => simp
  | cons v t ih =>
    have hi := ih fun u hu => ht u (List.mem_cons_of_mem _ hu)
    simp only [List.map_cons, List.prod_cons, hi, List.filter_cons,
      G.coord_reflect hs hr hx (ht v (by simp))]
    by_cases h : v ∈ s <;> simp [h, Rat.pow_succ] <;> grind

/-- A nonzero leading moment forces the unselected part of every relation
to have even size. -/
theorem flip (hs : Axes L a w s) (hr : Rel s) (ht : Lead L a w t) (hn : t.Nodup) :
    (s.filter fun v => decide (v ∉ t)).length % 2 = 0 := by
  apply Classical.byContradiction
  intro hodd
  have hp : (s.filter fun v => decide (v ∈ t)).Perm (t.filter fun v => decide (v ∈ s)) := by
    apply (List.perm_ext_iff_of_nodup (hs.nodup.filter _) (hn.filter _)).mpr
    intro v
    simp [and_comm]
  have hc := (List.filter_append_perm (fun v => decide (v ∈ t)) s).length_eq
  rw [List.length_append, hp.length_eq] at hc
  simp only [← decide_not] at hc
  have hsign : (-1 : Rat) ^ s.length * (-1 : Rat) ^ (t.filter fun v => decide (v ∈ s)).length = -1 := by
    rw [← parity_sub]
    exact if_neg (by omega)
  let f := fun y => L.ordinarySign w y * product L t y
  have he : moment L w t = -moment L w t := by
    change sumListRat ((L.shortestLifts w).map f) = -sumListRat ((L.shortestLifts w).map f)
    rw [← sumListRat_map_neg]
    apply sumListRat_map_bij _ _ (L.shortestLifts_nodup _) (L.shortestLifts_nodup _)
      (reflect L s) (reflect L s)
      (fun _ => G.reflect_mem hs hr) (fun _ => G.reflect_mem hs hr)
      (fun _ => G.reflect_twice hs hr) (fun _ => G.reflect_twice hs hr)
    intro x hx
    unfold f
    rw [G.reflect_sign hs hr hx, G.reflect_product hs hr hx ht.form]
    grind
  exact ht.moment_ne (by grind)

end Geometry
end FJ.Lattices.LongShadows.IntLattice.Blocks
