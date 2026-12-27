import FJ.Lattices.LongShadows.BlocksMoments
import FJ.Lattices.LongShadows.SupportLaurent

/-!
# A selector off a set of active axes

The distance remaining after deleting some sign coordinates is the norm
of the part minus the number of its deleted bits. It is an integer between
zero and the remaining squared radius. As a function of the lift it is
affine, so the selector of the zero fiber has just the required degree.
-/

namespace FJ.Lattices.LongShadows.IntLattice.Blocks

open Classical

variable {n : Nat} {L : IntLattice n} {a w p x : IntVec n}
  {D : List (RatVec n)} {u : RatVec n}

/-- Axes where the bit of a part is one. -/
def chosen (L : IntLattice n) (D : List (RatVec n)) (p : IntVec n) :=
  D.filter fun v => decide (L.dotQ v (ofInt p) = 1)

/-- The reference vector after deleting the selected coordinates. -/
def remaining (D : List (RatVec n)) (w : IntVec n) := subRat (ofInt w) (total D)

theorem Axes.chosen_axes (hD : Axes L a w D) (p : IntVec n) :
    Axes L a w (chosen L D p) :=
  hD.filter _

private theorem chosen_dot (L : IntLattice n) (D : List (RatVec n)) (p : IntVec n) :
    L.dotQ (total (chosen L D p)) (ofInt p) = ((chosen L D p).length : Rat) := by
  rw [total_dot, sumListRat_map_congr (chosen L D p) (f := fun u => L.dotQ u (ofInt p))
    (g := fun _ => 1) (fun v hv =>
    of_decide_eq_true (List.mem_filter.mp hv).2), sumListRat_map_const, Rat.mul_one]

namespace Geometry

variable (G : Geometry L a w)

include G

theorem total_dot_part (hD : Axes L a w D) (hp : L.IsPart w p) :
    L.dotQ (total D) (ofInt p) = ((chosen L D p).length : Rat) := by
  rw [total_dot]
  induction D with
  | nil => rfl
  | cons v D ih =>
    have hv := (hD.active v (by simp)).form.bit G.ha hp
    have hs : Axes L a w D := ⟨(List.nodup_cons.mp hD.nodup).2,
      fun u hu => hD.active u (List.mem_cons_of_mem _ hu)⟩
    rw [List.map_cons, sumListRat_cons, ih hs]
    rcases hv with h | h <;> simp [chosen, h, Rat.natCast_add] <;> grind

/-- The selected bits cannot exhaust more than the norm of the part. -/
theorem chosen_length (hD : Axes L a w D) (p : IntVec n) :
    (chosen L D p).length ≤ L.normNat p := by
  have hn := norm_nonneg L (subRat (ofInt p) (total (chosen L D p)))
  rw [norm_sub, norm_cast, G.norm_total (hD.chosen_axes p), L.dotQ_comm, chosen_dot] at hn
  apply Rat.natCast_le_natCast.mp
  grind

/-- Equality in the bound on selected bits leaves no orthogonal component. -/
theorem eq_chosen (hD : Axes L a w D) (he : L.normNat p = (chosen L D p).length) :
    ofInt p = total (chosen L D p) := by
  have hn : L.normQ (subRat (ofInt p) (total (chosen L D p))) = 0 := by
    rw [norm_sub, norm_cast, G.norm_total (hD.chosen_axes p), L.dotQ_comm, chosen_dot, he]
    grind
  have hz := (L.bilin.qform_eq_zero_iff _).mp hn
  funext j
  have hj : ofInt p j - total (chosen L D p) j = 0 := congrFun hz j
  grind

theorem remaining_orth (hD : Axes L a w D) (v : RatVec n) (hv : v ∈ D) :
    L.dotQ v (remaining D w) = 0 := by
  have hf := (hD.active v hv).form
  rw [remaining, L.dotQ_sub_right, hf.dot_w, G.coord_total hD hf, if_pos hv, Rat.sub_self]

private theorem remaining_distance (hD : Axes L a w D) (hp : L.IsPart w p)
    {m : Nat} (hm : D.length + m = L.normNat w) :
    ∃ d : Nat, d ≤ m ∧ (chosen L D p).length + d = L.normNat p ∧
      L.dotQ (remaining D w) (ofInt (subInt w (smulInt 2 p))) = (m : Rat) - 2 * (d : Rat) := by
  let q := subInt w p
  have hq : L.IsPart w q := L.isPart_complement hp
  have hbits : (chosen L D p).length + (chosen L D q).length = D.length := by
    apply Rat.natCast_inj.mp
    rw [Rat.natCast_add, ← G.total_dot_part hD hp, ← G.total_dot_part hD hq,
      show ofInt q = subRat (ofInt w) (ofInt p) from ofInt_sub _ _,
      L.dotQ_sub_right, hD.total_dot_w]
    grind
  have hnorm : L.normNat p + L.normNat q = L.normNat w := by
    have hn := L.normNat_cast q
    unfold q at hn ⊢
    rw [L.normI_sub, show L.dotI w p = L.normI p from hp,
      ← L.normNat_cast w, ← L.normNat_cast p] at hn
    omega
  have hp' := G.chosen_length hD p
  have hq' := G.chosen_length hD q
  let d := L.normNat p - (chosen L D p).length
  have hd : (chosen L D p).length + d = L.normNat p := by unfold d; omega
  refine ⟨d, by omega, hd, ?_⟩
  have hww : L.dotQ (ofInt w) (ofInt w) = (L.normNat w : Rat) := norm_cast _ _
  have hwp : L.dotQ (ofInt w) (ofInt p) = (L.normNat p : Rat) := by
    rw [L.dotQ_ofInt, show L.dotI w p = L.normI p from hp,
      ← L.normNat_cast p, Rat.intCast_natCast]
  rw [remaining, ofInt_sub, ofInt_smul, L.dotQ_sub_right, L.dotQ_smul_right,
    L.dotQ_sub_left, L.dotQ_sub_left, hww, hD.total_dot_w, hwp, G.total_dot_part hD hp,
    ← hm, ← hd, Rat.natCast_add, Rat.natCast_add]
  grind

omit G in
private theorem ordinary_even {j : Nat} (hj : j % 2 = 0) : (-1 : Rat) ^ j = 1 := by
  rw [← PairLaurent.parity_nat]
  exact if_pos (by omega)

private theorem fiber (hD : Axes L a w D) {m : Nat} (hm : D.length + m = L.normNat w)
    (he : ∀ s, s ⊆ D → s.Nodup → Rel s → s.length % 2 = 0)
    (hx : x ∈ L.shortestLifts w) :
    ∃ d : Nat, d ≤ m ∧ L.dotQ (remaining D w) (ofInt x) = (m : Rat) - 2 * (d : Rat) ∧
      (d = 0 → L.ordinarySign w x = 1) := by
  obtain ⟨⟨p, rfl⟩, hn⟩ := L.mem_shortestLifts.mp hx
  obtain ⟨d, hd, hd', hdot⟩ := G.remaining_distance hD (L.part_to_lift_iff.mpr hn) hm
  refine ⟨d, hd, hdot, fun h => ?_⟩
  have hlen : L.normNat p = (chosen L D p).length := by omega
  have hr : Rel (chosen L D p) := ⟨p, G.eq_chosen hD hlen⟩
  rw [L.ordinarySign_part, hlen]
  exact ordinary_even (he _ (fun _ h => (List.mem_filter.mp h).1) (hD.chosen_axes p).nodup hr)

end Geometry

private def shifts (m : Nat) : List Rat :=
  (List.range m).map fun i => 2 * ((i + 1 : Nat) : Rat) - (m : Rat)

private theorem affine_pos {m : Nat} (h : L.dotQ u (ofInt x) = (m : Rat)) :
    0 < affine L u (shifts m) (ofInt x) := by
  unfold affine shifts
  induction List.range m with
  | nil => simp; decide
  | cons i l ih =>
    rw [List.map_cons, List.foldr_cons]
    apply Rat.mul_pos _ ih
    rw [h]
    have := rat_natCast_pos (Nat.succ_pos i)
    grind

private theorem affine_zero {m d : Nat} (h : L.dotQ u (ofInt x) = (m : Rat) - 2 * (d : Rat))
    (hd : d ≤ m) (hp : d ≠ 0) : affine L u (shifts m) (ofInt x) = 0 := by
  have hm : 2 * (d : Rat) - (m : Rat) ∈ shifts m := by
    refine List.mem_map.mpr ⟨d - 1, List.mem_range.mpr (by omega), ?_⟩
    rw [show d - 1 + 1 = d by omega]
  unfold affine
  generalize shifts m = cs at hm ⊢
  induction cs with
  | nil => cases hm
  | cons c cs ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp hm with rfl | hm
    · rw [h]
      grind
    · rw [ih hm, Rat.mul_zero]

/-- Every relation inside `D` has even size, so the signed sum on the
reference fiber is positive. Its selector has degree exactly `σ(w)`. -/
theorem Geometry.selector (G : Geometry L a w) (hD : Axes L a w D)
    (hm : D.length + L.sigma w = L.normNat w)
    (he : ∀ s, s ⊆ D → s.Nodup → Rel s → s.length % 2 = 0) :
    ∃ t, Lead L a w t ∧ ∀ v ∈ t, v ∉ D := by
  apply expand_affine G.ha (G.remaining_orth hD) (shifts (L.sigma w)) (by simp [shifts])
  have hpos : ∀ x ∈ L.shortestLifts w, 0 ≤
      L.ordinarySign w x * affine L (remaining D w) (shifts (L.sigma w)) (ofInt x) := by
    intro x hx
    obtain ⟨d, hd, hdot, hsign⟩ := G.fiber hD hm he hx
    by_cases hz : d = 0
    · rw [hsign hz, Rat.one_mul]
      apply Rat.le_of_lt
      apply affine_pos
      rw [hdot, hz]
      grind
    · rw [affine_zero hdot hd hz, Rat.mul_zero]
      exact Rat.le_refl
  intro hz
  have hw := (sumListRat_map_eq_zero_iff_of_nonneg _ _ hpos).mp hz w (L.self_mem_shortestLifts w)
  have hew : L.dotQ (remaining D w) (ofInt w) = (L.sigma w : Rat) := by
    rw [remaining, L.dotQ_sub_left, hD.total_dot_w,
      show L.dotQ (ofInt w) (ofInt w) = (L.normNat w : Rat) from norm_cast _ _,
      ← hm, Rat.natCast_add]
    grind
  have hs : L.ordinarySign w w = 1 := by
    have hw0 : subInt w w = zeroInt n := by funext j; simp [subInt, zeroInt]
    rw [ordinarySign, hw0, (L.normI_eq_zero_iff _).mpr rfl]
    exact Rat.pow_zero _
  rw [hs, Rat.one_mul] at hw
  exact Rat.ne_of_gt (affine_pos hew) hw

end FJ.Lattices.LongShadows.IntLattice.Blocks
