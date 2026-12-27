import FJ.Combinatorics.MaximalDeterminants.Selection

/-! What a constant product on the bottom rows forces in every group. -/

namespace FJ.MaxDet.Design

variable {α : Type} [DecidableEq α] {I : List α} {B : Matrix α α} {s : Rat}
  {T : List (Item α)}

def frameValue (B : Matrix α α) (c : Option α) (v : Item α) :=
  rect B c (indexOf v)

theorem bottom_factor (h : SkewCore I B) {b : Option α} (hb : b ∈ extend I) (c : Option α) (v : Item α) :
    bottomValue B b c v = bottomValue B b none v *
      (if block v = b then 1 else frameValue B c v) := by
  obtain ⟨t,x,i⟩ := v
  by_cases z : x = b
  · subst x
    simp [bottomValue,matrix,half,axis,lower,tensor,block,rect]
    rw [(core_skew h).self hb]; grind
  simp [bottomValue,matrix,half,axis,lower,tensor,block,frameValue,indexOf,rect,
    δ_zero (Ne.symm z),z]; grind

theorem Selection.frames (a : Selection I B T s) (h : SkewCore I B) (d : I.Nodup) (l : T.length < (extend I).length)
    (b : Option α) (hb : b ∈ extend I) (c : Option α) (hc : c ∈ extend I) :
    prod (slice T block b) (frameValue B c) = 1 := by
  have g (y : Option α) (hy : y ∈ extend I) :
      prod T (fun v => if block v = y then 1 else frameValue B c v) = 1 := by
    have e := a.bottom y hy c hc
    rw [prod_congr (fun v _ => bottom_factor h hy c v),
      prod_times T (bottomValue B y none) (fun v => if block v = y then 1 else frameValue B c v),
      a.bottom y hy none (star_mem _)] at e
    exact signs_cancel a.sign (e.trans (Rat.mul_one s).symm)
  obtain ⟨y,hy,u⟩ := inactive (extend_unique d) block l
  have z : prod T (frameValue B c) = 1 := by
    refine Eq.trans ?_ (g y hy)
    exact prod_congr fun v hv => (if_neg (u v hv)).symm
  unfold slice
  rw [prod_filter]
  conv => lhs; rw [← Rat.mul_one (prod T _),← g b hb,← prod_times]
  refine Eq.trans ?_ z
  apply prod_congr
  intro v _
  simp only [decide_eq_true_eq]; split <;> grind

theorem rect_zero (h : SkewCore I B) (d : I.Nodup) {i : α} (hi : i ∈ I) :
    total (extend I) (fun c => rect B c i) = 0 := by
  rw [total_extend]
  simp only [rect,core_columns h d hi]; grind

theorem Selection.no_single (a : Selection I B T s) (h : SkewCore I B) (d : I.Nodup)
    (l : T.length < (extend I).length) (b : Option α) (hb : b ∈ extend I) :
    (slice T block b).length ≠ 1 := by
  intro e
  obtain ⟨v,u⟩ := List.length_eq_one_iff.mp e
  have hi := (a.inside v (slice_sub _ block b (by simp [u]))).2
  have g (c : Option α) (hc : c ∈ extend I) : rect B c (indexOf v) = 1 := by
    have q := a.frames h d l b hb c hc
    rw [u,prod_cons,prod_nil,Rat.mul_one] at q; exact q
  have z := rect_zero h d hi
  rw [total_congr g,total_const,Rat.mul_one] at z
  exact Rat.ne_of_gt (Rat.natCast_pos.mpr (by rw [length_extend]; omega)) z

theorem Selection.no_double (a : Selection I B T s) (h : SkewCore I B) (d : I.Nodup)
    (l : T.length < (extend I).length) (b : Option α) (hb : b ∈ extend I)
    (p : prod (slice T block b) direction = 1) : (slice T block b).length ≠ 2 := by
  intro e
  obtain ⟨v,w,u⟩ : ∃ v w, slice T block b = [v,w] := by
    cases t : slice T block b with
    | nil => simp [t] at e
    | cons v L =>
      obtain ⟨w,rfl⟩ := List.length_eq_one_iff.mp (by rw [t,List.length_cons] at e; omega : L.length = 1)
      exact ⟨v,w,rfl⟩
  have rv := mem_slice.mp (show v ∈ slice T block b by simp [u])
  have rw' := mem_slice.mp (show w ∈ slice T block b by simp [u])
  have iv := (a.inside _ rv.1).2
  have iw := (a.inside _ rw'.1).2
  have g (c : Option α) (hc : c ∈ extend I) : rect B c (indexOf v)*rect B c (indexOf w) = 1 := by
    have q := a.frames h d l b hb c hc
    rw [u,prod_cons,prod_cons,prod_nil,Rat.mul_one] at q; exact q
  have z := rect_columns h d _ iv _ iw
  unfold gram mm transpose at z
  rw [total_congr g,total_const,Rat.mul_one,length_extend,Rat.natCast_add,Rat.natCast_ofNat] at z
  have ne : v ≠ w := by have t := slice_unique a.uniq block b; simpa [u] using t
  have k : indexOf v = indexOf w := by
    apply Classical.byContradiction
    intro f; rw [δ_zero f,Rat.mul_zero] at z
    have t : 0 ≤ (I.length : Rat) := Rat.natCast_nonneg
    grind
  have r : block v = block w := rv.2.trans rw'.2.symm
  rw [u,prod_cons,prod_cons,prod_nil,Rat.mul_one] at p
  apply ne
  exact Prod.ext (by unfold direction pm at p; grind) (Prod.ext r k)

end FJ.MaxDet.Design
