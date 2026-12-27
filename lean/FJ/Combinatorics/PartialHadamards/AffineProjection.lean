import FJ.Combinatorics.PartialHadamards.AffineCode

/-!
# Projection constraints on a partial class

The difference of two evaluations on a new line can be read from line
sums in the old classes. This holds throughout the interval of half-codes
between the old span and the span with the new class included.
-/

namespace FJ.Combinatorics.PartialHadamards.Affine

open FJ.Lattices.LongShadows
open Classical

variable {m r ν : Nat} {e f : Parallel r ν} {S : List (Parallel r ν)}
variable {x : IntVec ν} {U W : ModCode m ν}

theorem code_le_full (m : Nat) (he : e ∈ S) : e.code m ≤ full m S := by
  apply ModCode.span_le
  rintro _ ⟨t, rfl⟩
  exact ell_mem_full he m t

theorem full_mono {T : List (Parallel r ν)} (h : S ⊆ T) : full m S ≤ full m T := by
  apply ModCode.span_le
  rintro _ (rfl | ⟨f, hf, t, rfl⟩)
  · exact ones_mem_full _ _
  · exact ell_mem_full (h hf) _ _

theorem full_le_cons (m : Nat) (e : Parallel r ν) (S : List (Parallel r ν)) :
    full m S ≤ full m (e :: S) := full_mono (fun _ h => List.mem_cons_of_mem _ h)

/-- The same line sum difference vanishes on all previously present generators. -/
theorem equal_new_sums (h : Compatible (e :: S)) (hx : x ∈ full m S) (t u : Fin r) :
    (m : Int) ∣ e.lineSum t x - e.lineSum u x := by
  have hp : subInt (e.inc t) (e.inc u) ∈ (full m S).perp := by
    apply ModCode.mem_perp_span.mpr
    intro y hy
    rw [dotI_comm, dotI_sub_right, ← e.lineSum_dot, ← e.lineSum_dot]
    rcases hy with rfl | ⟨f, hf, v, rfl⟩
    · rw [e.lineSum_ones, e.lineSum_ones, Int.sub_self]; exact Int.dvd_zero _
    · rw [(h.head_cross hf).lineSum_ell, (h.head_cross hf).lineSum_ell, Int.sub_self]
      exact Int.dvd_zero _
  have := hp hx
  rwa [dotI_comm, dotI_sub_right, ← e.lineSum_dot, ← e.lineSum_dot] at this

theorem code_zero_inf (hx : x ∈ e.code m) (i : Fin ν) (hi : i.val = 0) : (m : Int) ∣ x i := by
  have hp : unitInt i ∈ (e.code m).perp := by
    apply ModCode.mem_perp_span.mpr
    rintro y ⟨t, rfl⟩
    rw [dotI_unit_left, e.ell_inf _ _ hi]
    exact Int.dvd_zero _
  rw [← dotI_unit_left i x]; exact hp hx

theorem code_line_value (hx : x ∈ e.code m) {i : Fin ν} (hi : i.val ≠ 0) :
    (m : Int) ∣ (r : Int) * x i - e.lineSum (e.idx i) x := by
  have hp : subInt (smulInt r (unitInt i)) (e.inc (e.idx i)) ∈ (e.code m).perp := by
    apply ModCode.mem_perp_span.mpr
    rintro y ⟨t, rfl⟩
    rw [dotI_sub_left, dotI_smul_left, dotI_unit_left, dotI_comm (e.inc _), ← e.lineSum_dot,
      e.lineSum_ell, e.ell_finite _ hi, Int.mul_add, Int.sub_self]
    exact Int.dvd_zero _
  have := hp hx
  rwa [dotI_sub_left, dotI_smul_left, dotI_unit_left, dotI_comm (e.inc _), ← e.lineSum_dot] at this

namespace Params

variable (A : Params m r ν)
include A

theorem transverse_orth (h : e.Cross f) : f.code m ≤ (e.code m).perp := by
  apply ModCode.span_le
  rintro _ ⟨t, rfl⟩
  apply ModCode.mem_perp_span.mpr
  rintro _ ⟨u, rfl⟩
  rw [A.dot_ell, h.lineSum_ell, f.ell_inf _ A.inf rfl, Int.sub_zero]
  have hs := A.sum_full (ell_mem_full (List.mem_cons_self (a := f) (l := [])) m t)
  exact Int.dvd_add (by rw [Int.add_comm]; exact A.root.sq) (Int.dvd_mul_of_dvd_right hs)

/-- Nonsingularity on a class, stated on integer lifts. -/
theorem code_nondegenerate (hx : x ∈ e.code m) (hp : x ∈ (e.code m).perp) :
    ∀ i, (m : Int) ∣ x i := by
  have hs := A.sum_full (code_le_full m (S := [e]) List.mem_cons_self hx)
  have h₀ := code_zero_inf hx A.inf rfl
  intro i
  by_cases hi : i.val = 0
  · exact code_zero_inf hx i hi
  apply A.root.cancel_r
  have hd := hp (e.ell_mem m (e.idx i))
  rw [A.dot_ell] at hd
  have he := Int.dvd_sub hd (Int.dvd_mul_of_dvd_right (b := (r : Int)) (Int.dvd_sub hs h₀))
  rw [Int.add_sub_cancel] at he
  have hh := Int.dvd_add (code_line_value hx hi) he
  rwa [Int.sub_add_cancel] at hh

theorem full_orth_new (h : Compatible (e :: S)) : full m S ≤ (e.code m).perp := by
  apply ModCode.span_le
  rintro _ (rfl | ⟨f, hf, v, rfl⟩)
  · exact ModCode.perp_antitone (code_le_full m (S := [e]) List.mem_cons_self)
      (A.ones_perp_full _)
  · exact A.transverse_orth (h.head_cross hf) (f.ell_mem m v)

/-- No freeness assumption on the intermediate submodule is needed. -/
theorem partial_mem_iff (h : Compatible (e :: S)) (hW : W ≤ e.code m) (hx : x ∈ e.code m) :
    x ∈ (full m S).add W ↔ x ∈ W := by
  refine ⟨?_, fun hw => (full m S).le_add_right _ hw⟩
  rintro ⟨a, ha, b, hb, rfl⟩
  have hsub : a ∈ e.code m := by
    have := (e.code m).sub_mem hx (hW hb)
    rwa [show subInt (addInt a b) b = a by funext i; simp [addInt, subInt]] at this
  exact W.add_mem (W.mem_of_dvd (A.code_nondegenerate hsub (A.full_orth_new h ha))) hb

end Params

/-- The linear functional computing the residual after projecting away old classes. -/
def residual (S : List (Parallel r ν)) (i : Fin ν) : IntVec ν :=
  subInt (smulInt r (unitInt i)) (fun k => sumListInt (S.map fun f => f.inc (f.idx i) k))

theorem dot_residual (S : List (Parallel r ν)) (i : Fin ν) (x : IntVec ν) :
    dotI (residual S i) x = (r : Int) * x i - sumListInt (S.map fun f => f.lineSum (f.idx i) x) := by
  rw [residual, dotI_sub_left, dotI_smul_left, dotI_unit_left,
    sum_list_dot S (fun f => f.inc (f.idx i)) x]
  congr 1
  apply sumListInt_map_congr
  intro f _
  rw [dotI_comm, f.lineSum_dot]

theorem dot_residual_diff (S : List (Parallel r ν)) (i j : Fin ν) (x : IntVec ν) :
    dotI (subInt (residual S i) (residual S j)) x = (r : Int) * (x i - x j) -
      sumListInt (S.map fun f => f.lineSum (f.idx i) x - f.lineSum (f.idx j) x) := by
  rw [dotI_sub_left, dot_residual, dot_residual, sumListInt_map_sub, Int.mul_sub]
  omega

theorem residual_perp (h : Compatible (e :: S)) {i j : Fin ν} (hi : i.val ≠ 0)
    (hj : j.val ≠ 0) (he : e.idx i = e.idx j) :
    subInt (residual S i) (residual S j) ∈ (full m (e :: S)).perp := by
  apply ModCode.mem_perp_span.mpr
  intro x hx
  rw [dot_residual_diff]
  suffices hh : sumListInt (S.map fun f => f.lineSum (f.idx i) x - f.lineSum (f.idx j) x) =
      (r : Int) * (x i - x j) by
    rw [hh, Int.sub_self]; exact Int.dvd_zero _
  rcases hx with rfl | ⟨g, hg, t, rfl⟩
  · rw [sumListInt_map_zero _ _ (by intro f _; rw [f.lineSum_ones, f.lineSum_ones, Int.sub_self])]
    simp [ones]
  rcases List.mem_cons.mp hg with rfl | hg
  · rw [sumListInt_map_zero _ _ (by
      intro f hf; rw [(h.head_cross hf).symm.lineSum_ell, (h.head_cross hf).symm.lineSum_ell, Int.sub_self])]
    rw [g.ell_finite t hi, g.ell_finite t hj, he, Int.sub_self, Int.mul_zero]
  · have hs : ∀ f ∈ S, f.lineSum (f.idx i) (g.ell t) - f.lineSum (f.idx j) (g.ell t) =
        if f = g then (r : Int) * (g.ell t i - g.ell t j) else 0 := by
      intro f hf
      by_cases hfg : f = g
      · subst f
        rw [if_pos rfl, g.lineSum_ell, g.lineSum_ell, g.ell_finite t hi, g.ell_finite t hj]
        grind
      · have hc := h.tail.cross f hf g hg hfg
        rw [if_neg hfg, hc.lineSum_ell, hc.lineSum_ell, Int.sub_self]
    rw [sumListInt_map_congr S hs, sumListInt_map_single S h.tail.nodup g
      (fun _ => (r : Int) * (g.ell t i - g.ell t j)), if_pos hg]

/-- At points on one new line only the old line sums can change `u`. -/
theorem projection_diff (h : Compatible (e :: S)) (hx : x ∈ full m (e :: S)) {i j : Fin ν}
    (hi : i.val ≠ 0) (hj : j.val ≠ 0) (he : e.idx i = e.idx j) :
    (m : Int) ∣ (r : Int) * (x i - x j) -
      sumListInt (S.map fun f => f.lineSum (f.idx i) x - f.lineSum (f.idx j) x) := by
  have := residual_perp h hi hj he hx
  rwa [dot_residual_diff] at this

end FJ.Combinatorics.PartialHadamards.Affine
