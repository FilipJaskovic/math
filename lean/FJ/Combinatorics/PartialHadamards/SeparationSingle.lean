import FJ.Combinatorics.PartialHadamards.SeparationLift

/-!
# Detecting a single position

The entries of a nonzero component with constant finite coordinates
would pair nontrivially with any balanced local row. Thus such a
component vanishes. Conversely a sign supported on a single position
pulls back to an actual sign, since both parts of the outer row are
visible among the global coordinates.
-/

namespace FJ.Combinatorics.PartialHadamards.OuterDesign

open FJ.Lattices.LongShadows

variable {p q u N c : Nat} {D : OuterDesign q u N} {δ x : IntVec (N*q)}
  {B : Fin N → ModCode p (q+1)}

private theorem row_nonzero {v : IntVec N} (h : 0 < dotI v v) : ∃ j, v j ≠ 0 := by
  apply Classical.byContradiction
  intro hn
  have he : v = zeroInt N := by
    funext j
    exact Classical.byContradiction fun hj => hn ⟨j, hj⟩
  rw [he, dotI_zero_left] at h
  omega

/-- Each source coordinate occurs up to sign, even with no balance
condition on the source vector. -/
theorem embed_coord_exists (D : OuterDesign q u N) (h : OuterParameters p q u N)
    (hs : IsSign δ) (i : Fin N) (f : IntVec (q+1)) (t : Fin (q+1)) :
    ∃ k, D.embed δ i f k = f t ∨ D.embed δ i f k = -f t := by
  refine Fin.cases ?_ (fun z => ?_) t
  · have hx : 0 < dotI (D.X i) (D.X i) := by
      rw [D.XX, if_pos rfl]
      have := h.u_pos
      omega
    obtain ⟨j, hj⟩ := row_nonzero hx
    let z : Fin q := ⟨0,h.q_pos⟩
    refine ⟨pairIndex j z, ?_⟩
    rw [D.embed_coord]
    rcases D.complementary i j with ⟨h | h, he⟩ | ⟨h, _⟩
    · rcases hs (pairIndex j z) with hd | hd <;> simp [h, he, hd]
    · rcases hs (pairIndex j z) with hd | hd <;> simp [h, he, hd]
    · exact False.elim (hj h)
  · have hy : 0 < dotI (D.Y i) (D.Y i) := by
      rw [D.YY, if_pos rfl]
      have := h.b_pos
      omega
    obtain ⟨j, hj⟩ := row_nonzero hy
    refine ⟨pairIndex j z, ?_⟩
    rw [D.embed_coord]
    rcases D.complementary i j with ⟨_, h⟩ | ⟨h, he | he⟩
    · exact False.elim (hj h)
    · rcases hs (pairIndex j z) with hd | hd <;> simp [h, he, hd]
    · rcases hs (pairIndex j z) with hd | hd <;> simp [h, he, hd]

theorem balanced_row {n : Nat} {E : ModCode p n} (hE : E.IsCode)
    (hw : n = 4*p) (hp : 3 ≤ p) (hodd : p%2 = 1) (ht : 2 ≤ E.t) :
    ∃ y, IsRow E y ∧ sumFinInt y = 0 := by
  have hex : ∃ y ∈ rows E, y ≠ ones n := by
    apply Classical.byContradiction
    intro hn
    have hs : rows E ⊆ [ones n] := by
      intro y hy
      exact List.mem_singleton.mpr (Classical.byContradiction fun h => hn ⟨y,hy,h⟩)
    have h := (rows_nodup E).length_le_of_subset hs
    change (rows E).length ≤ 1 at h
    unfold ModCode.t at ht
    omega
  obtain ⟨y, hy, he⟩ := hex
  exact ⟨y, (mem_rows.mp hy).1, (dotI_ones_right y).symm.trans
    (hE.rows_orth hw hp hodd hy hE.ones_mem_rows he)⟩

namespace Lift

variable (R : D.Lift δ B x c)

/-- A finite slice constant along one local component forces that
component to vanish. -/
theorem zero_of_constant (i : Fin N) (ht : 2 ≤ (B i).t)
    (h : ∀ z z', R.g z i = R.g z' i) : R.f i = zeroInt _ := by
  have hp := R.hB.sizes
  obtain ⟨y, hy, hy0⟩ := balanced_row (R.hB.localCode i) hp.width hp.p_ge hp.p_odd ht
  let z₀ : Fin q := ⟨0,hp.q_pos⟩
  let t := R.f i z₀.succ
  have he : ∀ z : Fin q, R.f i z.succ = t := fun z => Int.neg_inj.mp (h z z₀)
  have hc := R.sum i
  rw [sumFinInt_succ] at hc hy0
  simp only [he, Separation.sum_const] at hc
  have ho := R.orth i y hy
  rw [dotI, sumFinInt_succ] at ho
  simp only [he, sumFinInt_mul_left] at ho
  have hf : R.f i 0 = t := by
    have hys : sumFinInt (fun z : Fin q => y z.succ) = -y 0 := by omega
    rw [hys] at ho
    have hh := hy.2.1 0
    rcases hh with hh | hh <;> rw [hh] at ho <;> simp at ho <;> omega
  have hz : t = 0 := by
    have h0 : ((q : Int) + 1) * t = 0 := by rw [Int.add_mul, Int.one_mul]; omega
    exact (Int.mul_eq_zero.mp h0).resolve_left (by omega)
  funext k
  exact Fin.cases (hf.trans hz) (fun z => (he z).trans hz) k

/-- Undo the denominator and recover the original local sign. -/
theorem single (i : Fin N) (h : ∀ j, j ≠ i → R.f j = zeroInt _) :
    ∃ f, IsSign f ∧ (∀ y, IsRow (B i) y → dotI f y = 0) ∧
      D.embed δ i f = x ∧ R.f i = smulInt c f := by
  have he : D.embed δ i (R.f i) = smulInt c x := by
    rw [← D.combine_single, ← R.eq]
    exact congrArg (D.combine δ) (funext fun j => by by_cases hj : j = i <;> simp [hj, h])
  have ht : ∀ t, R.f i t = c ∨ R.f i t = -(c : Int) := by
    intro t
    obtain ⟨k, hk⟩ := D.embed_coord_exists R.hB.sizes R.hB.sign i (R.f i) t
    rw [he, smulInt] at hk
    rcases R.hx k with hs | hs <;> rw [hs] at hk <;> simp at hk <;> omega
  let f : IntVec (q+1) := fun t => if R.f i t = c then 1 else -1
  have hf : R.f i = smulInt c f := by
    funext t
    unfold smulInt f
    split
    · next ht => rw [ht, Int.mul_one]
    · next ht' => rw [(ht t).resolve_left ht']; simp
  have hc : (c : Int) ≠ 0 := by have := R.hc; omega
  refine ⟨f, fun t => by unfold f; split <;> simp, ?_, ?_, hf⟩
  · intro y hy
    have ho := R.orth i y hy
    rw [hf, dotI_smul_left] at ho
    exact (Int.mul_eq_zero.mp ho).resolve_left hc
  · rw [hf, D.embed_smul] at he
    exact funext fun j => Int.eq_of_mul_eq_mul_left hc (congrFun he j)

theorem local_of_single (i : Fin N) (h : ∀ j, j ≠ i → R.f j = zeroInt _) :
    D.Local δ B x := by
  obtain ⟨f, hs, ho, he, _⟩ := R.single i h
  exact ⟨i, f, hs, ho, he⟩

end Lift
end FJ.Combinatorics.PartialHadamards.OuterDesign
