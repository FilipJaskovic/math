import FJ.Combinatorics.MaximalDeterminants.Trimming

/-! Uniform entrywise accuracy outside at most 2n/1000 lines of either kind. -/

namespace FJ.MaxDet.Recovery

variable {α β : Type} {I R E : List α} {J C L : List β} {S X : Matrix α β}
  {n b k : Rat} [DecidableEq α]

structure Thin (I : List α) (J : List β) (S : Matrix α β) (n b : Rat)
    (R E : List α) (C L : List β) (X : Matrix α β) (k : Rat) : Prop
    extends Attempt I J S n b R E C L X k where
  accurate : 10000*b ≤ n
  sparse : 1000000000000*(k+E.length)*k ≤ n

namespace Thin
variable (w : Thin I J S n b R E C L X k)
include w

theorem kpos : 0 < k := by have := w.budget; grind

theorem ksmall : 1000000000000*k ≤ n := by
  have t := Rat.mul_le_mul_of_nonneg_left w.budget (Rat.le_of_lt w.kpos)
  have f := Rat.mul_nonneg (show 0 ≤ (E.length : Rat) from Rat.natCast_nonneg) (Rat.le_of_lt w.kpos)
  have := w.sparse
  grind

theorem error_small : 100000000*(b*b) ≤ n*n := by
  have := mul_mono (by have := w.nn; grind) (by have := w.nn; grind) w.accurate w.accurate
  grind

theorem changes : ∃ U : List α, 1000*(U.length : Rat) ≤ n ∧
    ∀ i ∈ R, i ∉ U → gram C (subM X S) i i ≤ 1000*k :=
  trim_rows w.dr w.pos (Rat.le_of_lt w.kpos) (by rw [Rat.mul_comm]; exact w.cost)

theorem projected_small : ∃ V : List α, 1000*(V.length : Rat) ≤ n ∧
    ∀ i ∈ R, i ∉ V → ∀ j ∈ C, AbsLe (projected R J C S X n i j) (n/32) := by
  have p := w.pos
  have t : 0 ≤ 8*(b*b) := by have := sq_nonneg b; grind
  obtain ⟨V,v,a⟩ := trim_rows (J := C) (A := projected R J C S X n) w.dr p t
    (by have := w.projected_bound; grind)
  refine ⟨V,v,fun i hi e j hj => abs_square (by grind) (Rat.le_trans (row_entry_le hj) ?_)⟩
  have := a i hi e
  have := w.error_small
  have := sq_nonneg b
  grind

variable [DecidableEq β]

theorem spill_small : ∃ U : List β, 1000*(U.length : Rat) ≤ n ∧
    ∀ j ∈ C, j ∉ U → ∀ i ∈ R, gram C (subM X S) i i ≤ 1000*k →
      AbsLe (mm C (subM X S) (spill R S X n) i j) (n/32) := by
  let c := 8*n*(k+E.length)
  have p := w.pos
  have q : 0 ≤ (E.length : Rat) := Rat.natCast_nonneg
  have a : 0 ≤ c := Rat.mul_nonneg (by grind) (by have := w.kpos; grind)
  have v : energy C C (spill R S X n) ≤ n*c := by
    have := w.spill_bound
    have := Rat.mul_le_mul_of_nonneg_right w.budget (sq_nonneg n)
    have := mul_mono w.nn w.nn w.small w.small
    have := Rat.mul_le_mul_of_nonneg_left (show (C.length : Rat) ≤ n by
      have := w.csize; have : 0 ≤ (L.length : Rat) := Rat.natCast_nonneg; grind)
      (Rat.mul_nonneg (Rat.le_of_lt p) q)
    unfold c; grind
  obtain ⟨U,u,f⟩ := trim_columns w.dc p a v
  refine ⟨U,u,fun j hj e i _ t => abs_mm (by grind) t (f j hj e) ?_⟩
  have := Rat.mul_le_mul_of_nonneg_left w.sparse (Rat.le_of_lt p)
  have := sq_nonneg n
  unfold c; grind

theorem omitted_small : ∃ V : List β, 1000*(V.length : Rat) ≤ n ∧
    ∀ j ∈ C, j ∉ V → ∀ i ∈ R, AbsLe (mm L S (gram R (transpose S)) i j) (n/32) := by
  have p := w.pos
  have v : energy L C (gram R (transpose S)) ≤ n*n := by
    have := w.cross_cost
    have := w.error_small
    have := sq_nonneg b; grind
  obtain ⟨V,u,f⟩ := trim_columns w.dc p (Rat.le_of_lt p) v
  refine ⟨V,u,fun j hj e i hi => abs_mm (by grind)
    (Rat.le_trans (Rat.le_antisymm_iff.mp (w.removed.diag hi)).1 w.missing) (f j hj e) ?_⟩
  have := Rat.mul_le_mul_of_nonneg_right w.ksmall (Rat.le_of_lt p)
  have := sq_nonneg n; grind

theorem diagonal_small {i : α} {j : β} (hi : i ∈ R) (hj : j ∈ C)
    (c : gram C (subM X S) i i ≤ 1000*k) :
    AbsLe ((gram C X i i-n)*S i j) (n/32) := by
  apply ((w.row_difference hi).mul (w.kept i hi j hj).absLe).mono
  have := w.missing
  have := w.ksmall
  have := w.pos
  grind

theorem local_accuracy :
    ∃ (U : List α) (V : List β), 500*(U.length : Rat) ≤ n ∧ 500*(V.length : Rat) ≤ n ∧
      ∀ i ∈ R, i ∉ U → ∀ j ∈ C, j ∉ V →
        AbsLe (n*subM X S i j + estimate R C S X i j) (n/8) := by
  obtain ⟨U,u,a⟩ := w.changes
  obtain ⟨T,t,f⟩ := w.projected_small
  obtain ⟨V,v,r⟩ := w.spill_small
  obtain ⟨P,p,s⟩ := w.omitted_small
  refine ⟨U++T,V++P,by rw [List.length_append,Rat.natCast_add]; grind,
    by rw [List.length_append,Rat.natCast_add]; grind,?_⟩
  intro i hi x j hj y
  simp at x y
  have h := a i hi x.1
  rw [prediction w.dr w.dc w.colSplit S X n hi hj]
  exact ((((r j hj y.1 i hi h).add (f i hi x.2 j hj)).add
    (w.diagonal_small hi hj h)).add (s j hj y.2 i hi)).mono (by grind)

end Thin
end FJ.MaxDet.Recovery
