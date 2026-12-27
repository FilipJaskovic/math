import FJ.Combinatorics.MaximalDeterminants.Crop

/-! A near-orthogonal integral perturbation cannot omit many columns. -/

namespace FJ.MaxDet.Recovery

variable {α β : Type} {I R E : List α} {J C L : List β} {S X : Matrix α β}
  {n b k : Rat} [DecidableEq α]

structure Attempt (I : List α) (J : List β) (S : Matrix α β) (n b : Rat)
    (R E : List α) (C L : List β) (X : Matrix α β) (k : Rat) : Prop
    extends Crop I J S n b R E C L where
  integral : ∀ i ∈ R, ∀ j ∈ C, Integral (X i j)
  cost : energy R C (subM X S) ≤ k*n
  close : energy R R (hollow (gram C X)) ≤ b*b
  dense : n*n/6 ≤ R.length*(C.length : Rat)-k*n
  budget : 1 ≤ k
  narrow : 16*b ≤ n
  lost : E.length*k ≤ n/2048

theorem Crop.cross [DecidableEq β] (g : Crop I J S n b R E C L) :
    energy C L (gram R (transpose S)) ≤ 2*b*b + 4*n*E.length*L.length := by
  let A := Band.dev I (transpose S) n
  let B := gram E (transpose S)
  have f : energy C L A ≤ b*b :=
    Rat.le_trans (energy_subset _ g.dc g.dl g.csub g.lsub) g.transposed.error
  have t := (g.below_op.transposed g.bound).left_product g.bound L S
  rw [(g.signs.restrict g.esub g.lsub).energy] at t
  change energy C L B ≤ _ at t
  have e : energy C L (gram R (transpose S)) = energy C L (subM A B) := by
    apply energy_congr
    intro i hi j hj
    unfold A B Band.dev subM diag
    rw [δ_zero (g.disjoint hi hj),gram_split g.rowSplit,addM]
    grind
  rw [e]
  refine Rat.le_trans (energy_twice _ _ _ _).2 ?_
  grind

namespace Attempt
variable (w : Attempt I J S n b R E C L X k)
include w

theorem mass : n*n/6 ≤ energy R C X := by
  have t := total_mono fun i hi => (integer_row (w.integral i hi) (w.kept i hi)).1
  rw [total_sub,total_const] at t
  change R.length*(C.length : Rat) - energy R C (subM X S) ≤ energy R C X at t
  have := w.cost
  have := w.dense
  grind

theorem cross_lower : L.length * (n*n/12) ≤ energy C L (mm R (transpose X) S) := by
  rw [energy_transpose,mm_transpose,← total_const]
  apply total_mono
  intro j hj
  let z := transpose S j
  have d : dot R z z = R.length := w.removed.transposed.diag hj
  have f := (form_control w.nn w.close z).1
  rw [gram_shift w.dr C X z (w.removed.transposed j hj),d] at f
  have p := w.rsize
  have y : 0 ≤ (E.length : Rat) := Rat.natCast_nonneg
  have v := Rat.mul_le_mul_of_nonneg_left (show (R.length : Rat) ≤ n by grind) w.nn
  have a := Rat.mul_le_mul_of_nonneg_right w.narrow (Rat.le_of_lt w.pos)
  have := w.mass
  have e : mm R (transpose S) (transpose (transpose X)) j = mv R (transpose X) z := by
    funext l; exact dot_comm R z (transpose X l)
  rw [gram_at,e]
  change n*n/12 ≤ gain R C X z
  have := sq_nonneg n
  grind

theorem cross_upper [DecidableEq β] :
    energy C L (mm R (transpose X) S) ≤ 4*b*b + 8*n*E.length*L.length + 4*k*n*n := by
  let F := subM X S
  have t := w.side_op.product C (transpose F)
  rw [← energy_transpose] at t
  have v := Rat.mul_le_mul_of_nonneg_left w.cost w.bound
  have y := w.cross
  have e : mm R (transpose X) S =
      addM (gram R (transpose S)) (mm R (transpose F) S) := by
    change mm R (transpose X) S =
      addM (mm R (transpose S) S) (mm R (fun j i => transpose X j i-transpose S j i) S)
    rw [mm_sub_left R (transpose X) (transpose S) S]
    funext i j; unfold addM; grind
  rw [e]
  refine Rat.le_trans (energy_twice _ _ _ _).1 ?_
  change 2*n*energy R C F ≤ _ at v
  grind

theorem missing [DecidableEq β] : (L.length : Rat) ≤ 128*k := by
  have y := w.budget
  have s := w.lost
  have z := w.pos
  have a := Rat.mul_le_mul_of_nonneg_left y (show 0 ≤ (E.length : Rat) from Rat.natCast_nonneg)
  have e : (E.length : Rat) ≤ n/2048 := by grind
  have f := Rat.mul_le_mul_of_nonneg_left e
    (Rat.mul_nonneg (Rat.le_of_lt z) (show 0 ≤ (L.length : Rat) from Rat.natCast_nonneg))
  have g := mul_mono w.nn w.nn w.small w.small
  have h := Rat.mul_le_mul_of_nonneg_right y (sq_nonneg n)
  have := Rat.le_trans w.cross_lower w.cross_upper
  apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos z z)
  have := sq_nonneg b
  grind

end Attempt
end FJ.MaxDet.Recovery
