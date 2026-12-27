import FJ.Combinatorics.MaximalDeterminants.BandBounds
import FJ.Combinatorics.MaximalDeterminants.SquareError

/-! Working with rows and columns on equal but independently indexed lists. -/

namespace FJ.MaxDet.Band

variable {α β : Type} {I : List α} {J : List β} {H : Matrix α β} {n : Rat}

structure Shape (I : List α) (J : List β) (H : Matrix α β) (n : Rat) : Prop where
  rows : I.Nodup
  cols : J.Nodup
  equal : I.length = J.length
  size : (J.length : Rat) = n
  four : J.length%4 = 0
  large : 1024 ≤ n
  signs : Signs H I J

theorem Shape.transposed (g : Shape I J H n) : Shape J I (transpose H) n :=
  ⟨g.cols,g.rows,g.equal.symm,by rw [g.equal,g.size],by rw [g.equal,g.four],g.large,g.signs.transposed⟩

theorem Shape.pos (g : Shape I J H n) : 0 < n := by have := g.large; grind

theorem Shape.rowSize (g : Shape I J H n) : (I.length : Rat) = n := by rw [g.equal,g.size]

theorem Shape.width (g : Shape I J H n) : 1024 ≤ J.length := by
  apply Rat.natCast_le_natCast.mp
  rw [g.size,Rat.natCast_ofNat]; exact g.large

theorem Shape.width_pos (g : Shape I J H n) : 0 < J.length := by have := g.width; omega

variable [DecidableEq α]

def dev (J : List β) (H : Matrix α β) (n : Rat) :=
  subM (gram J H) (diag (fun _ => n))

def Q (I : List α) (J : List β) (H : Matrix α β) (n : Rat) :=
  energy I I (dev J H n)

def High (I : List α) (J : List β) (H : Matrix α β) (n : Rat) :=
  LogLE (det (normalizedGram J H) I)⁻¹ (cutoff n) ∨ Q I J H n < 16*(n+4)

theorem dev_symm (J : List β) (H : Matrix α β) (n : Rat) : Symmetric (dev J H n) := by
  apply Symmetric.sub (gram_symm J H)
  intro i j
  rw [diag,diag,δ_symm]

theorem Shape.diag_zero (g : Shape I J H n) {i : α} (hi : i ∈ I) : dev J H n i i = 0 := by
  rw [dev,subM,g.signs.diag hi,g.size,diag,δ_self]; grind

theorem Shape.scaled (g : Shape I J H n) :
    normalizedError J H = fun i j => n⁻¹*dev J H n i j := by
  have t := g.pos
  funext i j
  rw [normalizedError,subM,normalizedGram,g.size,dev,subM,diag]
  grind

theorem Shape.scale_energy (g : Shape I J H n) :
    energy I I (normalizedError J H)*(n*n) = Q I J H n := by
  have t := g.pos
  rw [g.scaled,energy_scaled,Q]
  grind

omit [DecidableEq α] in
theorem Shape.correlation (g : Shape I J H n) :
    ∀ i ∈ I, normalizedGram J H i i = 1 := normalized_diag g.signs g.width_pos

theorem Shape.q_bound (g : Shape I J H n) (h : High I J H n) : Q I J H n ≤ 18*n := by
  rcases h with l|u
  · have ne := Rat.ne_of_gt (Rat.inv_pos.mp l.pos)
    have w := (log_to_energy (normalized_pd g.width_pos ne) (normalized_symm _ _)
      g.rows g.correlation g.large l).2
    rwa [← g.scale_energy]
  have := g.large; grind

theorem Shape.small (g : Shape I J H n) (h : High I J H n) :
    Q I J H n ≤ (2*n/15)*(2*n/15) := by
  have := g.q_bound h
  have := Rat.mul_le_mul_of_nonneg_right g.large (Rat.le_of_lt g.pos)
  have := g.pos; grind

theorem Shape.gram_bounds (g : Shape I J H n) (h : High I J H n) (x : α → Rat) :
    AbsLe (gain I J H x - n*dot I x x) (2*n/15*dot I x x) := by
  have q := form_control (A := dev J H n) (by have := g.pos; grind) (g.small h) x
  rw [dev,form_sub,form_gram,form_diag g.rows,mul_total] at q
  exact q

variable [DecidableEq β]

omit [DecidableEq α] [DecidableEq β] in
theorem Shape.transpose_det (g : Shape I J H n) :
    det (normalizedGram I (transpose H)) J = det (normalizedGram J H) I := by
  rw [normalized_det g.rows g.equal.symm,normalized_det g.cols g.equal,minor_transpose,g.equal]

omit [DecidableEq β] in
theorem Shape.energy_identity (g : Shape I J H n) :
    Q I J H n = energy I I (gram J H)-n*n*n := by
  have f : innerM I I (gram J H) (FJ.MaxDet.diag fun _ => n) = n*n*n := by
    rw [inner_sum,← g.rowSize]
    conv => rhs; rw [Rat.mul_assoc,← total_const I ((I.length : Rat)*(I.length : Rat))]
    apply total_congr
    intro i hi
    rw [dot_comm,dot]; unfold diag
    simp only [Rat.mul_assoc,mul_total,total_δ g.rows hi,g.signs.diag hi,g.equal]
  rw [Q,dev,energy_sub,f,energy_diag g.rows,g.rowSize]; grind

theorem Shape.transpose_Q (g : Shape I J H n) : Q J I (transpose H) n = Q I J H n := by
  rw [g.energy_identity,g.transposed.energy_identity,energy_gram I J H]

theorem High.transposed (h : High I J H n) (g : Shape I J H n) : High J I (transpose H) n := by
  rw [High,g.transpose_det,g.transpose_Q]
  exact h

end FJ.MaxDet.Band
