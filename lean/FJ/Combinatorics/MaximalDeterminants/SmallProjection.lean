import FJ.Combinatorics.MaximalDeterminants.OrdinaryRows

/-! Signs in the image of a projection of codimension one or two. -/

namespace FJ.MaxDet

variable {β : Type} {J : List β} {G : Matrix β β} {n : Rat}
  {i j k : β} {h : Nat}

theorem Projection.zero_entry (g : Projection J G n 0) (hi : i ∈ J) (hk : k ∈ J) :
    G i k = 0 := by
  have t := g.trace
  rw [Rat.natCast_ofNat,Rat.mul_zero] at t
  have w := (total_zero_iff (l := J) (f := fun k => G k k) (fun _ hl => g.diagonal hl)).mp t
  have p := g.sq i hi i hi
  rw [w i hi,Rat.mul_zero] at p
  exact dot_zero p k hk

theorem Projection.line (g : Projection J G n 1) (hi : i ∈ J) (p : 0 < G i i)
    (hj : j ∈ J) (hk : k ∈ J) : G j k = G i j * G i k/G i i := by
  have w := (g.shrink hi p).zero_entry hj hk
  rw [schur,g.symm j i] at w
  grind

theorem Projection.second_axis (g : Projection J G n 2)
    (d : ∀ i ∈ J, G i i = 2) (e : ∀ i ∈ J, ∀ j ∈ J, Integral (G i j/2))
    (l : (J.length : Rat) = n) (hi : i ∈ J) : ∃ j ∈ J, G i j = 0 := by
  apply Classical.byContradiction
  intro t
  have a (k : β) (hk : k ∈ J) : 4 ≤ G i k*G i k := by
    have v := (e i hi k hk).unit_gap (show G i k/2 ≠ 0 by
      intro f; exact t ⟨k,hk,by grind⟩)
    grind
  have v := total_mono a
  rw [total_const,l,show total J (fun k => G i k*G i k) = _ from g.sq i hi i hi,d i hi] at v
  have := g.pos; grind

theorem Projection.two_axes (g : Projection J G n 2)
    (d : ∀ i ∈ J, G i i = 2) (hi : i ∈ J) (hj : j ∈ J) (e : G i j = 0)
    (hk : k ∈ J) : G i k*G i k+G j k*G j k = 4 := by
  have b := g.shrink hi (by rw [d i hi]; decide)
  have f : schur G i i j j = 2 := by rw [schur,d j hj,e]; grind
  have t := b.line hj (by rw [f]; decide) hk hk
  rw [f,schur,schur,d i hi,d k hk,g.symm k i,g.symm j i,e] at t
  grind

theorem Projection.sign_pair (g : Projection J G n 2)
    (d : ∀ i ∈ J, G i i = 2) (u : ∀ i ∈ J, ∀ j ∈ J, Integral (G i j/2))
    (hi : i ∈ J) (hj : j ∈ J) (e : G i j = 0) (hk : k ∈ J) :
    Sign ((G i k+G j k)/2) ∧ Sign ((G i k-G j k)/2) := by
  have t := g.two_axes d hi hj e hk
  by_cases a : G i k/2 = 0
  · have x : G i k = 0 := by grind
    constructor <;> apply Sign.of_sq <;> grind
  by_cases b : G j k/2 = 0
  · have x : G j k = 0 := by grind
    constructor <;> apply Sign.of_sq <;> grind
  have v := (u i hi k hk).unit_gap a
  have w := (u j hj k hk).unit_gap b
  grind

theorem Projection.axis_orthogonal (g : Projection J G n 2) (d : ∀ i ∈ J, G i i = 2)
    (hi : i ∈ J) (hj : j ∈ J) :
    dot J (fun k => (G i k + G j k)/2) (fun k => (G i k - G j k)/2) = 0 := by
  have t : dot J (fun k => (G i k + G j k)/2) (fun k => (G i k - G j k)/2) =
      (dot J (G i) (G i)-dot J (G j) (G j))/4 := by
    simp only [dot,← total_sub,Rat.div_def,← total_mul]
    exact total_congr fun _ _ => by grind
  rw [t,g.sq i hi i hi,g.sq j hj j hj,d i hi,d j hj]; grind

end FJ.MaxDet
