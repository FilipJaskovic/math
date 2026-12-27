import FJ.Combinatorics.MaximalDeterminants.Threshold

/-! Reversal of the free signs and transfer to perturbed rectangles.
The additive correction can be arbitrary, provided it is fixed under reversal. -/

namespace FJ.MaxDet

variable {α β : Type} {I : List α} {J : List β} {A B : Matrix α β}

def addM (A B : Matrix α β) : Matrix α β := fun i j => A i j + B i j
def negM (A : Matrix α β) : Matrix α β := fun i j => -A i j

theorem mv_add_transpose (I : List α) (A B : Matrix α β) (x : α → Rat) :
    mv I (transpose (addM A B)) x = fun j =>
      mv I (transpose A) x j + mv I (transpose B) x j := mv_add I (transpose A) (transpose B) x

theorem mv_neg_transpose (I : List α) (A : Matrix α β) (x : α → Rat) :
    mv I (transpose (negM A)) x = fun j => -mv I (transpose A) x j := by
  rw [show transpose (negM A) = (fun j i => (-1)*transpose A j i) by
        funext j i; unfold transpose negM; grind,mv_smul]
  funext j; grind

theorem reversal_identity {F : List (α → Rat)} (h : AgreesOn I J A (negM B) F)
    (R : Matrix α β) {x : α → Rat} (hx : Perp I F x) :
    gain I J (addM A R) x + gain I J (addM B R) x =
    gain I J A x + gain I J B x + 2*gain I J R x := by
  simp only [gain,dot,mv_add_transpose,← mul_total,← total_add]
  apply total_congr
  intro j hj
  have t := h x hx j hj
  rw [mv_neg_transpose] at t
  grind

theorem reverse_excess [DecidableEq α] (d : I.Nodup)
    {F : List (α → Rat)} (h : AgreesOn I J A (negM B) F)
    {a b : Rat} (ga : Orthogonal I J A a) (gb : Orthogonal I J B a) (w : b < a)
    (R : Matrix α β) :
    I.length ≤ excess I J (addM A R) b + excess I J (addM B R) b + F.length := by
  obtain ⟨U,u,l⟩ := excess_spec d J (addM A R) b
  obtain ⟨V,v,m⟩ := excess_spec d J (addM B R) b
  rw [← l,← m,← List.length_append,← List.length_append]
  apply dimension_le d
  intro x hx
  obtain ⟨r,s⟩ := perp_append.mp hx
  obtain ⟨p,q⟩ := perp_append.mp r
  have f := reversal_identity h R s
  rw [ga.gain d,gb.gain d] at f
  have z := gain_nonneg I J R x
  have t := u x p
  have t' := v x q
  have n := dot_nonneg I x
  by_cases e : dot I x x = 0
  · exact e
  have y := Rat.mul_pos (show 0 < a-b by grind) (show 0 < dot I x x by grind)
  rw [show (a-b)*dot I x x = a*dot I x x - b*dot I x x by grind] at y
  grind

theorem reverse_lines [DecidableEq α] (d : I.Nodup) {a b : Rat}
    (ga : Orthogonal I J A a) (gb : Orthogonal I J B a) (w : b < a)
    (R : Matrix α β) (U : List α) (V : List β)
    (h : ∀ i ∈ I, i ∉ U → ∀ j ∈ J, j ∉ V → A i j = -B i j) :
    I.length ≤ excess I J (addM A R) b + excess I J (addM B R) b + (U.length+V.length) := by
  have t := lines_agree (A := A) (B := negM B) d U V h
  simpa only [List.length_append,List.length_map] using reverse_excess d t ga gb w R

theorem transfer_lines [DecidableEq α] (d : I.Nodup)
    (U : List α) (V : List β) (D : α → Rat)
    (h : ∀ i ∈ I, i ∉ U → ∀ j ∈ J, j ∉ V → A i j = B i j)
    {v u : Rat} (q : ∀ i ∈ I, D i ≤ v) (hu : 0 ≤ u) {m : Nat}
    (p : m + U.length + V.length ≤ excess I J A (v+u)) :
    (m : Rat) * (u*u) ≤ gramError I J B D := by
  have t := (lines_agree d U V h).excess_le d (v+u)
  simp only [List.length_append,List.length_map] at t
  have r : m ≤ excess I J B (v+u) := by omega
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr r) (sq_nonneg _))
    (excess_error d J B D q hu)

end FJ.MaxDet
