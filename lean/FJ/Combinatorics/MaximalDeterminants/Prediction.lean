import FJ.Combinatorics.MaximalDeterminants.CrossError

/-! Reconstruction identity with the true row lengths on the diagonal. -/

namespace FJ.MaxDet.Recovery

variable {α β : Type} {I R E : List α} {J C L : List β} {S X : Matrix α β}
  {n b k : Rat}

def estimate (R : List α) (C : List β) (S X : Matrix α β) :=
  mm C S (mm R (transpose (subM X S)) S)

def spill [DecidableEq β] (R : List α) (S X : Matrix α β) (n : Rat) :=
  subM (diag fun _ => n) (mm R (transpose X) S)

def projected [DecidableEq α] (R : List α) (J C : List β) (S X : Matrix α β) (n : Rat) :=
  mm R (subM (hollow (gram C X)) (Band.dev J S n)) S

theorem mm_diag_left [DecidableEq α] (d : R.Nodup) (a : α → Rat)
    (S : Matrix α β) {i : α} (hi : i ∈ R) (j : β) :
    mm R (diag a) S i j = a i*S i j := by
  unfold mm diag
  simp only [Rat.mul_assoc,mul_total,total_δ d hi (fun k => S k j)]

theorem mm_diag_right [DecidableEq β] (e : C.Nodup) (n : Rat)
    (A : Matrix α β) (i : α) {j : β} (hj : j ∈ C) :
    mm C A (diag fun _ => n) i j = n*A i j := by
  have t := mm_diag_left e (fun _ => n) (transpose A) hj i
  rw [← show transpose (diag fun _ : β => n) = diag (fun _ => n) by
        funext x y; unfold transpose diag; rw [δ_symm],← mm_transpose] at t
  exact t

variable [DecidableEq α] [DecidableEq β]

theorem prediction (d : R.Nodup) (e : C.Nodup) (s : (C++L).Perm J)
    (S X : Matrix α β) (n : Rat) {i : α} (hi : i ∈ R) {j : β} (hj : j ∈ C) :
    n*subM X S i j + estimate R C S X i j =
      mm C (subM X S) (spill R S X n) i j + projected R J C S X n i j +
      (gram C X i i-n)*S i j + mm L S (gram R (transpose S)) i j := by
  have f : transpose (subM X S) = subM (transpose X) (transpose S) := rfl
  have y : mm L S (gram R (transpose S)) = mm R (gram L S) S := (mm_assoc L R S (transpose S) S).symm
  rw [estimate,f,← mm_assoc,spill,mm_sub_right C (subM X S),
    subM,subM,mm_diag_right e n _ _ hj,← mm_assoc,
    projected,hollow_gram,Band.dev,gram_split s,y,mm_sub_right C S]
  unfold gram subM addM
  simp only [mm_sub_left,mm_add_left,mm_diag_left d _ _ hi]
  grind

end FJ.MaxDet.Recovery
