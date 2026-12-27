import FJ.Combinatorics.MaximalDeterminants.HalfDifferences

/-! The projection complementary to an orthogonal list of sign rows. -/

namespace FJ.MaxDet

variable {α β : Type} [DecidableEq α] [DecidableEq β] {I : List α} {J : List β}
  {U : Matrix α β} {x : β → Rat} {n : Rat} {h : Nat}

def remainderGram (I : List α) (U : Matrix α β) (n : Rat) : Matrix β β :=
  subM (diag fun _ => n) (gram I (transpose U))

omit [DecidableEq α] in
theorem remainderGram_symm (I : List α) (U : Matrix α β) (n : Rat) :
    Symmetric (remainderGram I U n) := by
  apply Symmetric.sub _ (gram_symm I (transpose U))
  intro i j
  rw [diag,diag,δ_symm]

omit [DecidableEq α] in
theorem Signs.remainder_diag (s : Signs U I J) (e : n-I.length = (h : Rat))
    {i : β} (hi : i ∈ J) : remainderGram I U n i i = h := by
  rw [remainderGram,subM,FJ.MaxDet.diag,δ_self,Rat.mul_one,s.transposed.diag hi,e]

omit [DecidableEq β] in
theorem Orthogonal.gram_square (u : Orthogonal I J U n) (d : I.Nodup) (i j : β) :
    let G := gram I (transpose U)
    dot J (G i) (G j) = n*G i j := by
  let G := gram I (transpose U)
  have f : mm J U G = mm I (gram J U) U := (mm_assoc J I U (transpose U) U).symm
  have v (k : α) (hk : k ∈ I) : mm J U G k j = n*U k j := by
    rw [f,mm,total_congr (g := fun a => n*(δ k a*U a j)) (fun l hl => by
      rw [u k hk l hl,Rat.mul_assoc]),mul_total,total_δ d hk (fun l => U l j)]
  have q : dot J (G i) (G j) = mm J G G i j :=
    total_congr fun l _ => congrArg (G i l * ·) (gram_symm I (transpose U) j l)
  have e : mm J G G i j = mm I (transpose U) (mm J U G) i j :=
    congrArg (fun A => A i j) (mm_assoc I J (transpose U) U G)
  change dot J (G i) (G j) = n*G i j
  rw [q,e,mm]
  change _ = n*total I (fun l => U l i*U l j)
  rw [← mul_total]
  exact total_congr fun k hk => by rw [v k hk]; unfold transpose; grind

theorem Orthogonal.remainder (u : Orthogonal I J U n) (s : Signs U I J)
    (d : I.Nodup) (e : J.Nodup) (p : 0 < n) (l : (J.length : Rat) = n)
    (q : n-I.length = (h : Rat)) : Projection J (remainderGram I U n) n h := by
  refine ⟨p,remainderGram_symm _ _ _,?_,?_⟩
  · rw [tr,total_congr (fun _ hi => s.remainder_diag q hi),total_const,l]
  intro i hi j hj
  let C := gram I (transpose U)
  have f (k : β) : remainderGram I U n i k * remainderGram I U n j k =
      n*n*(δ i k*δ j k)-n*(δ i k*C j k)-n*(δ j k*C i k)+C i k*C j k := by
    unfold C remainderGram subM diag
    grind
  rw [dot,total_congr (fun k _ => f k),total_add,total_sub,total_sub,mul_total,mul_total,mul_total,
    total_δ e hi (δ j),total_δ e hi (C j),total_δ e hj (C i),δ_symm j i,
    show total J (fun k => C i k*C j k) = n*C i j from u.gram_square d i j,
    show C j i = C i j from gram_symm I (transpose U) j i]
  unfold C remainderGram subM diag; grind

omit [DecidableEq α] in
theorem fixed_remainder (d : J.Nodup) (t : ∀ i ∈ I, dot J (U i) x = 0) :
    FixedBy J (remainderGram I U n) n x := by
  intro i hi
  change mv J (remainderGram I U n) x i = _
  rw [remainderGram,mv_sub]; dsimp only; rw [mv_diag d _ _ hi,gram,mv_mm,mv,dot,
    total_congr (g := fun _ => 0) (by intro k hk; change U k i*dot J (U k) x = _; rw [t k hk,Rat.mul_zero])]
  simp; grind

end FJ.MaxDet
