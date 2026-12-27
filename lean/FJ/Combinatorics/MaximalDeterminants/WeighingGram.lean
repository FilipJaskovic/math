import FJ.Combinatorics.MaximalDeterminants.Weighing

/-! Reconstruction and its exact squared determinant. -/

namespace FJ.MaxDet

variable {α β : Type} [DecidableEq α] {R : List α} {S : List β} {P T : Matrix α β}
  {w n : Rat} {i k : α}

theorem Weighing.blocks (g : Weighing R S P T w) (hi : i ∈ R) (hk : k ∈ R) :
    let U := addM P T
    let V := subM P T
    gram S U i k + gram S V i k = 4*w*δ i k ∧
    dot S (U i) (V k) + dot S (V i) (U k) = 4*δ i k := by
  have p := half_gram S (addM P T) (subM P T) i k
  rw [show halfSum (addM P T) (subM P T) = P by funext a b; unfold halfSum addM subM; grind,
      show halfDiff (addM P T) (subM P T) = T by funext a b; unfold halfDiff addM subM; grind,
      g.first i hi k hk,g.second i hi k hk] at p
  dsimp only; grind

def twin : α ⊕ α → α ⊕ α
  | .inl x => .inr x
  | .inr x => .inl x

def switching : Matrix (α ⊕ α) (α ⊕ α) := fun i j => δ (twin i) j

theorem switching_match (R : List α) : Matching (tagged R R) switching := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    cases i <;> cases j <;> simp [switching,twin,δ,eq_comm]
  · rintro (_|_) _ <;> simp [switching,twin,δ]
  intro i hi
  refine ⟨twin i,?_,.inl (δ_self _),?_⟩
  · cases i <;> simpa [twin] using hi
  exact fun _ _ e => δ_zero (Ne.symm e)

theorem Weighing.signs (g : Weighing R S P T w) :
    Signs (signedBlocks P T) (tagged R R) (tagged S S) := by
  rintro (i|i) hi (j|j) hj <;> simp only [mem_left,mem_right] at hi hj
  · exact g.plus i hi j hj
  · exact g.minus i hi j hj
  · exact g.minus i hi j hj
  · exact g.plus i hi j hj

theorem Weighing.gramEq (g : Weighing R S P T w) :
    ∀ x ∈ tagged R R, ∀ y ∈ tagged R R,
      gram (tagged S S) (signedBlocks P T) x y = matchingGram (4*w) 4 switching x y := by
  rintro (i|i) hi (k|k) hk <;> simp only [mem_left,mem_right] at hi hk <;>
    have h := g.blocks hi hk <;>
    simp only [gram_at,dot,total_tagged,signedBlocks,join,matchingGram,switching,twin] <;>
    simp only [gram_at,dot] at h <;> simp [δ] at h ⊢ <;> grind

theorem Weighing.det_sq (g : Weighing R S P T w) (d : R.Nodup) (e : S.Nodup)
    (len : R.length = S.length) :
    let H := signedBlocks P T
    minor H (tagged R R) (tagged S S) * minor H (tagged R R) (tagged S S) =
      (16*(w*w-1))^R.length := by
  dsimp only
  rw [← gram_det (tagged_nodup e e) _ _ (by simp [len]),det,minor_congr g.gramEq,
    ← det,(switching_match R).det_formula (tagged_nodup d d),
    show 4*w*(4*w)-4*4 = 16*(w*w-1) by grind,length_tagged,show (R.length+R.length)/2 = R.length by omega]

theorem Weighing.error (g : Weighing R S P T w) (d : R.Nodup)
    (s : (R.length : Rat) = 2*w) :
    Band.Q (tagged R R) (tagged S S) (signedBlocks P T) (4*w) = 16*(4*w) := by
  let L := tagged R R
  let A := Band.dev (tagged S S) (signedBlocks P T) (4*w)
  have f (i : α ⊕ α) (hi : i ∈ L) : dot L (A i) (A i) = 16 := by
    have h : twin i ∈ L := by cases i <;> simpa [twin,L] using hi
    have e (k : α ⊕ α) (hk : k ∈ L) : A i k*A i k = 16*δ (twin i) k := by
      unfold A Band.dev subM diag
      rw [g.gramEq i hi k hk,matchingGram,switching]
      unfold δ; split <;> split <;> grind
    rw [dot,total_congr e,mul_total,Design.delta_total (tagged_nodup d d) h]; grind
  change total L (fun i => dot L (A i) (A i)) = _
  rw [total_congr f,total_const]; unfold L; rw [length_tagged,Rat.natCast_add,s]; grind

end FJ.MaxDet
