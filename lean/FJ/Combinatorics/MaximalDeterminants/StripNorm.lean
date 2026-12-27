import FJ.Combinatorics.MaximalDeterminants.CornerEstimate

/-! Exact squared norms of individual lines in a restricted Gram matrix. -/

namespace FJ.MaxDet

variable {α β : Type} {I : List α} {L J : List β} {A : Matrix α β}
  {i : α} {a s : Rat}

theorem strip_sum (m : ∀ j ∈ J, colSum I A j = s)
    (u : L ⊆ J) (i : α) : total I (gram L A i) = s*total L (A i) := by
  unfold gram mm transpose
  rw [total_comm I L (fun k j => A i j * A k j),← mul_total]
  apply total_congr
  intro j hj
  rw [mul_total,show total I (fun k => A k j) = s from m j (u hj),Rat.mul_comm]

theorem RankOneGram.form [DecidableEq α] (h : RankOneGram I J A a) (d : I.Nodup) (x : α → Rat) :
    form I (gram J A) x = a*dot I x x + total I x * total I x := by
  have g (i : α) (hi : i ∈ I) : mv I (gram J A) x i = a*x i + total I x := by
    unfold mv dot
    rw [total_congr (g := fun j => a*(δ i j*x j)+x j) (fun j hj => by rw [h i hi j hj]; grind),
      total_add,mul_total,total_δ d hi]
  unfold FJ.MaxDet.form
  rw [dot_congr g (y := x) (fun _ _ => rfl),dot_add,dot_smul]
  simp only [dot,mul_total]

theorem strip_square [DecidableEq β] (h : RankOneGram J I (transpose A) a)
    (g : Signs A I J) (d : L.Nodup) (u : L ⊆ J) (hi : i ∈ I) :
    total I (fun j => gram L A i j * gram L A i j) =
    a*L.length + total L (A i)*total L (A i) := by
  have f : RankOneGram L I (transpose A) a := fun j hj k hk => h j (u hj) k (u hk)
  have e : Signs A I L := fun i hi j hj => g i hi j (u hj)
  have q := f.form d (A i)
  rw [form_gram,show dot L (A i) (A i) = L.length from e.diag hi] at q
  refine Eq.trans ?_ q
  apply total_congr
  intro j _
  rw [gram_symm]
  rfl

variable [DecidableEq α] [DecidableEq β]

def stripError (A : Matrix α β) (L : List β) := fun i j =>
  1 - gram L A i j + ((L.length : Rat)-1)*δ i j

omit [DecidableEq β] in
theorem strip_hollow (g : Signs A I J) (u : L ⊆ J) (hi : i ∈ I) : stripError A L i i = 0 := by
  have e : Signs A I L := fun i hi j hj => g i hi j (u hj)
  rw [stripError,δ_self,e.diag hi]; grind

omit [DecidableEq β] in
theorem strip_symmetric (A : Matrix α β) (L : List β) : Symmetric (stripError A L) := by
  intro i j
  rw [stripError,stripError,gram_symm,δ_symm]

theorem strip_norm (h : RankOneGram J I (transpose A) (I.length-1))
    (m : ∀ j ∈ J, colSum I A j = s) (p : s*s = 2*I.length-1)
    (g : Signs A I J) (d : I.Nodup) (e : L.Nodup) (u : L ⊆ J) (hi : i ∈ I) :
    let b := s-total L (A i)
    gram I (stripError A L) i i = b*b + ((L.length : Rat)-1)*(I.length-L.length) := by
  have v (j : α) (_ : j ∈ I) :
      stripError A L i j * stripError A L i j =
      1-2*gram L A i j + gram L A i j*gram L A i j - δ i j*((L.length-1)*(L.length-1)) := by
    by_cases q : i = j
    · subst j
      have f : Signs A I L := fun i hi j hj => g i hi j (u hj)
      rw [strip_hollow g u hi,f.diag hi,δ_self]; grind
    rw [stripError,δ_zero q]; grind
  rw [gram_at,dot,total_congr v,total_sub,total_add,total_sub,total_const,mul_total,
    strip_sum m u,strip_square h g e u hi,total_δ d hi (fun _ => _)]
  dsimp; grind

end FJ.MaxDet
