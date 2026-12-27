import FJ.Combinatorics.MaximalDeterminants.Sampling

/-! Exact mean squared error for erasing a prescribed number of entries
of a sign rectangle. The four-index expansion distinguishes repeated columns. -/

namespace FJ.MaxDet

variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {I : List α} {J : List β} {T : Matrix α β}

def mask (K : List (α × β)) (T : Matrix α β) : Matrix α β :=
  fun i j => if (i,j) ∈ K then T i j else 0

def off (I : List α) (J : List β) (T : Matrix α β) :=
  total I fun i => total I fun j => if i = j then 0 else gram J T i j * gram J T i j

omit [DecidableEq β] in
theorem off_eq (I : List α) (J : List β) (T : Matrix α β) :
    off I J T = gramError I J T (fun i => gram J T i i) := by
  unfold off gramError
  rw [energy_sum]
  apply total_congr
  intro i _
  apply total_congr
  intro j _
  by_cases h : i = j
  · subst j; simp [subM,diag]; grind
  · simp [subM,diag,h,δ_zero]; grind

omit [DecidableEq β] in
theorem off_decomp (d : I.Nodup) (T : Matrix α β) (J : List β) :
    energy I I (gram J T) = off I J T + total I (fun i => gram J T i i * gram J T i i) := by
  rw [energy_sum,off,← total_add]
  apply total_congr
  intro i hi
  rw [← total_δ d hi (fun _ => gram J T i i * gram J T i i),← total_add]
  apply total_congr
  intro j _
  by_cases h : i = j
  · subst j; simp; grind
  · simp [h,δ_zero]; grind

omit [DecidableEq β] in
theorem off_sign (d : I.Nodup) (g : Signs T I J) :
    energy I I (gram J T) = off I J T + I.length * ((J.length : Rat)*J.length) := by
  rw [off_decomp d,total_congr (l := I) (f := fun i => gram J T i i * gram J T i i)
    (g := fun _ => (J.length : Rat)*J.length) (fun _ hi => by rw [g.diag hi]),total_const]

theorem mask_cost (d : I.Nodup) (e : J.Nodup) (g : Signs T I J) {K : List (α × β)}
    (z : K.Nodup) (s : K ⊆ pairs I J) :
    energy I J (subM (mask K T) T) + K.length = (I.length : Rat)*J.length := by
  have t := subset_total (pairs_nodup d e) z s (fun _ => 1)
  rw [total_pairs,total_const,Rat.mul_one] at t
  rw [← t,energy_sum,← total_add,← total_const]
  apply total_congr
  intro i hi
  rw [← total_add,← Rat.mul_one (J.length : Rat),← total_const]
  apply total_congr
  intro j hj
  have := (g i hi j hj).square
  simp only [subM,mask]; split <;> grind

theorem mask_bounds (g : Signs T I J) (K : List (α × β)) :
    (∀ i ∈ I, ∀ j ∈ J, Integral (mask K T i j)) ∧
    ∀ i ∈ I, gram J (mask K T) i i ≤ J.length := by
  constructor
  · intro i hi j hj
    unfold mask
    split
    · exact (g i hi j hj).integral
    · exact ⟨0,by simp⟩
  · intro i hi
    rw [← g.diag hi]
    apply total_mono
    intro j hj
    simp only [transpose,mask]; split
    · exact Rat.le_refl
    · rw [(g i hi j hj).square]; grind

omit [DecidableEq α] [DecidableEq β] in
theorem gram_sq_sum (J : List β) (A : Matrix α β) (i j : α) :
    gram J A i j * gram J A i j =
      total J fun a => total J fun b => A i a*A j a*(A i b*A j b) := by
  simp only [mul_total J _ (fun b => A i b * A j b),total_mul]
  rfl

theorem sample_two {k : Nat} (d : I.Nodup) (e : J.Nodup) (h : k ≤ (pairs I J).length)
    (g : Signs T I J) {i j : α} (hi : i ∈ I) (hj : j ∈ I) (ne : i ≠ j) {a : β} (ha : a ∈ J) :
    sample k (pairs I J) (fun K =>
      mask K T i a * mask K T j a * (mask K T i a * mask K T j a)) =
    prob 2 (pairs I J).length k := by
  let S := [(i,a),(j,a)]
  have hs : S.Nodup := by simp [S,ne]
  have sub : S ⊆ pairs I J := by simp [S,List.cons_subset,hi,hj,ha]
  rw [sample_congr k _ (g := containsAll S) (by
    intro K _
    have := ((g i hi a ha).mul (g j hj a ha)).square
    simp [mask,containsAll,S,List.cons_subset]; split <;> split <;> grind),
    sample_contains k (pairs_nodup d e) hs h,contains_all sub,Rat.mul_one]
  rfl

theorem sample_four {k : Nat} (d : I.Nodup) (e : J.Nodup) (h : k ≤ (pairs I J).length)
    (T : Matrix α β) {i j : α} (hi : i ∈ I) (hj : j ∈ I) (ne : i ≠ j)
    {a b : β} (ha : a ∈ J) (hb : b ∈ J) (nb : a ≠ b) :
    sample k (pairs I J) (fun K =>
      mask K T i a * mask K T j a * (mask K T i b * mask K T j b)) =
    prob 4 (pairs I J).length k * (T i a * T j a * (T i b * T j b)) := by
  let S := [(i,a),(j,a),(i,b),(j,b)]
  have hs : S.Nodup := by simp [S,ne,Ne.symm ne,nb]
  have sub : S ⊆ pairs I J := by simp [S,List.cons_subset,hi,hj,ha,hb]
  rw [sample_congr k _ (g := fun K => containsAll S K * (T i a*T j a*(T i b*T j b))) (by
    intro K _
    simp [mask,containsAll,S,List.cons_subset]
    by_cases h₁ : (i,a) ∈ K <;> simp [h₁]
    by_cases h₂ : (j,a) ∈ K <;> simp [h₂]
    by_cases h₃ : (i,b) ∈ K <;> simp [h₃]
    by_cases h₄ : (j,b) ∈ K <;> simp [h₄]),
    sample_mul,sample_contains k (pairs_nodup d e) hs h,contains_all sub,Rat.mul_one]
  rfl


theorem sample_gram_sq {k : Nat} (d : I.Nodup) (e : J.Nodup) (h : k ≤ (pairs I J).length)
    (g : Signs T I J) {i j : α} (hi : i ∈ I) (hj : j ∈ I) (ne : i ≠ j) :
    let p := fun t => prob t (pairs I J).length k
    sample k (pairs I J) (fun K => gram J (mask K T) i j * gram J (mask K T) i j) =
    p 4 * (gram J T i j * gram J T i j) + J.length * (p 2 - p 4) := by
  intro p
  simp only [gram_sq_sum,sample_total]
  rw [← mul_total,← total_const,← total_add]
  apply total_congr
  intro a ha
  rw [← mul_total,← total_δ e ha (fun _ => p 2 - p 4),← total_add]
  apply total_congr
  intro b hb
  by_cases u : a = b
  · subst b
    rw [sample_two d e h g hi hj ne ha,((g i hi a ha).mul (g j hj a ha)).square,δ_self]
    unfold p; grind
  rw [sample_four d e h T hi hj ne ha hb u,δ_zero u,Rat.zero_mul,Rat.add_zero]

theorem sample_zero {γ : Type} [DecidableEq γ] (k : Nat) (L : List γ) :
    sample k L (fun _ => 0) = 0 := by
  simpa only [Rat.mul_zero] using sample_mul k L 0 (fun _ => 0)

theorem sample_off {k : Nat} (d : I.Nodup) (e : J.Nodup) (h : k ≤ (pairs I J).length)
    (g : Signs T I J) :
    let p := fun t => prob t (pairs I J).length k
    let r : Rat := I.length
    sample k (pairs I J) (fun K => off I J (mask K T)) =
    p 4 * off I J T + (p 2 - p 4) * (r*(r-1)*J.length) := by
  intro p r
  simp only [off,sample_total]
  let a := J.length * (p 2 - p 4)
  rw [show (p 2-p 4)*(r*(r-1)*J.length) = (I.length : Rat)*((r-1)*a) by
        unfold a r; grind,← mul_total,← total_const,← total_add]
  apply total_congr
  intro i hi
  rw [show (r-1)*a = total I (fun j => a - δ i j * a) by
        rw [total_sub,total_const,total_δ d hi (fun _ => a)]; unfold r; grind,
      ← mul_total,← total_add]
  apply total_congr
  intro j hj
  by_cases h' : i = j
  · subst j; simp only [if_true,sample_zero,δ_self]; grind
  simp only [if_neg h',δ_zero h',Rat.zero_mul,show a-0 = a by grind]
  exact sample_gram_sq d e h g hi hj h'

end FJ.MaxDet
