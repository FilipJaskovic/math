import FJ.Combinatorics.MaximalDeterminants.Bordered

/-! Skew cores with an arbitrary regular Hadamard factor. -/

namespace FJ.MaxDet

variable {α β γ : Type}

structure SkewCore [DecidableEq α] (I : List α) (P : Matrix α α) : Prop where
  skew : ∀ i ∈ I, ∀ j ∈ I, P i j = -P j i
  off : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Sign (P i j)
  null : ∀ i ∈ I, total I (P i) = 0
  gramEq : ∀ i ∈ I, ∀ j ∈ I, gram I P i j = I.length * δ i j - 1

structure Balanced [DecidableEq β] [DecidableEq γ]
    (J : List β) (D : List γ) (F : Matrix β γ) : Prop where
  signs : Signs F J D
  frame : Orthogonal D J (transpose F) J.length
  gramEq : ∀ i ∈ J, ∀ j ∈ J, gram D F i j = J.length * δ i j - 1
  null : ∀ b ∈ D, total J (fun i => F i b) = 0

def skewSquare [DecidableEq α] (P : Matrix α α) (K : Matrix β β) : Matrix (α × β) (α × β) :=
  fun i j => δ i.1 j.1 + P i.1 j.1 * K i.2 j.2

def repeatFrame (α : Type) (F : Matrix β γ) : Matrix (α × β) γ := fun i b => F i.2 b

def seedKernel [DecidableEq α] (r : Rat) : Matrix (α × β) (α × β) :=
  fun i j => r * δ i.1 j.1 - 1

variable [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  {I : List α} {J : List β} {D : List γ} {P : Matrix α α} {K : Matrix β β}
  {F : Matrix β γ} {t : Rat}

omit [DecidableEq γ] in
theorem skew_signs (p : SkewCore I P) (h : Hadamard J J K) :
    Signs (skewSquare P K) (pairs I J) (pairs I J) := by
  intro i hi j hj
  obtain ⟨a,b⟩ := mem_pairs.mp hi
  obtain ⟨c,d⟩ := mem_pairs.mp hj
  unfold skewSquare
  by_cases e : i.1 = j.1
  · have z := p.skew i.1 a _ a
    rw [← e,δ_self,show P i.1 i.1 = 0 by grind]
    exact .inl (by grind)
  rw [δ_zero e,Rat.zero_add]
  exact (p.off _ a _ c e).mul (h.1 _ b _ d)

omit [DecidableEq α] in
theorem repeat_frame (I : List α) (f : Balanced J D F) :
    Orthogonal D (pairs I J) (transpose (repeatFrame α F)) ((I.length : Rat)*J.length) := by
  intro b hb c hc
  change total (pairs I J) (fun u => F u.2 b * F u.2 c) = _
  simp only [total_pairs,total_const]
  change (I.length : Rat) * gram J (transpose F) b c = _
  rw [f.frame b hb c hc,Rat.mul_assoc]

omit [DecidableEq β] [DecidableEq γ] in
private theorem delta_dot (d : I.Nodup) {i j : α} (hi : i ∈ I) :
    total I (fun l => δ i l * δ j l) = δ i j := by
  rw [total_δ d hi (δ j),δ_symm]

omit [DecidableEq γ] in
theorem skew_gram (p : SkewCore I P) (h : Hadamard J J K)
    (margin : ∀ a ∈ J, total J (K a) = t) (d : I.Nodup)
    {i j : α × β} (hi : i ∈ pairs I J) (hj : j ∈ pairs I J) :
    gram (pairs I J) (skewSquare P K) i j =
      (I.length : Rat)*J.length*δ i j + J.length*δ i.1 j.1 - J.length*δ i.2 j.2 := by
  obtain ⟨a,b⟩ := mem_pairs.mp hi
  obtain ⟨c,e⟩ := mem_pairs.mp hj
  have term (l : α) : total J (fun v =>
      (δ i.1 l + P i.1 l*K i.2 v)*(δ j.1 l + P j.1 l*K j.2 v)) =
      δ i.1 l*δ j.1 l*J.length + δ i.1 l*P j.1 l*t + δ j.1 l*P i.1 l*t +
        P i.1 l*P j.1 l*gram J K i.2 j.2 := by
    have r : ∀ v, (δ i.1 l + P i.1 l*K i.2 v)*(δ j.1 l + P j.1 l*K j.2 v) =
        δ i.1 l*δ j.1 l + (δ i.1 l*P j.1 l)*K j.2 v +
        (δ j.1 l*P i.1 l)*K i.2 v + (P i.1 l*P j.1 l)*(K i.2 v*K j.2 v) := by
      intro v; grind
    rw [total_congr (fun v _ => r v),total_add,total_add,total_add,total_const,
      mul_total,mul_total,mul_total,margin _ b,margin _ e]
    unfold gram mm transpose
    grind
  unfold gram mm skewSquare transpose
  rw [total_pairs,total_congr (fun l _ => term l)]
  simp only [total_add,total_mul]
  rw [delta_dot d a,total_δ d a (P j.1),total_δ d c (P i.1),p.skew i.1 a j.1 c,
    show total I (fun l => P i.1 l * P j.1 l) = _ from p.gramEq _ a _ c,h.2 _ b _ e,δ_pair]
  grind

theorem skew_border (p : SkewCore I P) (h : Hadamard J J K)
    (margin : ∀ a ∈ J, total J (K a) = t) (f : Balanced J D F) (d : I.Nodup) :
    BorderGram (pairs I J) D (skewSquare P K) (repeatFrame α F) (repeatFrame α F)
      ((I.length : Rat)*J.length) (seedKernel (J.length : Rat)) := by
  refine ⟨repeat_frame I f,?_,?_⟩
  · intro i hi b hb
    have u := (mem_pairs.mp hi).1
    unfold mm skewSquare repeatFrame
    rw [total_pairs]
    simp only [Rat.add_mul,Rat.mul_assoc,total_add,mul_total,f.null b hb,Rat.mul_zero,Rat.zero_add]
    rw [total_mul,p.null _ u,Rat.zero_mul]
  · intro i hi j hj
    have e : gram D (repeatFrame α F) i j = (J.length : Rat) * δ i.2 j.2 - 1 :=
      f.gramEq _ (mem_pairs.mp hi).2 _ (mem_pairs.mp hj).2
    rw [skew_gram p h margin d hi hj,e,seedKernel]
    grind

theorem skew_determinant (p : SkewCore I P) (h : Hadamard J J K)
    (margin : ∀ a ∈ J, total J (K a) = t) (f : Balanced J D F)
    (d : I.Nodup) (e : J.Nodup) (r : D.Nodup) (a : 0 < I.length) (b : 0 < J.length) :
    let M := border (skewSquare P K) (repeatFrame α F) (repeatFrame α F)
    let L := tagged D (pairs I J)
    let m := (I.length : Rat)*J.length
    let x := 1 + (J.length : Rat)/I.length
    det M L * det M L = m ^ L.length * (x^I.length * (1-1/x)) := by
  intro M L m x
  have i := Rat.natCast_pos.mpr a
  have j := Rat.natCast_pos.mpr b
  have z : 0 < m := Rat.mul_pos i j
  have eq : (J.length : Rat) * m⁻¹ = (I.length : Rat)⁻¹ := by
    have v := Rat.ne_of_gt i
    have w := Rat.ne_of_gt j
    unfold m; rw [Rat.inv_mul_rev]; grind
  have xx : 1 + (J.length : Rat)*m⁻¹*J.length = x := by rw [eq]; unfold x; rw [Rat.div_def]; grind
  have hx : 0 < x := by have := div_pos j i; unfold x; grind
  have hv := uniform_blocks d e z (J.length : Rat) (-1) (C' := seedKernel (J.length : Rat))
    (fun _ _ _ _ => by rw [seedKernel,Rat.sub_eq_add_neg]) (by rw [xx]; exact Rat.ne_of_gt hx)
  change det (border _ _ _) (tagged D (pairs I J)) * det (border _ _ _) (tagged D (pairs I J)) = _
  rw [(skew_border p h margin f d).det_sq z (pairs_nodup d e) r,hv]
  dsimp only
  rw [eq,show 1+(I.length : Rat)⁻¹*J.length = x from eq ▸ xx]
  have ni := Rat.ne_of_gt i
  rw [show (I.length : Rat) * (((I.length : Rat)⁻¹ * -1)/x) = -(1/x) by
        simp only [Rat.div_def]; have := Rat.mul_inv_cancel _ ni; grind]
  simp only [m,L,length_tagged,Rat.sub_eq_add_neg]

end FJ.MaxDet
