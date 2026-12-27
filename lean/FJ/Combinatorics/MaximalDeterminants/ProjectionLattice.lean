import FJ.Combinatorics.MaximalDeterminants.Complement

/-! The bordered projection matrix is integral after taking half
differences in the selected coordinates. -/

namespace FJ.MaxDet

variable {α β : Type} [DecidableEq β] {I : List α} {J K : List β}
  {U : Matrix α β} {x y : β → Rat} {n a b : Rat} {k j l : β}

theorem delta_int (i j : β) : Integral (δ i j) := by
  unfold δ; split
  · exact .one
  exact .zero

theorem half_delta (k j : β) : Integral (2*halfOther k (some j)) := by
  rw [halfOther]; split
  · exact ⟨2,by rw [Rat.intCast_ofNat]; grind⟩
  rw [show (2 : Rat)*(1/2) = 1 by grind]; exact .one

theorem adjust_sign (k j : β) (p : Sign a) (q : Sign b) :
    let t := halfOther k (some j)
    Integral (t*a+(t-1)*b) := by
  dsimp only [halfOther]; split
  · rw [show (1 : Rat)*a+(1-1)*b = a by grind]; exact p.integral
  have v := Band.half_pair p (show Sign (-b) by unfold Sign at q ⊢; grind)
  rwa [show (1/2:Rat)*a+(1/2-1)*b = (a+ -b)/2 by grind]

theorem double_delta (k j l : β) (e : Integral (n/4)) :
    let a := halfOther k (some j)
    let b := halfOther k (some l)
    Integral (b*(a*(n*δ j l)+(a-1)*(n*δ k l)) +
      (b-1)*(a*(n*δ j k)+(a-1)*(n*δ k k))) := by
  intro t u
  have f : Integral (2*t) := half_delta k j
  have g : Integral (2*u) := half_delta k l
  have p := f.sub (show Integral 2 from ⟨2,by rw [Rat.intCast_ofNat]⟩)
  have q := g.sub (show Integral 2 from ⟨2,by rw [Rat.intCast_ofNat]⟩)
  have v := e.mul ((g.mul ((f.mul (delta_int j l)).add (p.mul (delta_int k l)))).add
    (q.mul ((f.mul (delta_int j k)).add (p.mul (delta_int k k)))))
  refine Eq.mpr (congrArg Integral ?_) v
  grind

theorem mixed_difference (s : Signs U I J) (e : Integral (n/4))
    (hk : k ∈ J) (hj : j ∈ J) (hl : l ∈ J) :
    let G := remainderGram I U n
    let a := halfOther k (some j)
    let b := halfOther k (some l)
    Integral (b*(a*G j l+(a-1)*G k l) + (b-1)*(a*G j k+(a-1)*G k k)) := by
  intro G a b
  have q := double_delta k j l e
  have r : Integral (total I fun i =>
      (a*U i j+(a-1)*U i k)*(b*U i l+(b-1)*U i k)) :=
    integral_sum fun i hi => (adjust_sign k j (s i hi j hj) (s i hi k hk)).mul
      (adjust_sign k l (s i hi l hl) (s i hi k hk))
  have p := q.sub r
  refine Eq.mpr (congrArg Integral ?_) p
  let C := gram I (transpose U)
  have u : total I (fun i => (a*U i j+(a-1)*U i k)*(b*U i l+(b-1)*U i k)) =
      b*(a*C j l+(a-1)*C k l) + (b-1)*(a*C j k+(a-1)*C k k) := by
    simp only [C,gram_at,dot,transpose,← mul_total,← total_add]
    exact total_congr fun _ _ => by grind
  rw [u]
  unfold G remainderGram subM diag C a b
  grind

theorem fringe_integral (s : Signs U I J) (e : Integral (n/4)) (hk : k ∈ J)
    (u : ∀ i ∈ J, Sign (x i)) (v : ∀ i ∈ J, Sign (y i)) :
    let F := relativeBoth (fringe (remainderGram I U n) x y 0) (some k) (halfOther k)
    ∀ i ∈ lastIndex J, ∀ j ∈ lastIndex J, Integral (F i j) := by
  rintro F (_|i) hi (_|j) hj <;> unfold F relativeBoth relativeRows transpose <;>
    simp only [fringe,show halfOther k none = 1 from rfl,show (1:Rat)-1 = 0 by grind,
      Rat.one_mul,Rat.zero_mul,Rat.add_zero]
  · exact .zero
  · exact adjust_sign k j (u j (last_some.mp hj)) (u k hk)
  · exact adjust_sign k i (v i (last_some.mp hi)) (v k hk)
  exact mixed_difference s e hk (last_some.mp hj) (last_some.mp hi)

end FJ.MaxDet
