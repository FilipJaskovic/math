import FJ.Combinatorics.HadamardOrders.Tournament
import FJ.Combinatorics.HadamardOrders.Skew

namespace Skew
open Split
variable {α : Type} [Index α] [DecidableEq α] {b v k h : Nat}

theorem Anti.transpose_right {U V : Mat α} (e : Anti U V) (t : Uᵀ = -U) :
    Anti U Vᵀ := by
  have g := congrArg tr (show U * V = -(V * U) from e)
  rw [tr_mul,tr_neg,tr_mul,t,mul_neg,neg_mul,neg_neg] at g
  exact g.symm

theorem Anti.transpose_sym {U V : Mat α} (e : Anti U V) (t : Uᵀ = U) :
    Anti U Vᵀ := by
  have g := congrArg tr (show U * V = -(V * U) from e)
  rw [tr_mul,tr_neg,tr_mul,t] at g
  exact Anti.swap g

namespace Split

def join (A B : Mat α) := P ⊗ A + Q ⊗ B

theorem join_mul (A B D E : Mat α) :
    join A B * join D E = (P * P) ⊗ (A * D) + (Q * Q) ⊗ (B * E) := by
  simp only [join,add_mul,mul_add,tensor_mul,pq0,qp0,zero_tensor,add_zero,zero_add]

theorem join_sq {A B : Mat α} {n : Int} (a : Square A n) (b : Square B n) :
    Square (join A B) (16*n) := by
  unfold Square at *
  rw [join_mul,a,b,← add_tensor,norm,scales]

theorem join_anti {A B D E : Mat α} (a : Anti A D) (b : Anti B E) :
    Anti (join A B) (join D E) := by
  unfold Anti at *
  rw [join_mul,join_mul,a,b,tensor_neg,tensor_neg]
  ext; simp; omega

theorem join_k (A B : Mat α) : Anti (K ⊗ (1 : Mat α)) (join A B) :=
  ((show Anti K P from KP).tensor (comm_one _)).add
    ((show Anti K Q from KQ).tensor (comm_one _))

theorem join_c {A B U : Mat α} (e : A * U = -(U * B)) :
    Anti (join A B) (C ⊗ U) := by
  unfold Anti join
  rw [add_mul,mul_add,tensor_mul,tensor_mul,tensor_mul,tensor_mul,qc,cp,pc,e]
  simp

theorem join_tr (A B : Mat α) : (join A B)ᵀ = join Aᵀ Bᵀ := by
  rw [join,tr_add,tr_tensor,tr_tensor,P_tr,Q_tr]; rfl

omit [Index α] [DecidableEq α] in
theorem join_on {p : Prop} {A B : Mat α} {x y : α}
    (i j : F) (a : On p (A x y)) (b : On p (B x y)) :
    On p (join A B (i,x) (j,y)) := by
  rcases pq i j with ⟨s,t⟩ | ⟨s,t⟩
  · simpa [join,t] using a.scale s
  · simpa [join,s] using b.scale t

end Split

namespace Coupled
variable (F₀ : Coupled v k α)

def G := join F₀.left.L F₀.right.L + K ⊗ (1 : Mat α)
def N := join F₀.left.S (-F₀.right.S)

theorem gn : Anti F₀.G F₀.N :=
  ((join_anti F₀.left.anti F₀.right.anti.neg).swap.add (join_k _ _).swap).swap

theorem gg : Square F₀.G (1-16*(k:Int)) := by
  have e := (join_sq F₀.left.lsq F₀.right.lsq).add
    ((show Square K (-15) from K_sq).tensor (sq_one (α:=α)))
    (join_k F₀.left.L F₀.right.L).swap
  simpa [G,show 16*((1:Int)-k) + -15 = 1 - 16*k by omega] using e

theorem nn : Square F₀.N (16*(k:Int)) := by
  apply join_sq F₀.left.ssq
  unfold Square; rw [neg_mul,mul_neg,neg_neg]; exact F₀.right.ssq

theorem g_shift {U : Mat α} (f : F₀.Fits U) : Anti F₀.G (C ⊗ U) :=
  ((join_c f.skew).swap.add ((show Anti K C from KC).tensor (comm_one _)).swap).swap

theorem n_shift {U : Mat α} (f : F₀.Fits U) : Anti F₀.N (C ⊗ U) := by
  apply join_c
  rw [mul_neg,neg_neg,f.sym]

theorem gt : F₀.Gᵀ = -F₀.G := by
  rw [G,tr_add,join_tr,tr_tensor,F₀.left.lt,F₀.right.lt,K_tr,tr_one]
  ext; simp [join]; omega

theorem nt : F₀.Nᵀ = F₀.N := by
  rw [N,join_tr,tr_neg,F₀.left.st,F₀.right.st]

theorem outside {U : Mat α} (f : F₀.Fits U) (x y : α) (i j : F) :
    On (F₀.left.pos x ≠ F₀.left.pos y) (minus U (i,x) (j,y)) ∧
    On (F₀.left.pos x ≠ F₀.left.pos y) (plus U (i,x) (j,y)) := by
  have d := (f.duel x y).scale (signC i j) (signC j i)
  simp only [minus,plus,add_at,tr_at,tensor_at,neg_at]
  unfold Duel Sign at d
  unfold On Sign
  grind

/-- Add a final 16-dimensional factor to fill the off-diagonal positions. -/
theorem finish {U : Mat α} (f : F₀.Fits U) (e : v = 2*h+1)
    (norm : U * Uᵀ = ((k:Int)*h) •ₘ 1) : Amicable (16*k*v) := by
  have gu := F₀.g_shift f
  have nu := F₀.n_shift f
  have gut := gu.transpose_right F₀.gt
  have nut := nu.transpose_sym F₀.nt
  have size_eq : size (F × α) = 16*k*v := by simp [F,F₀.left.card,Nat.mul_assoc]
  rw [← size_eq]
  apply extract (F₀.G + minus U) (F₀.N + plus U)
  · simp only [minus,tr_add,F₀.gt,tr_neg,tr_tr]
    ext; simp; omega
  · rw [tr_add,F₀.nt,plus,tr_add,tr_tr]
    ext; simp; omega
  · apply State.recast (F₀.gg.add (minus_sq U norm (flip_gram norm)) (gu.add gut.neg))
    rw [size_eq,e]; simp; grind
  · apply State.recast (F₀.nn.add (plus_sq U norm (flip_gram norm)) (nu.add nut))
    rw [size_eq,e]; simp; grind
  · exact ((F₀.gn.swap.add (nu.add nut.neg)).swap).add
      (((gu.add gut).swap.add (plus_minus U)).swap)
  · intro ⟨i,x⟩ ⟨j,y⟩
    have d := join_on (B := F₀.right.L) i j (F₀.left.sl x y) (by
      rw [F₀.same]; exact F₀.right.sl x y)
    have f₁ := d.add ((on_K i j).mul (on_one x y)) (by grind)
    have f₂ := f₁.add (F₀.outside f x y i j).1 (by grind)
    apply On.change f₂
    grind
  · intro ⟨i,x⟩ ⟨j,y⟩
    have d := join_on (B := -F₀.right.S) i j (F₀.left.ss x y) (by
      rw [F₀.same]; exact (F₀.right.ss x y).neg)
    exact (d.add (F₀.outside f x y i j).2 (by grind)).1 (by grind)

theorem reduce (W : Blocks b α) (fits : ∀ i j, F₀.Fits (W i j)) (e : v = 2*h+1)
    (norm : Rows W (2^b*(k:Int)*h)) : Amicable (16*32^b*k*v) := by
  induction b generalizing k α with
  | zero =>
    have r := norm () ()
    split at r <;> try contradiction
    simp only [bsum,Int.pow_zero,Int.one_mul] at r
    simpa using F₀.finish (fits () ()) e r
  | succ b ih =>
    have r := collapse_rows norm
    have n : (16:Int)*(2^(b+1)*k*h) = 2^b*((32*k:Nat):Int)*h := by
      rw [Int.pow_succ]; simp; grind
    rw [n] at r
    have s := ih F₀.step (collapse W) (fun i j =>
      F₀.fits_select (fits _ _) (fits _ _) (fits _ _) (fits _ _)) r
    simpa only [Nat.pow_succ,Nat.mul_assoc] using s

end Coupled

/-- Each block orients every pair of distinct vertices with one sign.
There is no requirement that two blocks use the same orientation. -/
def Tournament (W : Blocks b (Fin v)) :=
  ∀ i j x y, Duel (x ≠ y) (W i j x y) (W i j y x)

/-- A signed tournament with 2^b by 2^b blocks of order v = 2h+1 and
row Gram 2^b h I yields an amicable pair at exponent 5b+4. -/
theorem tournament_transfer (W : Blocks b (Fin v)) (e : v = 2*h+1) (s : Tournament W)
    (g : Rows W (2^b*(h:Int))) : Amicable (2^(5*b+4)*v) := by
  let F₀ : Coupled v 1 (Fin v) := ⟨unitFrame v,unitFrame v,rfl⟩
  have f (i j) : F₀.Fits (W i j) := by
    refine ⟨?_,comm_one _,s i j⟩
    change (0 : Mat (Fin v)) * W i j = -(W i j * 0)
    rw [zero_mul,mul_zero]; ext; simp
  have d := F₀.reduce W f e (by simpa using g)
  rw [Nat.pow_add,Nat.pow_mul,Nat.mul_comm ((2^5) ^ b) (2^4)]
  simpa using d

#print axioms tournament_transfer
end Skew
