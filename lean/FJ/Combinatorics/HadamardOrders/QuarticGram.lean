import FJ.Combinatorics.HadamardOrders.Cube

/-! Integer matrix proof of the diagonal halves, the change of
basis between them, the crossed band and the doubled piece. -/
namespace Skew.Quartic
open Band Poly
set_option linter.unusedSectionVars false

variable {α β : Type} [Index α] [DecidableEq α] [Index β] [DecidableEq β]
  {adj : α → α → Prop} {S X Y B M E N V D : Mat α} {G K : Mat β} {t p d s m n : Int}

theorem norm {A : Mat α} {a : Int} (r : A * Aᵀ = a •ₘ 1) : Norm A a := ⟨r,flip_gram r⟩

theorem upper_norm (c : Cube.Data adj S X Y t) : Norm (1+S) (t+1) := by
  apply norm
  have sq := c.ss
  unfold Square at sq
  simp only [tr_add,tr_one,c.st,mul_add,add_mul,mul_neg,one_mul,mul_one,sq]
  ext i j; simp only [add_at,scale_at,neg_at]; grind

theorem from_cube (c : Cube.Data adj S X Y t) :
    (Norm X t ∧ Xᵀ = X ∧ Anti S X) ∧ (Norm Y t ∧ Yᵀ = -Y ∧ Anti S Y) := by
  refine ⟨⟨norm ?_, c.xt, c.sx⟩,⟨norm ?_, c.yt, c.sy⟩⟩
  · rw [c.xt]; exact c.xx
  · have eq := c.yy
    unfold Square at eq
    rw [c.yt,mul_neg,eq]
    ext; simp [Int.neg_mul]

def half (S B : Mat α) (G K : Mat β) : Mat (α × β) := (1+S) ⊗ G + B ⊗ K

/-- K is the sitewise extension of D. The sign s specifies the
symmetries of B and G. -/
theorem half_norm (c : Cube.Data adj S X Y t) (b : Norm B t)
    (bs : Bᵀ = s •ₘ B) (ab : Anti S B) (g : Norm G (d*p))
    (gs : Gᵀ = s •ₘ G) (k : Norm K d) (kg : K * G = -(G*Kᵀ)) :
    Norm (half S B G K) (d*((t+1)*(p+1)-1)) := by
  have e : (1+S)*B = B*(1+S)ᵀ := by
    unfold Anti at ab
    rw [tr_add,tr_one,c.st,add_mul,one_mul,mul_add,mul_one,mul_neg,ab]
  have z : ((1+S) ⊗ G) * (B ⊗ K)ᵀ + (B ⊗ K) * ((1+S) ⊗ G)ᵀ = 0 := by
    simp only [tr_tensor,tensor_mul,bs,gs,mul_scale,e,kg]
    ext i j; simp only [add_at,tensor_at,scale_at,neg_at,zero_at]; grind
  have a := (tensor_norm (upper_norm c) g).rows
  have q := (tensor_norm b k).rows
  apply norm
  unfold half
  rw [tr_add,mul_add,add_mul,add_mul,a,q]
  ext i j
  have h := congrArg (fun T : Mat (α × β) => T i j) z
  simp only [add_at,scale_at,zero_at] at h ⊢
  grind

/-- A scaled orthogonal change of basis is written without division. -/
theorem partner (m0 : Norm M m) (k : Norm D d) (p0 : d ≠ 0)
    (a : d •ₘ E = Dᵀ * Mᵀ * D) :
    Norm E m ∧ M * D = D * Eᵀ := by
  have cancel {U W : Mat α} (e : d •ₘ U = d •ₘ W) : U = W := by
    ext i j
    have g := congrArg (fun T : Mat α => T i j) e
    exact Int.eq_of_mul_eq_mul_left p0 g
  have v := congrArg tr a
  rw [tr_scale,tr_mul,tr_mul,tr_tr,tr_tr] at v
  have l : M * D = D * Eᵀ := by
    apply cancel
    rw [← mul_scale (X:=D),v,← assoc D,k.rows,scale_mul,one_mul]
  have w := (m0.prod k).cols
  rw [l,tr_mul,tr_tr,assoc,← assoc Dᵀ,k.cols,scale_mul,one_mul,mul_scale,
    Int.mul_comm m,← twice] at w
  exact ⟨norm (cancel w), l⟩

def join (s : Int) (M E N : Mat α) :=
  quad M N (s •ₘ Nᵀ) (-(s •ₘ E))

theorem join_norm (a : Norm M m) (e : Norm E m) (b : Norm N n)
    (l : M*N = N*Eᵀ) (h : s*s=1) : Norm (join s M E N) (m+n) := by
  have u := congrArg tr l
  rw [tr_mul,tr_mul,tr_tr] at u
  have z (x : Mat α) : x + -x = 0 := by ext; simp; omega
  have one (x : Mat α) : 1 •ₘ x = x := by ext; simp
  apply norm
  simp only [join,quad_tr,tr_neg,tr_scale,tr_tr,quad_mul,neg_mul,mul_neg,Skew.neg_neg]
  simp only [scale_mul,mul_scale,twice,h,one,l,u,z]
  rw [a.rows,e.rows,b.rows,b.cols,quad_one]

theorem piece (a : Norm M m) (k : Norm D d) (p0 : d ≠ 0)
    (e : d •ₘ E = Dᵀ * Mᵀ * D) (v : Norm V n) (c : Comm M V)
    (h : s*s=1) : Norm (join s M E (V*D)) (m+n*d) := by
  obtain ⟨en,l⟩ := partner a k p0 e
  apply join_norm a en (v.prod k) _ h
  unfold Comm at c
  rw [← assoc,c,assoc,l,assoc]

def doubled (s : Int) (M : Mat α) := quad 0 M (s •ₘ Mᵀ) 0

theorem double_norm (a : Norm M m) (h : s*s=1) : Norm (doubled s M) m := by
  have b : Norm (0 : Mat α) 0 := by
    apply norm; ext; simp
  have g := join_norm b b a (by simp) h
  simpa only [join,doubled,show s •ₘ (0 : Mat α) = 0 by ext; simp,Band.neg_zero,Int.zero_add] using g

end Skew.Quartic
