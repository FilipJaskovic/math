import FJ.Combinatorics.HadamardOrders.GrowthFrames

/-! The Gram identities for one extension. The two middle factors
are scaled so the calculation can be performed over the integers. -/
namespace Skew.Growth.Prepared
open Split Poly
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {α ι : Type} [Index α] [DecidableEq α] [Index ι] {k : Nat} {r : Int}
  {A : Masks ι α k r} (D : Prepared A)

def f (s : Bool) : Int := if s then 4 else 1
def g (s : Bool) : Int := if s then 2 else 4
def rot (s : Bool) : Mat α := if s then D.left.W else 1

theorem source (i j : ι) (s : Bool) :
    f s •ₘ D.core i j s false = D.rot s * A.B i j := by
  cases s
  · simp [f,core,rot]; ext; simp
  · exact D.eqRow i j

theorem change_col (i j : ι) (s : Bool) :
    g s •ₘ D.core i j s true = D.core i j s false * D.right.Wᵀ := by
  cases s
  · exact D.eqCol i j
  · exact D.eqBoth i j

theorem mult_tr {X Y Z W : Mat α} {a b : Int} (p : a •ₘ X = Z) (q : b •ₘ Y = W) :
    (a*b) •ₘ (X * Yᵀ) = Z * Wᵀ := by
  have t : (b •ₘ Y)ᵀ = b •ₘ Yᵀ := rfl
  rw [← p,← q,t,scale_mul,mul_scale,scale_twice]

theorem right_gram (i u j l : ι) (s a : Bool) :
    (g s * g a) •ₘ (D.core i j s true * (D.core u l a true)ᵀ) =
    8 •ₘ (D.core i j s false * (D.core u l a false)ᵀ) := by
  rw [mult_tr (D.change_col i j s) (D.change_col u l a),tr_mul,tr_tr,assoc,
    ← assoc D.right.Wᵀ,D.right.left,scale_mul,one_mul,mul_scale]

theorem left_gram (i u j l : ι) (s a : Bool) :
    (f s * f a) •ₘ (D.core i j s false * (D.core u l a false)ᵀ) =
    D.rot s * (A.B i j * (A.B u l)ᵀ) * (D.rot a)ᵀ := by
  rw [mult_tr (D.source i j s) (D.source u l a),tr_mul,assoc,assoc,assoc]

theorem compare_col (i u j l : ι) (s a : Bool) :
    (edge s true * (edge a true)ᵀ) ⊗ (D.core i j s true * (D.core u l a true)ᵀ) =
    (edge s false * (edge a false)ᵀ) ⊗ (D.core i j s false * (D.core u l a false)ᵀ) := by
  have outer (s a : Bool) :
      8 •ₘ (edge s true * (edge a true)ᵀ) =
      (g s * g a) •ₘ (edge s false * (edge a false)ᵀ) := by
    cases s <;> cases a <;> apply matrix_check <;> decide +kernel
  apply cancel (n:=8) (by decide)
  rw [scalar_tensor,outer,← scalar_tensor,tensor_scalar,D.right_gram,← tensor_scalar]

theorem mixed_edge (s a t v : Bool) (e : t ≠ v) : edge s t * (edge a v)ᵀ = 0 := by
  cases t <;> cases v <;> try contradiction
  all_goals cases s <;> cases a <;> apply matrix_check <;> decide +kernel

theorem positive (s a : Bool) : f s * f a ≠ 0 := by
  cases s <;> cases a <;> decide

def gram (z : ι) (x y : ι × Bool) : Mat (F × α) :=
  D.block x (z,false) * (D.block y (z,false))ᵀ

theorem expand (i u j l : ι) (s a t : Bool) :
    D.block (i,s) (j,t) * (D.block (u,a) (l,t))ᵀ =
    (edge s false * (edge a false)ᵀ) ⊗ (D.core i j s false * (D.core u l a false)ᵀ) := by
  simp only [block,tr_tensor,tensor_mul]
  cases t
  · rfl
  · exact D.compare_col i u j l s a

theorem same_block (z : ι) (x y w : ι × Bool) :
    D.block x y * (D.block w y)ᵀ = D.gram z x w := by
  rcases x with ⟨i,s⟩
  rcases y with ⟨j,t⟩
  rcases w with ⟨u,a⟩
  rw [gram,D.expand,D.expand]
  apply congrArg (tensor _)
  apply cancel (positive s a)
  rw [D.left_gram,D.left_gram,A.same,A.same]

theorem diff_block (x y w v : ι × Bool) (e : y ≠ v) :
    D.block x y * (D.block w v)ᵀ = 0 := by
  rcases x with ⟨i,s⟩
  rcases y with ⟨j,t⟩
  rcases w with ⟨u,a⟩
  rcases v with ⟨l,b⟩
  by_cases h : t = b
  · subst b
    have ne : j ≠ l := by grind
    have q : D.core i j s false * (D.core u l a false)ᵀ = 0 := by
      apply cancel (positive s a)
      rw [D.left_gram,A.diff _ _ _ _ ne,mul_zero,zero_mul,scale_zero]
    rw [D.expand,q,tensor_zero]
  · simp only [block,tr_tensor,tensor_mul,mixed_edge _ _ _ _ h,zero_tensor]

theorem source_sum (z : ι) :
    2 •ₘ total (fun i => D.core i z true false * (D.core i z true false)ᵀ) =
    r •ₘ 1 := by
  apply cancel (n:=8) (by decide)
  rw [scale_twice,show (8:Int)*2 = f true * f true by decide,← total_scale]
  simp only [D.left_gram,A.same,total_mul,mul_total,A.norm]
  rw [mul_scale,mul_one,scale_mul]
  simp only [rot,if_true,D.left.right,scale_twice,Int.mul_comm r 8]

theorem norm_block (z : ι) : total (fun x => D.gram z x x) = (16*r) •ₘ 1 := by
  rw [total_pair,total_swap]
  simp only [gram,D.expand,total_tensor]
  rw [total_bool]
  have e : Cᵀ * C = 2 •ₘ (Q * Q) := by apply matrix_check; decide +kernel
  simp only [edge,P_tr,tr_tr,e]
  rw [← scalar_tensor,tensor_scalar,D.source_sum]
  simp only [core,A.same,A.norm]
  rw [← add_tensor,norm,scales]

def grow (z : ι) : Masks (ι × Bool) (F × α) (16*k) (16*r) where
  L := joined D.left.pick
  R := joined D.right.pick
  B := D.block
  E := D.gram z
  link := D.block_links
  same := D.same_block z
  diff := D.diff_block
  norm := D.norm_block z

end Skew.Growth.Prepared
