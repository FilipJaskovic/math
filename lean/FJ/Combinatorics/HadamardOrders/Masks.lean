import FJ.Combinatorics.HadamardOrders.TriStep

/-! A selector is a family of matrices between two frames. Its Gram
identity tensors independently of any support condition. -/
namespace Skew
open Poly Split Index
open scoped Classical
set_option linter.unusedSectionVars false

variable {α β I J' : Type} [Index α] [Index β] [Index I] [Index J']
  [DecidableEq α] [DecidableEq β] {k l : Nat} {r s : Int}

structure Base (α : Type) [Index α] [DecidableEq α] (k : Nat) where
  H : Mat α
  T : Mat α
  card : size α = k
  ht : Hᵀ = -H
  tt : Tᵀ = T
  anti : Anti H T
  hsq : Square H (1-(k:Int))
  tsq : Square T k
  hs : ∀ i j, On (i ≠ j) (H i j)
  ts : ∀ i j, Sign (T i j)

def Split.Tile.base (E : Tile) : Base J 32 :=
  ⟨E.H,E.T,size_fin _,E.ht,E.tt,E.antiHT,E.hsq,E.tsq,E.hsign,E.tsign⟩

namespace Base

def product (A : Base α k) (B : Base β l) : Base (α × β) (k*l) where
  H := A.T ⊗ B.H + A.H ⊗ (1 : Mat β)
  T := A.T ⊗ B.T
  card := by rw [size_prod,A.card,B.card]
  ht := by
    simp only [tr_add,tr_tensor,A.tt,A.ht,B.ht,tr_one,tensor_neg,neg_tensor]
    ext; simp; omega
  tt := by rw [tr_tensor,A.tt,B.tt]
  anti := (((comm_self A.T).tensorAnti B.anti).swap.add
    (A.anti.tensor (comm_one _)).swap).swap
  hsq := by
    have e := (A.tsq.tensor B.hsq).add (A.hsq.tensor (sq_one (α:=β)))
      (A.anti.swap.tensor (comm_one _).swap)
    rw [show (k:Int)*(1-l)+(1-k)*1 = 1-↑(k*l) by simp; grind] at e
    exact e
  tsq := by simpa using A.tsq.tensor B.tsq
  hs := by
    intro ⟨i,x⟩ ⟨j,y⟩
    exact (((B.hs x y).scale (A.ts i j)).add
      ((A.hs i j).mul (on_one x y)) (by grind)).change (by grind)
  ts := fun i j => sign_mul (A.ts _ _) (B.ts _ _)

def over (A : Base α k) (v : Nat) : Frame v k (α × Fin v) where
  pos := Prod.snd
  L := A.H ⊗ (1 : Mat (Fin v))
  S := A.T ⊗ (1 : Mat (Fin v))
  card := by rw [size_prod,A.card,size_fin]
  lt := by rw [tr_tensor,A.ht,tr_one,neg_tensor]
  st := by rw [tr_tensor,A.tt,tr_one]
  lsq := by simpa using A.hsq.tensor (sq_one (α:=Fin v))
  ssq := by simpa using A.tsq.tensor (sq_one (α:=Fin v))
  anti := A.anti.tensor (comm_one _)
  sl := fun ⟨i,x⟩ ⟨j,y⟩ => ((A.hs i j).mul (on_one x y)).change (by grind)
  ss := fun ⟨i,x⟩ ⟨j,y⟩ => (on_one x y).scale (A.ts i j)

end Base

structure Links (L R : Base α k) (X : Mat α) : Prop where
  skew : L.H * X = -(X * R.H)
  sym : L.T * X = X * R.T

theorem Links.tensor {L R : Base α k} {A B : Base β l} {X : Mat α} {Y : Mat β}
    (p : Links L R X) (q : Links A B Y) : Links (L.product A) (R.product B) (X ⊗ Y) := by
  constructor
  · simp only [Base.product,add_mul,mul_add,tensor_mul,p.sym,p.skew,q.skew,
      neg_tensor,tensor_neg,one_mul,mul_one]
    ext; simp; omega
  · simp only [Base.product,tensor_mul,p.sym,q.sym]

theorem Links.add {L R : Base α k} {X Y : Mat α} (p : Links L R X)
    (q : Links L R Y) : Links L R (X+Y) := by
  constructor
  · rw [mul_add,add_mul,p.skew,q.skew]; ext; simp; omega
  · rw [mul_add,add_mul,p.sym,q.sym]

theorem Links.neg {L R : Base α k} {X : Mat α} (p : Links L R X) : Links L R (-X) := by
  constructor
  · rw [mul_neg,neg_mul,p.skew]
  · rw [mul_neg,neg_mul,p.sym]

structure Masks (I α : Type) [Index I] [Index α] [DecidableEq α] (k : Nat) (r : Int) where
  L : Base α k
  R : Base α k
  B : I → I → Mat α
  E : I → I → Mat α
  link : ∀ i j, Links L R (B i j)
  same : ∀ i j u, B i j * (B u j)ᵀ = E i u
  diff : ∀ i j u v, j ≠ v → B i j * (B u v)ᵀ = 0
  norm : total (fun i => E i i) = r •ₘ 1

namespace Masks
variable (A : Masks I α k r) (D : Masks J' β l s)

theorem left_sum (f : I → Mat α) (Y : Mat β) :
    total (fun i => f i ⊗ Y) = total f ⊗ Y := by
  ext i j; simp only [total_at,tensor_at,sum_scale_right]

def product : Masks (I × J') (α × β) (k*l) (r*s) where
  L := A.L.product D.L
  R := A.R.product D.R
  B i j := A.B i.1 j.1 ⊗ D.B i.2 j.2
  E i j := A.E i.1 j.1 ⊗ D.E i.2 j.2
  link i j := (A.link _ _).tensor (D.link _ _)
  same := by intro i j u; rw [tr_tensor,tensor_mul,A.same,D.same]
  diff := by
    intro i j u v ne
    rw [tr_tensor,tensor_mul]
    by_cases h : j.1 = v.1
    · rw [D.diff _ _ _ _ (fun e => ne (Prod.ext h e)),tensor_zero]
    · rw [A.diff _ _ _ _ h,zero_tensor]
  norm := by
    rw [total_pair]
    simp only [total_tensor,left_sum,D.norm,A.norm,scales]

def reindex (e : J' → I) (h : ∀ y, ∃ x, ∀ t, e t = y ↔ t = x) : Masks J' α k r where
  L := A.L
  R := A.R
  B i j := A.B (e i) (e j)
  E i j := A.E (e i) (e j)
  link _ _ := A.link _ _
  same _ _ _ := A.same _ _ _
  diff := by
    intro i j u v ne
    apply A.diff
    obtain ⟨x,g⟩ := h (e v)
    exact fun z => ne (((g j).mp z).trans ((g v).mp rfl).symm)
  norm := (total_reindex e h (fun i => A.E i i)).trans A.norm

end Masks
end Skew
