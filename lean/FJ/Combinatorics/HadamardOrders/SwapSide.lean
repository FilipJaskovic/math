import FJ.Combinatorics.HadamardOrders.Masks

/-! Interchange the coordinates on the column side of a product selector.
The right frame is conjugated and the row Gram is unchanged. -/
namespace Skew.Opposite
open Index Poly
set_option linter.unusedSectionVars false

variable {α ι : Type} [Index α] [DecidableEq α] [Index ι] {k : Nat} {r : Int}

def col (X : Mat (α × α)) : Mat (α × α) := ⟨fun i j => X i j.swap⟩
def both (X : Mat (α × α)) : Mat (α × α) := ⟨fun i j => X i.swap j.swap⟩

theorem swap_sum (f : α × α → Int) :
    sum elems (fun x : α × α => f x.swap) = sum elems f := by
  change sum (pairs elems elems) _ = sum (pairs elems elems) _
  rw [sum_pairs,sum_pairs]
  exact sum_swap _ _ (fun x y => f (y,x))

theorem both_mul (X Y : Mat (α × α)) : both X * both Y = both (X*Y) := by
  ext i j
  exact swap_sum (fun x => X i.swap x * Y x j.swap)

theorem col_mul (X Y : Mat (α × α)) : col X * both Y = col (X*Y) := by
  ext i j
  exact swap_sum (fun x => X i x * Y x j.swap)

theorem col_gram (X Y : Mat (α × α)) : col X * (col Y)ᵀ = X * Yᵀ := by
  ext i j
  exact swap_sum (fun x => X i x * Y j x)

theorem both_square {X : Mat (α × α)} {s : Int} (p : Square X s) :
    Square (both X) s := by
  unfold Square at *
  rw [both_mul,p]
  ext ⟨i,j⟩ ⟨u,v⟩
  simp [both]

def flipped (A : Base (α × α) k) : Base (α × α) k where
  H := both A.H
  T := both A.T
  card := A.card
  ht := congrArg both A.ht
  tt := congrArg both A.tt
  anti := by
    unfold Anti
    rw [both_mul,both_mul,A.anti]
    rfl
  hsq := both_square A.hsq
  tsq := both_square A.tsq
  hs i j := (A.hs i.swap j.swap).change (by simp)
  ts i j := A.ts i.swap j.swap

theorem col_link {X : Mat (α × α)} {L R : Base (α × α) k}
    (p : Links L R X) : Links L (flipped R) (col X) := by
  constructor
  · change col (L.H * X) = -(col X * both R.H)
    rw [col_mul,p.skew]
    rfl
  · change col (L.T * X) = col X * both R.T
    rw [col_mul,p.sym]

def twist (D : Masks (ι × ι) (α × α) k r) : Masks (ι × ι) (α × α) k r where
  L := D.L
  R := flipped D.R
  B i j := col (D.B i j.swap)
  E := D.E
  link _ _ := col_link (D.link _ _)
  same := by intro i j u; rw [col_gram,D.same]
  diff := by
    intro i j u v ne
    rw [col_gram,D.diff _ _ _ _ (by simpa)]
  norm := D.norm

end Skew.Opposite
