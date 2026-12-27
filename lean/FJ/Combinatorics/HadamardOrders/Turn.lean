import FJ.Combinatorics.HadamardOrders.Masks

/-! Working over the integers, each change of basis is scaled by √8.
A mixed mask carries a further denominator √2. -/
namespace Skew.Growth
open Split Poly
set_option linter.unusedSectionVars false
variable {α ι : Type} [Index α] [DecidableEq α] [Index ι] {k : Nat} {r : Int}

theorem cancel {X Y : Mat α} {n : Int} (hn : n ≠ 0)
    (e : n •ₘ X = n •ₘ Y) : X = Y := by
  ext i j
  exact Int.eq_of_mul_eq_mul_left hn (congrArg (fun Z : Mat α => Z i j) e)

theorem links_cancel {L R : Base α k} {X : Mat α} {n : Int} (hn : n ≠ 0)
    (e : Links L R (n •ₘ X)) : Links L R X := by
  obtain ⟨p,q⟩ := e
  rw [mul_scale,scale_mul] at p q
  exact ⟨cancel hn (p.trans (by ext; simp [Int.mul_neg])),cancel hn q⟩

structure Turn (A : Base α k) where
  W : Mat α
  left : Wᵀ * W = 8 •ₘ 1
  right : W * Wᵀ = 8 •ₘ 1
  H : Mat α
  T : Mat α
  hw : H * W = W * A.H
  tw : T * W = W * A.T
  hs : ∀ i j, On (i ≠ j) (H i j)
  ts : ∀ i j, Sign (T i j)

namespace Turn
variable {A : Base α k} (D : Turn A)

theorem kill {X Y : Mat α} (e : X * D.W = Y * D.W) : X = Y := by
  have p := congrArg (fun Z : Mat α => Z * D.Wᵀ) e
  rw [assoc,assoc,D.right,mul_scale,mul_scale,mul_one,mul_one] at p
  exact cancel (by decide : (8:Int) ≠ 0) p

theorem flip {X Y : Mat α} (h : X * D.W = D.W * Y) : D.Wᵀ * X = Y * D.Wᵀ := by
  apply D.kill
  rw [assoc,assoc,h,← assoc,D.left,scale_mul,mul_scale,one_mul,mul_one]

theorem sq {X Y : Mat α} (h : X * D.W = D.W * Y) {a : Int}
    (e : Square Y a) : Square X a := by
  unfold Square at *
  apply D.kill
  rw [assoc,h,← assoc,h,assoc,e,mul_scale,scale_mul,mul_one,one_mul]

def base : Base α k where
  H := D.H
  T := D.T
  card := A.card
  ht := by
    have e := congrArg tr (D.flip D.hw)
    rw [tr_mul,tr_mul,tr_tr,A.ht,mul_neg] at e
    apply D.kill
    rw [e,neg_mul,D.hw]
  tt := by
    have e := congrArg tr (D.flip D.tw)
    rw [tr_mul,tr_mul,tr_tr,A.tt] at e
    apply D.kill
    rw [e,D.tw]
  anti := by
    unfold Anti
    apply D.kill
    have g : A.H * A.T = -(A.T * A.H) := A.anti
    rw [neg_mul,assoc,assoc,D.tw,D.hw,← assoc,← assoc,D.hw,D.tw,assoc,g,mul_neg,assoc]
  hsq := D.sq D.hw A.hsq
  tsq := D.sq D.tw A.tsq
  hs := D.hs
  ts := D.ts

def pick (s : Bool) : Base α k := if s then D.base else A

end Turn

def SplitSign (a b c d : Int) : Prop :=
  (Sign a ∨ a = 0) ∧ Duel (Sign a) b c ∧ On (Sign a) d

structure Prepared (A : Masks ι α k r) where
  left : Turn A.L
  right : Turn A.R
  row : ι → ι → Mat α
  col : ι → ι → Mat α
  both : ι → ι → Mat α
  eqRow : ∀ i j, 4 •ₘ row i j = left.W * A.B i j
  eqCol : ∀ i j, 4 •ₘ col i j = A.B i j * right.Wᵀ
  eqBoth : ∀ i j, 2 •ₘ both i j = row i j * right.Wᵀ
  signs : ∀ i j x y, SplitSign (A.B i j x y) (col i j x y)
      (row i j x y) (both i j x y)

namespace Prepared
variable {A : Masks ι α k r} (D : Prepared A)

def core (i j : ι) : Bool → Bool → Mat α
  | false,false => A.B i j
  | false,true  => D.col i j
  | true,false  => D.row i j
  | true,true   => D.both i j

theorem row_links (i j : ι) : Links D.left.base A.R (D.row i j) := by
  apply links_cancel (n:=4) (by decide)
  rw [D.eqRow]
  obtain ⟨p,q⟩ := A.link i j
  constructor
  · change D.left.H * _ = _
    rw [← assoc,D.left.hw,assoc,p,mul_neg,assoc]
  · change D.left.T * _ = _
    rw [← assoc,D.left.tw,assoc,q,assoc]

theorem right_links {L : Base α k} {X : Mat α} (p : Links L A.R X) :
    Links L D.right.base (X * D.right.Wᵀ) := by
  obtain ⟨a,b⟩ := p
  constructor
  · change _ = -(X * _ * D.right.H)
    rw [← assoc,a,neg_mul,assoc,assoc,D.right.flip D.right.hw]
  · change _ = X * _ * D.right.T
    rw [← assoc,b,assoc,assoc,D.right.flip D.right.tw]

theorem core_links (i j : ι) (s t : Bool) :
    Links (D.left.pick s) (D.right.pick t) (D.core i j s t) := by
  cases s <;> cases t
  · exact A.link i j
  · apply links_cancel (n:=4) (by decide)
    rw [core,D.eqCol]; exact D.right_links (A.link i j)
  · exact D.row_links i j
  · apply links_cancel (n:=2) (by decide)
    rw [core,D.eqBoth]; exact D.right_links (D.row_links i j)

end Prepared
end Skew.Growth
