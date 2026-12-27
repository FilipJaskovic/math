import FJ.Combinatorics.HadamardOrders.Selector
import FJ.Combinatorics.HadamardOrders.Gram

/-! Block rows and columns are indexed by binary strings. Eliminate one pair
of leading bits at a time. The block order grows by 32, the squared norm by 16. -/
namespace Skew
open Split
set_option linter.unusedSectionVars false

def Bits : Nat → Type
  | 0 => Unit
  | n+1 => Bool × Bits n

variable {α β : Type} [Index α] [Index β] [DecidableEq α] [DecidableEq β]
variable {b v k h : Nat}

def bsum : (n : Nat) → (Bits n → Mat α) → Mat α
  | 0, f => f ()
  | n+1, f => bsum n (fun t => f (false,t) + f (true,t))

theorem bsum_add (n : Nat) (f g : Bits n → Mat α) :
    bsum n (fun t => f t + g t) = bsum n f + bsum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [bsum]
    rw [← ih]
    apply congrArg (bsum n)
    funext t; ext; simp only [add_at]; omega

theorem bsum_tensor (U : Mat β) (n : Nat) (f : Bits n → Mat α) :
    bsum n (fun t => U ⊗ f t) = U ⊗ bsum n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [bsum,← tensor_add,ih]

abbrev Blocks (n : Nat) (α : Type) := Bits n → Bits n → Mat α

/-- This is WWᵀ = a I in block notation. -/
def Rows (W : Blocks b α) (a : Int) : Prop := by
  classical
  exact ∀ i j, bsum b (fun t => W i t * (W j t)ᵀ) =
    if i = j then a •ₘ (1 : Mat α) else 0

def collapse (W : Blocks (b+1) α) : Blocks b (J × α) :=
  fun i j => select (W (false,i) (false,j)) (W (false,i) (true,j))
    (W (true,i) (false,j)) (W (true,i) (true,j))

theorem collapse_rows {W : Blocks (b+1) α} {a : Int} (e : Rows W a) :
    Rows (collapse W) (16*a) := by
  classical
  intro i j
  simp only [collapse,select_mul,bsum_add,bsum_tensor]
  have z (u v : Bool) :
      bsum b (fun t => W (u,i) (false,t) * (W (v,j) (false,t))ᵀ) +
      bsum b (fun t => W (u,i) (true,t) * (W (v,j) (true,t))ᵀ) =
      if u = v ∧ i = j then a •ₘ (1 : Mat α) else 0 := by
    have r := e (u,i) (v,j)
    rw [bsum,bsum_add] at r
    rw [r]
    split <;> split <;> first | rfl | grind
  rw [z,z,z,z]
  by_cases d : i = j
  · simp [d,← add_tensor,partition,scales]
  · simp [d]

/-- The diagonal (equal vertex) part of the construction. -/
structure Frame (v k : Nat) (α : Type) [Index α] [DecidableEq α] where
  pos : α → Fin v
  L : Mat α
  S : Mat α
  card : size α = k*v
  lt : Lᵀ = -L
  st : Sᵀ = S
  lsq : Square L (1-(k:Int))
  ssq : Square S (k:Int)
  anti : Anti L S
  sl : ∀ i j, On (pos i = pos j ∧ i ≠ j) (L i j)
  ss : ∀ i j, On (pos i = pos j) (S i j)

def unitFrame (v : Nat) : Frame v 1 (Fin v) where
  pos := id
  L := 0
  S := 1
  card := by simp
  lt := by ext; simp
  st := tr_one
  lsq := by unfold Square; ext; simp
  ssq := sq_one
  anti := by unfold Anti; ext; simp
  sl := by intro i j; simp [On]
  ss := on_one

namespace Frame
variable (F₀ : Frame v k α)

def step (E : Tile) : Frame v (32*k) (J × α) where
  pos i := F₀.pos i.2
  L := E.T ⊗ F₀.L + E.H ⊗ (1 : Mat α)
  S := E.T ⊗ F₀.S
  card := by simp [J,F₀.card,Nat.mul_assoc]
  lt := by
    simp only [tr_add,tr_tensor,E.tt,E.ht,F₀.lt,tr_one,tensor_neg,neg_tensor]
    ext; simp; omega
  st := by rw [tr_tensor,E.tt,F₀.st]
  lsq := by
    have e := (E.tsq.tensor F₀.lsq).add (E.hsq.tensor (sq_one (α:=α)))
      (E.antiHT.swap.tensor (comm_one _).swap)
    simpa [show 32*((1:Int)-k) + -31 = 1 - 32*k by omega] using e
  ssq := by simpa using E.tsq.tensor F₀.ssq
  anti := (((comm_self E.T).tensorAnti F₀.anti).swap.add
    (E.antiHT.tensor (comm_one _)).swap).swap
  sl := by
    intro ⟨i,x⟩ ⟨j,y⟩
    apply On.change (((F₀.sl x y).scale (E.tsign i j)).add
      ((E.hsign i j).mul (on_one x y)) (by grind))
    grind
  ss := fun i j => (F₀.ss i.2 j.2).scale (E.tsign i.1 j.1)

end Frame

/-- Two backgrounds with the same vertex map. They need not be equal. -/
structure Coupled (v k : Nat) (α : Type) [Index α] [DecidableEq α] where
  left : Frame v k α
  right : Frame v k α
  same : left.pos = right.pos

namespace Coupled
variable (F₀ : Coupled v k α)

def step : Coupled v (32*k) (J × α) where
  left := F₀.left.step leftTile
  right := F₀.right.step rightTile
  same := funext fun i => congrFun F₀.same i.2

structure Fits (U : Mat α) : Prop where
  skew : F₀.left.L * U = -(U * F₀.right.L)
  sym : F₀.left.S * U = U * F₀.right.S
  duel : ∀ i j, Duel (F₀.left.pos i ≠ F₀.left.pos j) (U i j) (U j i)

theorem fits_select {a b c d : Mat α}
    (fa : F₀.Fits a) (fb : F₀.Fits b) (fc : F₀.Fits c) (fd : F₀.Fits d) :
    F₀.step.Fits (select a b c d) := by
  have skew {D : Mat J} {U : Mat α} (e : Compatible D) (f : F₀.Fits U) :
      F₀.step.left.L * (D ⊗ U) = -(D ⊗ U * F₀.step.right.L) := by
    change (TL ⊗ F₀.left.L + HL ⊗ 1) * (D ⊗ U) =
      -(D ⊗ U * (TR ⊗ F₀.right.L + HR ⊗ 1))
    rw [add_mul,mul_add,tensor_mul,tensor_mul,tensor_mul,tensor_mul,e.sym,f.skew,
      e.skew,one_mul,mul_one,neg_tensor,tensor_neg]
    ext; simp; omega
  have sym {D : Mat J} {U : Mat α} (e : Compatible D) (f : F₀.Fits U) :
      F₀.step.left.S * (D ⊗ U) = D ⊗ U * F₀.step.right.S := by
    change TL ⊗ F₀.left.S * (D ⊗ U) = D ⊗ U * (TR ⊗ F₀.right.S)
    rw [tensor_mul,tensor_mul,e.sym,f.sym]
  refine ⟨?_,?_, fun i j => select_duel _ _ _ _ (fa.duel i.2 j.2) (fb.duel i.2 j.2)
      (fc.duel i.2 j.2) (fd.duel i.2 j.2) i.1 j.1⟩
  · simp only [select,add_mul,mul_add,skew c₀₀ fa,skew c₀₁ fb,skew c₁₀ fc,skew c₁₁ fd]
    ext; simp; omega
  · simp only [select,add_mul,mul_add,sym c₀₀ fa,sym c₀₁ fb,sym c₁₀ fc,sym c₁₁ fd]

end Coupled
end Skew
