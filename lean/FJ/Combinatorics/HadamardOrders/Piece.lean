import FJ.Combinatorics.HadamardOrders.Clock
import FJ.Combinatorics.HadamardOrders.Evaluation

/-! The row and column Gram identity of the complete quadratic and
quartic piece, including the packet evaluated at the inverse clock. -/
namespace Skew.Quartic
open Band Poly Block Evaluation
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 512

variable {α β κ : Type} [Index α] [DecidableEq α] [Index β] [DecidableEq β]
  [Index κ] [DecidableEq κ] {s : Bool} {a : α → α → Phase}
  {f : α → α} {w : α → Bool} {adj : β → β → Prop}
  {S X Y : Mat β} {t : Int} {r : Nat} {V : Fin r → Mat κ}

def H : Mat Bool := ⟨fun i j => if i && j then -1 else 1⟩
theorem normH : Norm H 2 := by
  apply norm; ext i j; cases i <;> cases j <;> decide +kernel

theorem norm1 (α : Type) [Index α] [DecidableEq α] : Norm (1 : Mat α) 1 := by
  apply norm; ext; simp

def liftBlock (κ : Type) [Index κ] [DecidableEq κ] (M : Mat β) : Mat ((β × Bool) × κ) :=
  M ⊗ (1 : Mat Bool) ⊗ (1 : Mat κ)
def liftHalf (κ : Type) [Index κ] [DecidableEq κ] (M : Mat β) : Mat ((β × Bool) × κ) :=
  M ⊗ H ⊗ (1 : Mat κ)

theorem liftBlock_norm {m : Int} {M : Mat β} (h : Norm M m) :
    Norm (liftBlock κ M) m := by
  simpa only [liftBlock,Int.mul_one] using tensor_norm (tensor_norm h (norm1 Bool)) (norm1 κ)

theorem liftHalf_norm {m : Int} {M : Mat β} (h : Norm M m) :
    Norm (liftHalf κ M) (m*2) := by
  simpa only [liftHalf,Int.mul_one] using tensor_norm (tensor_norm h normH) (norm1 κ)

def core (S B : Mat β) (a : α → α → Phase) :=
  half S B (conference a) (1 ⊗ D)

def other (S B : Mat β) (a : α → α → Phase) :=
  (1+S)ᵀ ⊗ (off partnerG a)ᵀ + Bᵀ ⊗ ((1 : Mat α) ⊗ D)ᵀ

def colour (β α : Type) [Index β] [DecidableEq β] [Index α] [DecidableEq α] :=
  (1 : Mat β) ⊗ ((1 : Mat α) ⊗ D)

theorem change (S B : Mat β) (a : α → α → Phase) :
    16 •ₘ other S B a = (colour β α)ᵀ * (core S B a)ᵀ * colour β α := by
  have g := congrArg tr (conference_partner a)
  rw [tr_scale,tr_mul,tr_mul,tr_tr,← assoc] at g
  simp only [colour,core,half,tr_tensor,tr_one,tr_add,mul_add,add_mul,tensor_mul,
    one_mul,mul_one]
  rw [← show (16 : Int) •ₘ (off partnerG a)ᵀ =
          (1 ⊗ Dᵀ) * (conference a)ᵀ * (1 ⊗ D) by simpa using g]
  rw [assoc Dᵀ Dᵀ D,normD.cols,mul_scale,mul_one]
  ext i j; simp only [other,add_at,scale_at,tensor_at,tr_tensor,tr_one,tr_add]; grind

theorem lift_change (S B : Mat β) (a : α → α → Phase) :
    16 •ₘ liftHalf κ (other S B a) =
      (liftBlock κ (colour β α))ᵀ * (liftHalf κ (core S B a))ᵀ * liftBlock κ (colour β α) := by
  have ht : Hᵀ = H := by ext x y; cases x <;> cases y <;> rfl
  simp only [liftHalf,liftBlock,tr_tensor,tr_one,ht,tensor_mul,one_mul,mul_one,← change]
  ext i j; simp only [scale_at,tensor_at]; grind

def sh (β : Type) [DecidableEq β] [Index β] (s : Bool) (f : α → α) (w : α → Bool) :=
  ((1 : Mat β) ⊗ (clock s f w)ᵀ) ⊗ (1 : Mat Bool)

def label (s : Bool) (S X Y : Mat β) (a : α → α → Phase)
    (f : α → α) (w : α → Bool) (V : Fin r → Mat κ) :=
  let B := if s then Y else X
  join (paritySign s) (liftHalf κ (core S B a)) (liftHalf κ (other S B a))
    (evaluate (sh β s f w) V * liftBlock κ (colour β α))

theorem main_norm (c : Cube.Data adj S X Y t) (u : Ratios s a) :
    Norm (core S (if s then Y else X) a) (16*((t+1)*(size α:Int)-1)) := by
  let B := if s then Y else X
  have h : Norm B t ∧ Bᵀ = paritySign s •ₘ B ∧ Anti S B := by
    obtain ⟨⟨bn,bt,bo⟩,⟨cn,ct,co⟩⟩ := from_cube c
    cases s
    · refine ⟨bn,?_,bo⟩
      change Xᵀ = 1 •ₘ X
      rw [bt]; ext; simp
    · refine ⟨cn,?_,co⟩
      change Yᵀ = (-1) •ₘ Y
      rw [ct]; ext; simp
  simpa only [core,B,Int.sub_add_cancel] using half_norm c h.1 h.2.1 h.2.2 (conference_norm u)
    (conference_symmetry u) (inside α) (conference_oppose a)

/-- The Gram scalar is 2d(m-1) for m=(t+1)L+r. -/
theorem label_norm (c : Cube.Data adj S X Y t) (u : Ratios s a)
    (q : Rotation s a f w) (g : Normal V (2*r)) :
    Norm (label s S X Y a f w V) (32*((t+1)*(size α:Int)+r-1)) := by
  have d : Norm (liftBlock κ (colour β α)) 16 :=
    liftBlock_norm (tensor_norm (norm1 β) (inside α))
  have z : Norm (sh β s f w) 1 :=
    tensor_norm (tensor_norm (norm1 β) (clock_norm q).rev) (norm1 Bool)
  have e : paritySign s * paritySign s = 1 := by cases s <;> decide +kernel
  have m := piece (liftHalf_norm (κ:=κ) (main_norm c u)) d (by decide)
    (lift_change _ _ _) (evaluate_norm z g)
    (commute ((clock_half q S (if s then Y else X)).swap.tensor (comm_one H).swap) V) e
  rw [show 32*((t+1)*(size α:Int)+r-1) = 16*((t+1)*(size α:Int)-1)*2 + 2*r*16 by omega]
  exact m

theorem label_doubled (c : Cube.Data adj S X Y t) (u : Ratios s a)
    (q : Rotation s a f w) (g : Normal V (2*r)) :
    Norm (doubled (paritySign s) (label s S X Y a f w V)) (32*((t+1)*(size α:Int)+r-1)) :=
  double_norm (s:=paritySign s) (label_norm c u q g) (by cases s <;> decide +kernel)

end Skew.Quartic
