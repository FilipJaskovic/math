import FJ.Combinatorics.HadamardOrders.BlockProduct
import FJ.Combinatorics.HadamardOrders.RealSigns

/-! Lift the four phase matrices to a projective set. The only
field hypotheses for the Gram identity are opposite phases under
transposition and permutation of the projective ratios by a scalar
whose character is -1. -/
namespace Skew.Quartic
open Band Poly Block
set_option linter.unusedSectionVars false

variable {α : Type} [Index α] [DecidableEq α] {s : Bool}
  {a : α → α → Phase}

def paritySign (s : Bool) : Int := if s then -1 else 1

structure Ratios (s : Bool) (a : α → α → Phase) : Prop where
  skew : ∀ i j, i ≠ j → a j i = a i j + (if s then 2 else 0)
  swap : ∀ i j, i ≠ j → ∃ e : α → α,
    (∀ y, ∃ x, ∀ t, e t = y ↔ t = x) ∧ e i = i ∧ e j = j ∧
    ∀ z, z ≠ i → z ≠ j → a i (e z) - a j (e z) = a i z - a j z + 2

def off (T : Phase → Mat Colour) (a : α → α → Phase) : Mat (α × Colour) :=
  packed fun i j => if i = j then 0 else T (a i j)

def conference (a : α → α → Phase) := off G a

theorem basic (x : Phase) : G x * (G x)ᵀ = 16 •ₘ 1 := by
  rw [Mat.ext (gramG x x), show x - x = 0 by revert x; decide +kernel,
      show root 0 = 1 from Mat.ext (show eq16 (root 0) 1 by decide +kernel)]

theorem phase_cancel : ∀ a : Phase, eq16 (root a + root (a+2)) 0 := by decide +kernel

theorem conference_norm (r : Ratios s a) :
    Norm (conference a) (16*((size α:Int)-1)) := by
  apply norm
  apply block_ext
  intro i j
  rw [site_mul,site_scale,site_one]
  by_cases e : i = j
  · subst j
    rw [if_pos rfl,← off_constant i]
    apply total_congr; intro k
    by_cases h : i = k <;> simp [conference,off,h,basic]
  rw [if_neg e,scale_zero]
  obtain ⟨f,u,v,w,c⟩ := r.swap i j e
  apply cancellation _ f u
  intro k
  by_cases hi : k = i
  · subst k; simp [conference,off,v]
  by_cases hj : k = j
  · subst k; simp [conference,off,w]
  have fk {t : α} (g : f t = t) (n : k ≠ t) : t ≠ f k := by
    obtain ⟨b,z⟩ := u t
    intro eq
    exact n (((z k).mp eq.symm).trans ((z t).mp g).symm)
  simp only [conference,off,site_pack,site_tr,if_neg (Ne.symm hi),if_neg (Ne.symm hj),
    if_neg (fk v hi),if_neg (fk w hj),Mat.ext (gramG _ _),c k hi hj]
  rw [← scale_add,Mat.ext (phase_cancel _),scale_zero]

theorem conference_symmetry (r : Ratios s a) :
    (conference a)ᵀ = paritySign s •ₘ conference a := by
  apply block_ext; intro i j
  by_cases e : i = j
  · simp [conference,off,e,scale_zero]
  simp only [conference,off,site_tr,site_pack,site_scale,if_neg e,if_neg (Ne.symm e),
    Mat.ext (symG _),r.skew i j e]
  have z : ∀ x : Phase, x + 0 = x := by decide +kernel
  cases s <;> ext x y <;> simp [paritySign,Mat.ext (add_two _),z]

theorem inside (α : Type) [Index α] [DecidableEq α] : Norm ((1 : Mat α) ⊗ D) 16 := by
  have t : Norm (1 : Mat α) 1 := by apply norm; ext; simp
  exact tensor_norm t normD

theorem conference_oppose (a : α → α → Phase) :
    (1 ⊗ D) * conference a = -(conference a * (1 ⊗ D)ᵀ) := by
  apply block_ext; intro i j
  rw [site_neg,tr_tensor,tr_one,site_left,site_right]
  by_cases e : i = j <;> simp [conference,off,e,Mat.ext (opposeD _)]

theorem conference_partner (a : α → α → Phase) :
    16 •ₘ off partnerG a = (1 ⊗ D)ᵀ * conference a * (1 ⊗ D) := by
  apply block_ext; intro i j
  rw [site_scale,tr_tensor,tr_one,site_right,site_left,assoc]
  by_cases e : i = j
  · simp [conference,off,e,scale_zero]
  simp only [conference,off,site_pack,if_neg e,Mat.ext (changeD _)]
  rw [← assoc,normD.cols,scale_mul,one_mul]

theorem field_blocks (r : Ratios s a) :
    Norm (conference a) (16*((size α:Int)-1)) ∧
    (conference a)ᵀ = paritySign s •ₘ conference a ∧
    (1 ⊗ D) * conference a = -(conference a * (1 ⊗ D)ᵀ) ∧
    16 •ₘ off partnerG a = (1 ⊗ D)ᵀ * conference a * (1 ⊗ D) ∧
    ∀ i j x y, On (i ≠ j) (conference a (i,x) (j,y)) ∧
      On (i ≠ j) (off partnerG a (i,x) (j,y)) := by
  refine ⟨conference_norm r,conference_symmetry r,conference_oppose a,conference_partner a,?_⟩
  intro i j x y
  by_cases e : i = j
  · simp [On,conference,off,packed,e]
  · simpa [On,Sign,conference,off,packed,e] using
      And.intro (fullG (a i j) x y) (fullPartner (a i j) x y)

end Skew.Quartic
