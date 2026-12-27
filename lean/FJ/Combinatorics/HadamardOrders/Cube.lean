import FJ.Combinatorics.HadamardOrders.BandLabel

/-! Add two bits of the slot cube together. In each pair the two
signs in the second skew sum are +1 and -1. -/
namespace Skew.Cube
open Band
set_option linter.unusedSectionVars false

abbrev Four := Fin 4

def table (l : List (List Int)) : Mat Four :=
  ⟨fun i j => ((l[i.val]?.getD [])[j.val]?).getD 0⟩

def J : Mat Four := table [
  [ 0, 1, 1, 0],
  [-1, 0, 0, 1],
  [-1, 0, 0,-1],
  [ 0,-1, 1, 0]]
def F : Mat Four := table [
  [ 0, 1, 1, 0],
  [ 1, 0, 0, 1],
  [ 1, 0, 0,-1],
  [ 0, 1,-1, 0]]
def R : Mat Four := table [
  [ 0,-1, 1, 0],
  [ 1, 0, 0, 1],
  [-1, 0, 0, 1],
  [ 0,-1,-1, 0]]
def Z : Mat Four := table [
  [ 1, 0, 0, 0],
  [ 0,-1, 0, 0],
  [ 0, 0,-1, 0],
  [ 0, 0, 0, 1]]

def near (i j : Four) := (i.val / 2 + i.val) % 2 ≠ (j.val / 2 + j.val) % 2

abbrev eq4 (A B : Mat Four) := ∀ i j, A i j = B i j

theorem jz : Anti J Z := Mat.ext (show eq4 (J*Z) (-(Z*J)) by decide +kernel)
theorem fz : Anti F Z := Mat.ext (show eq4 (F*Z) (-(Z*F)) by decide +kernel)
theorem rz : Anti R Z := Mat.ext (show eq4 (R*Z) (-(Z*R)) by decide +kernel)
theorem jf : Anti J F := Mat.ext (show eq4 (J*F) (-(F*J)) by decide +kernel)
theorem jr : Anti J R := Mat.ext (show eq4 (J*R) (-(R*J)) by decide +kernel)
theorem jj : Square J (-2) := Mat.ext (show eq4 (J*J) ((-2) •ₘ 1) by decide +kernel)
theorem ff : Square F 2 := Mat.ext (show eq4 (F*F) (2 •ₘ 1) by decide +kernel)
theorem rr : Square R (-2) := Mat.ext (show eq4 (R*R) ((-2) •ₘ 1) by decide +kernel)
theorem zz : Square Z 1 := Mat.ext (show eq4 (Z*Z) (1 •ₘ 1) by decide +kernel)
theorem jt : Jᵀ = -J := Mat.ext (show eq4 Jᵀ (-J) by decide +kernel)
theorem ft : Fᵀ = F := Mat.ext (show eq4 Fᵀ F by decide +kernel)
theorem rt : Rᵀ = -R := Mat.ext (show eq4 Rᵀ (-R) by decide +kernel)
theorem zt : Zᵀ = Z := Mat.ext (show eq4 Zᵀ Z by decide +kernel)

theorem signs : ∀ i j : Four, On (near i j) (J i j) ∧ On (near i j) (F i j) ∧
    On (near i j) (R i j) ∧ On (i = j) (Z i j) := by
  unfold On near Sign
  decide +kernel

variable {α : Type} [Index α] [DecidableEq α]
  {C D : Mat Four} {U V : Mat α} {x y : Int} {adj : α → α → Prop}

def step (C : Mat Four) (U : Mat α) := C ⊗ (1 : Mat α) + Z ⊗ U

def edge (adj : α → α → Prop) (i j : Four × α) : Prop :=
  (near i.1 j.1 ∧ i.2 = j.2) ∨ (i.1 = j.1 ∧ adj i.2 j.2)

theorem step_square (c : Square C x) (h : Anti C Z) (u : Square U y) :
    Square (step C U) (x+y) := by
  simpa only [step, Int.mul_one, Int.one_mul] using
    (c.tensor sq_one).add (zz.tensor u) (h.tensor (comm_one U))

theorem step_anti (c : Anti C Z) (d : Anti D Z) (m : Anti C D) (n : Anti U V) :
    Anti (step C U) (step D V) :=
  ((m.tensor (comm_one 1)).swap.add (d.tensor (comm_one U))).swap.add
    ((c.tensor (comm_one V)).swap.add ((comm_self Z).tensorAnti n.swap)).swap

theorem step_on (c : ∀ i j, On (near i j) (C i j)) (u : ∀ i j, On (adj i j) (U i j)) :
    ∀ i j, On (edge adj i j) (step C U i j) := by
  intro i j
  apply ((c i.1 j.1).mul (on_one i.2 j.2)).add
    (((signs i.1 j.1).2.2.2).mul (u i.2 j.2))
  unfold near; grind

theorem step_skew (c : Cᵀ = -C) (u : Uᵀ = -U) :
    (step C U)ᵀ = -step C U := by
  simp only [step,tr_add,tr_tensor,c,u,zt,tr_one,neg_tensor,tensor_neg]
  ext; simp; omega

structure Data (adj : α → α → Prop) (S X Y : Mat α) (t : Int) : Prop where
  irr : ∀ i, ¬adj i i
  st : Sᵀ = -S
  xt : Xᵀ = X
  yt : Yᵀ = -Y
  ss : Square S (-t)
  xx : Square X t
  yy : Square Y (-t)
  sx : Anti S X
  sy : Anti S Y
  so : ∀ i j, On (adj i j) (S i j)
  xo : ∀ i j, On (adj i j) (X i j)
  yo : ∀ i j, On (adj i j) (Y i j)

theorem extend {S X Y : Mat α} {t : Int} (a : Data adj S X Y t) :
    Data (edge adj) (step J S) (step F X) (step R Y) (t+2) where
  irr i := by simp [edge,near,a.irr]
  st := step_skew jt a.st
  xt := by simp [step,ft,zt,a.xt]
  yt := step_skew rt a.yt
  ss := by rw [show -(t+2) = -2 + -t by omega]; exact step_square jj jz a.ss
  xx := by rw [Int.add_comm]; exact step_square ff fz a.xx
  yy := by rw [show -(t+2) = -2 + -t by omega]; exact step_square rr rz a.yy
  sx := step_anti jz fz jf a.sx
  sy := step_anti jz rz jr a.sy
  so := step_on (fun i j => (signs i j).1) a.so
  xo := step_on (fun i j => (signs i j).2.1) a.xo
  yo := step_on (fun i j => (signs i j).2.2.1) a.yo

theorem empty : Data (fun _ _ : Fin 1 => False) 0 0 0 0 := by
  constructor <;> simp [Anti,Square,On] <;> ext <;> simp

theorem slots (n : Nat) : ∃ (α : Type) (_ : Index α) (_ : DecidableEq α)
    (adj : α → α → Prop) (S X Y : Mat α), size α = 4^n ∧ Data adj S X Y (2*n) := by
  induction n with
  | zero =>
    exact ⟨Fin 1,inferInstance,inferInstance,fun _ _ => False,0,0,0,by simp,by simpa using empty⟩
  | succ n ih =>
    obtain ⟨α,o,d,adj,S,X,Y,e,h⟩ := ih
    letI : Index α := o
    letI : DecidableEq α := d
    refine ⟨Four × α,inferInstance,inferInstance,edge adj,step J S,step F X,step R Y,?_,?_⟩
    · simp [Four,e,Nat.pow_succ,Nat.mul_comm]
    · simpa only [Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one] using extend h

end Skew.Cube
