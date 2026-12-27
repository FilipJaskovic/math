import FJ.Combinatorics.HadamardOrders.Spread

/-! Complete the missing central coefficient and double the width. -/
namespace Skew.Poly
open Index
set_option linter.unusedSectionVars false

variable {α β : Type} {h : Nat} [Index α] [DecidableEq α] [Index β]

def quad (A B C D : Mat α) : Mat (Bool × α) :=
  ⟨fun i j => (if i.1 then (if j.1 then D else C) else (if j.1 then B else A)) i.2 j.2⟩

theorem quad_tr (A B C D : Mat α) : (quad A B C D)ᵀ = quad Aᵀ Cᵀ Bᵀ Dᵀ := by
  ext ⟨i,x⟩ ⟨j,y⟩; cases i <;> cases j <;> rfl

theorem quad_mul (a b c d e f g k : Mat α) :
    quad a b c d * quad e f g k =
      quad (a*e+b*g) (a*f+b*k) (c*e+d*g) (c*f+d*k) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  rw [mul_at]
  change sum (pairs [false,true] elems) _ = _
  rw [sum_pairs,sum_cons,sum_cons]
  cases i <;> cases j <;> simp [quad,mul_at,sum]

theorem quad_scale (a : Int) (X Y Z W : Mat α) :
    a •ₘ (quad X Y Z W) = quad (a •ₘ X) (a •ₘ Y) (a •ₘ Z) (a •ₘ W) := by
  ext ⟨i,x⟩ ⟨j,y⟩; cases i <;> cases j <;> rfl

theorem quad_total (X Y Z W : β → Mat α) :
    total (fun i => quad (X i) (Y i) (Z i) (W i)) =
      quad (total X) (total Y) (total Z) (total W) := by
  ext ⟨i,x⟩ ⟨j,y⟩; cases i <;> cases j <;> rfl

theorem quad_one (n m : Int) :
    quad (n •ₘ 1 + m •ₘ 1) 0 0 (m •ₘ 1 + n •ₘ 1) =
      (n+m) •ₘ (1 : Mat (Bool × α)) := by
  ext ⟨i,x⟩ ⟨j,y⟩; cases i <;> cases j <;> by_cases e : x = y <;>
    simp [quad,e,Int.add_comm]

theorem scale_add (a : Int) (U V : Mat α) :
    a •ₘ (U + V) = a •ₘ U + a •ₘ V := by ext; simp [Int.mul_add]

theorem quad_cross (F G H D : Fin h → Mat α) (φ : Int → Int) :
    cross (fun i => quad (F i) (G i) (H i) (D i))
      (fun i => quad (F i) (G i) (H i) (D i)) φ =
    quad (cross F F φ + cross H H φ) (cross F G φ + cross H D φ)
      (cross G F φ + cross D H φ) (cross G G φ + cross D D φ) := by
  simp only [cross,quad_tr,quad_mul,quad_scale,quad_total,scale_add,total_add]

theorem cross_swap (F G : Fin h → Mat α) (φ : Int → Int) :
    (cross F G (fun d => φ (-d)))ᵀ = cross G F φ := by
  have ts (a : Int) (X : Mat α) : (a •ₘ X)ᵀ = a •ₘ Xᵀ := rfl
  have tt (f : Fin h → Mat α) : (total f)ᵀ = total (fun i => (f i)ᵀ) := rfl
  simp only [cross,tt,ts,tr_mul,tr_tr,Int.neg_sub]
  exact total_swap _

def turn (i : Fin (4*h+1)) : Fin (4*h+1) := ⟨4*h-i.val,by omega⟩

@[simp] theorem turn_turn (i : Fin (4*h+1)) : turn (turn i) = i := by
  apply Fin.ext; simp only [turn]; omega

@[simp] theorem turn_mid : turn (middle h) = middle h := by
  apply Fin.ext; simp only [turn,middle]; omega

def central (B : Mat α) (i : Fin (4*h+1)) : Mat α :=
  if i = middle h then B else 0

theorem total_at_one (i : β) (f : β → Mat α) (e : ∀ j, j ≠ i → f j = 0) :
    total f = f i := by
  classical
  ext x y
  exact sum_single elems nodup i (mem i) _ (by intro j ne; simp [e j ne])

theorem scale_zero (n : Int) : n •ₘ (0 : Mat α) = 0 := by ext; simp

theorem cross_central (F : Fin (4*h+1) → Mat α) (B : Mat α) (φ : Int → Int) :
    cross F (central B) φ = total fun i =>
      φ (((middle h).val:Int)-i.val) •ₘ ((F i)ᵀ * B) := by
  apply total_congr; intro i
  rw [total_at_one (middle h)]
  · simp [central]
  · intro j ne; simp [central,ne,scale_zero]

theorem central_cross (F : Fin (4*h+1) → Mat α) (B : Mat α) (φ : Int → Int) :
    cross (central B) F φ = total fun i =>
      φ ((i.val:Int)-(middle h).val) •ₘ (Bᵀ * F i) := by
  unfold cross
  rw [total_at_one (middle h)]
  · simp [central]
  · intro i ne; simp [central,ne,scale_zero,total_zero]

theorem central_normal {B : Mat α} (bt : Bᵀ = B) (bs : B * B = 2 •ₘ 1) :
    Normal (central (h:=h) B) 2 := by
  intro φ
  rw [cross_central,total_at_one (middle h)]
  · simp only [central,if_true,bt,bs,Int.sub_self,scale_twice,Int.mul_comm 2]
  · intro i ne; simp [central,ne,scale_zero]

variable {F G : Fin (4*h+1) → Mat α} {B : Mat α}

structure Corner (B : Mat α) (F G : Fin (4*h+1) → Mat α) : Prop where
  bt : Bᵀ = B
  bs : B * B = 2 •ₘ 1
  twice : ∀ i, 2 •ₘ G (turn i) = -(B * (F i)ᵀ * B)

theorem Corner.cancel (L : Corner B F G) (i : Fin (4*h+1)) :
    B * G (turn i) = -((F i)ᵀ * B) := by
  have e := congrArg (fun U => B * U) (L.twice i)
  simp only [mul_scale,mul_neg,← assoc,L.bs,scale_mul,one_mul] at e
  ext x y
  have z := congrArg (fun U : Mat α => U x y) e
  simp only [scale_at,neg_at] at z ⊢; omega

theorem Corner.zero (L : Corner B F G) (φ : Int → Int) :
    cross F (central B) φ + cross (central B) G φ = 0 := by
  rw [cross_central,central_cross,L.bt]
  rw [← sum_flip turn turn_turn (fun i => φ ((i.val:Int)-(middle h).val) •ₘ (B * G i))]
  have e (i : Fin (4*h+1)) :
      ((turn i).val:Int)-(middle h).val = (middle h).val-(i.val:Int) := by
    simp only [middle,turn];omega
  rw [← total_add]
  have z (c : Int) (X : Mat α) : c •ₘ X + c •ₘ (-X) = 0 := by
    ext; simp [Int.mul_neg];omega
  simp only [e,L.cancel,z,total_zero]

theorem Corner.gram (L : Corner B F G) (i j : Fin (4*h+1)) :
    2 •ₘ ((G (turn i))ᵀ * G (turn j)) =
      B * (F i * (F j)ᵀ) * B := by
  have a := congrArg tr (L.cancel i)
  simp only [tr_mul,tr_neg,tr_tr,L.bt] at a
  calc
    _ = (G (turn i))ᵀ * (B * B) * G (turn j) := by
      rw [L.bs,mul_scale,mul_one,scale_mul]
    _ = _ := by
      rw [← assoc _ B B,a,assoc,L.cancel,neg_mul,mul_neg,neg_neg]
      simp only [assoc]

theorem Corner.normal (L : Corner B F G) {n : Int} (H : Normal F n) :
    Normal G n := by
  intro φ
  have e : 2 •ₘ cross G G φ =
      B * cross (fun i => (F i)ᵀ) (fun i => (F i)ᵀ) (fun d => φ (-d)) * B := by
    unfold cross
    rw [← sum_flip turn turn_turn (fun i => total fun j =>
      φ ((j.val:Int)-i.val) •ₘ ((G i)ᵀ * G j))]
    simp only [← total_scale,← total_mul,← mul_total]
    apply total_congr; intro i
    rw [← sum_flip turn turn_turn (fun j => 2 •ₘ
      (φ ((j.val:Int)-(turn i).val) •ₘ ((G (turn i))ᵀ * G j)))]
    apply total_congr; intro j
    have d : ((turn j).val:Int)-(turn i).val = -((j.val:Int)-i.val) := by
      simp only [turn];omega
    have c (a : Int) (X : Mat α) : 2 •ₘ (a •ₘ X) = a •ₘ (2 •ₘ X) := by
      rw [scale_twice,scale_twice,Int.mul_comm]
    rw [d,c,L.gram,mul_scale,scale_mul,tr_tr]
  rw [H.transpose,Int.neg_zero,mul_scale,mul_one,scale_mul,L.bs] at e
  ext i j
  have z := congrArg (fun U : Mat α => U i j) e
  simp only [scale_at] at z ⊢
  grind

def border (B : Mat α) (F G : Fin (4*h+1) → Mat α) (i : Fin (4*h+1)) :=
  quad (F i) (central B i) (central B i) (G i)

theorem Corner.border_normal (L : Corner B F G) {n : Int} (H : Normal F n) :
    Normal (border B F G) (n+2) := by
  intro φ
  have e := congrArg tr (L.zero (fun d => φ (-d)))
  rw [tr_add,cross_swap,cross_swap,tr_zero] at e
  unfold border
  rw [quad_cross,L.zero,e,H,L.normal H,central_normal L.bt L.bs,quad_one,Int.add_mul]

end Skew.Poly
