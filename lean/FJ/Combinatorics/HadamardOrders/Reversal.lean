import FJ.Combinatorics.HadamardOrders.Switch
import FJ.Combinatorics.HadamardOrders.ClockPowers

/-! A symmetric input reversing the signed shift produces two full
symmetric matrices. Their intertwining reverses the order of the times. -/
namespace Skew.Band
open Index Poly Evaluation Quartic
set_option linter.unusedSectionVars false

variable {α β : Type} [Index α] [DecidableEq α] [Index β] [DecidableEq β]
  {q t : Int} {r : Nat} {U X Y : Mat α} {A : Mat (Bool × α)}

theorem rows_cancel {X Y : Mat α} {c : Int} (nz : c ≠ 0)
    (u : Norm U c) (h : X * U = Y * U) : X = Y := by
  apply Growth.cancel nz
  have e := congrArg (· * Uᵀ) h
  simp only [assoc,u.rows,mul_scale,mul_one] at e
  exact e

theorem norm_cancel {X : Mat α} {c : Int} (nz : c ≠ 0) (u : Norm U c)
    (h : Norm (X * U) (t*c)) : Norm X t := by
  apply norm_of_rows
  have e := h.rows
  rw [tr_mul,assoc,← assoc U,u.rows,scale_mul,one_mul,mul_scale,Int.mul_comm t,← twice] at e
  exact Growth.cancel nz e

theorem complete_pair {D E H K : Mat α} (nz : t ≠ 0) (d : Dᵀ = D) (e : Eᵀ = E)
    (p : Norm D t) (u : Norm E t) (g : Norm H q)
    (v : D * H = K * E) : Pair D E H K t q := by
  have k := p.prod g
  rw [v,Int.mul_comm t] at k
  refine ⟨d,e,p,u,g,norm_cancel nz u k,v,?_⟩
  have dd := p.rows
  have ee := u.rows
  rw [d] at dd
  rw [e] at ee
  apply rows_cancel nz u
  rw [assoc,← v,← assoc,dd,assoc,ee,scale_mul,one_mul,mul_scale,mul_one]

theorem power_add (U : Mat α) (m n : Nat) :
    power U (m+n) = power U m * power U n := by
  induction m with
  | zero => simp [power]
  | succ m ih => rw [Nat.succ_add,power,ih,power,assoc]

theorem power_norm (h : Norm U 1) (m : Nat) : Norm (power U m) 1 := by
  induction m with
  | zero => exact norm_one
  | succ m ih => exact h.prod ih

theorem rotate_power (h : A * (1 ⊗ U) = (1 ⊗ Uᵀ) * A) (m : Nat) :
    A * (1 ⊗ power U m) = (1 ⊗ (power U m)ᵀ) * A := by
  induction m with
  | zero => simp [power]
  | succ m ih =>
    have e : power U (m+1) = power U m * U := by
      rw [power_add,show power U 1 = U by simp [power]]
    have d (M N : Mat α) :
        (1 : Mat Bool) ⊗ (M * N) = (1 ⊗ M) * (1 ⊗ N) := by rw [tensor_mul,one_mul]
    rw [e,tr_mul,d,d,← assoc,ih,assoc,h,← assoc]
    have w : (power U m)ᵀ * Uᵀ = Uᵀ * (power U m)ᵀ := by
      rw [← tr_mul,← tr_mul,← e]; rfl
    rw [tensor_mul,tensor_mul,w]

def second (U : Mat α) (A : Mat (Bool × α)) (r : Nat) :=
  picked ((1 ⊗ (power U (r-1))ᵀ) * A)

structure Mirror (U : Mat α) (A : Mat (Bool × α)) (n : Int) : Prop where
  rot : Norm U 1
  symm : Aᵀ = A
  gram : Norm A n
  reflect : A * (1 ⊗ U) = (1 ⊗ Uᵀ) * A

theorem Mirror.second_symm (h : Mirror U A t) (r : Nat) :
    (second U A r)ᵀ = second U A r := by
  rw [second,picked_tr,tr_mul,tr_tensor,tr_one,tr_tr,h.symm,rotate_power h.reflect]

theorem Mirror.second_norm (h : Mirror U A t) (r : Nat) :
    Norm (second U A r) (t*4) := by
  let V := (1 ⊗ (power U (r-1))ᵀ) * A
  have a : Norm V t := by
    simpa [V] using (norm_right (α:=Bool) (power_norm h.rot (r-1)).rev).prod h.gram
  have g := (baseF_norm (α:=α)).prod (lift_norm a)
  rw [exchange_other,Int.mul_comm 8] at g
  exact norm_cancel (by decide : (8:Int) ≠ 0) baseF_norm g

theorem Mirror.link (h : Mirror U A t) (i : Fin r) :
    lift A * (power U i.val ⊗ F) =
      (power U (rev i).val ⊗ F) * second U A r := by
  have e : (rev i).val+i.val = r-1 := by simp [rev]; omega
  have g := power_norm h.rot (rev i).val
  have d : power U (rev i).val * (power U (r-1))ᵀ = (power U i.val)ᵀ := by
    rw [show r-1 = i.val+(rev i).val from by omega,power_add,tr_mul,← assoc,g.rows,scale_mul,one_mul]
    ext; simp
  rw [← turn_other,← turn_other (power U (rev i).val),← assoc,lift_right,rotate_power h.reflect]
  rw [second,assoc (power U (rev i).val ⊗ 1)]
  change lift _ * baseF α = _ * (baseF α * picked _)
  rw [← exchange,← assoc,lift_left,← assoc (1 ⊗ power U (rev i).val),tensor_mul,d,one_mul]

end Skew.Band
