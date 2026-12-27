import FJ.Combinatorics.HadamardOrders.BlockProduct
import FJ.Combinatorics.HadamardOrders.QuarticGram

/-! Any integer orthogonal shift may be substituted into a
matrix-valued packet. This does not require the shift to be cyclic. -/
namespace Skew.Evaluation
open Block Band Poly
set_option linter.unusedSectionVars false

variable {α β γ : Type} [Index α] [DecidableEq α] [Index β] [DecidableEq β]
  [Index γ] [DecidableEq γ] {r : Nat} {s : Int} {S A : Mat α}
  {F : Fin r → Mat β}

def power (S : Mat α) : Nat → Mat α
  | 0 => 1
  | n+1 => S * power S n

def directed (S : Mat α) (z : Int) :=
  if z < 0 then (power S (-z).toNat)ᵀ else power S z.toNat

theorem difference (h : Norm S 1) (i j : Nat) :
    (power S i)ᵀ * power S j = directed S ((j:Int)-i) := by
  induction i generalizing j with
  | zero => simp [directed,power]; omega
  | succ i ih =>
    cases j with
    | zero => simp [directed,power]
    | succ j =>
      have u : Sᵀ * S = 1 := by rw [h.cols]; ext; simp
      rw [power,power,tr_mul,assoc,← assoc Sᵀ,u,one_mul,ih]
      have e : ((j+1:Nat):Int)-(↑(i+1:Nat):Int) = (j:Int)-i := by omega
      rw [e]

def evaluate (S : Mat α) (F : Fin r → Mat β) : Mat (α × β) :=
  total fun i => power S i.val ⊗ F i

theorem at_total (f : γ → Mat (α × β)) (i j : α) :
    atSite (total f) i j = total (fun t => atSite (f t) i j) := rfl

theorem evaluate_norm (h : Norm S 1) (g : Normal F s) :
    Norm (evaluate S F) s := by
  have col : (evaluate S F)ᵀ * evaluate S F = s •ₘ 1 := by
    have e (f : Fin r → Mat (α × β)) : (total f)ᵀ = total (fun i => (f i)ᵀ) := rfl
    simp only [evaluate,e,← total_mul,← mul_total,tr_tensor,tensor_mul,difference h]
    apply block_ext
    intro i j
    simp only [at_total,site_tensor,site_scale,site_one]
    rw [total_swap,show (total fun x => total fun y => directed S ((y.val:Int)-x.val) i j •ₘ
          ((F x)ᵀ * F y)) = cross F F (fun a => directed S a i j) from rfl, g]
    by_cases q : i = j <;> ext <;> simp [directed,power,q]
  exact ⟨flip_gram (X:=(evaluate S F)ᵀ) col,col⟩

theorem commute_power (q : Comm A S) (n : Nat) : Comm A (power S n) := by
  induction n with
  | zero => exact (comm_one _).swap
  | succ n ih =>
    unfold Comm at q ih ⊢
    rw [power,← assoc,q,assoc,ih,assoc]

theorem commute (q : Comm A S) (F : Fin r → Mat β) :
    Comm (A ⊗ 1) (evaluate S F) := by
  unfold Comm evaluate
  rw [← total_mul,← mul_total]
  exact total_congr fun i => (commute_power q _).tensor (comm_one (F i))

end Skew.Evaluation
