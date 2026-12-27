import FJ.Combinatorics.HadamardOrders.Transfer

namespace Skew
namespace Double

def W : Mat (Fin 2) := ⟨fun i j => if i = 1 ∧ j = 1 then -1 else 1⟩
def J : Mat (Fin 2) := ⟨fun i j => if i = j then 0 else if i = 0 then 1 else -1⟩

theorem ws : Square W 2 := by unfold Square; apply Mat.ext; decide +kernel
theorem js : Square J (-1) := by unfold Square; apply Mat.ext; decide +kernel
theorem wt : Wᵀ = W := by apply Mat.ext; decide +kernel
theorem jt : Jᵀ = -J := by apply Mat.ext; decide +kernel
theorem wj : Anti W J := by unfold Anti; apply Mat.ext; decide +kernel
theorem sw (i j : Fin 2) : Sign (W i j) := by revert i j; decide +kernel
theorem sj (i j : Fin 2) : On (i ≠ j) (J i j) := by
  unfold On; revert i j; decide +kernel

theorem core {n : Nat} (e : Amicable n) :
    ∃ L D : Mat (Fin n), Lᵀ = -L ∧ Dᵀ = D ∧ Square L (1-(n:Int)) ∧
      Square D (n:Int) ∧ Anti L D ∧ (∀ i j, On (i ≠ j) (L i j)) ∧ ∀ i j, Sign (D i j) := by
  obtain ⟨h,d,r⟩ := e
  let H : Mat (Fin n) := ⟨h⟩
  let D : Mat (Fin n) := ⟨d⟩
  let L : Mat (Fin n) := H + -1
  have t : Lᵀ = -L := by
    ext i j
    have z := (r i j).2.2.1
    change H i j + H j i = _ at z
    simp only [L,tr_at,add_at,neg_at,one_at]; split <;> grind
  have u : Dᵀ = D := Mat.ext fun i j => (r j i).2.2.2.1
  have hh : H * Hᵀ = (n:Int) •ₘ 1 := by
    ext i j
    rw [show (H * Hᵀ) i j = _ from (r i j).2.2.2.2.1]
    simp; split <;> simp
  have dd : D * Dᵀ = (n:Int) •ₘ 1 := by
    ext i j
    rw [show (D * Dᵀ) i j = _ from (r i j).2.2.2.2.2.1]
    simp; split <;> simp
  have hd : H * Dᵀ = D * Hᵀ := Mat.ext fun i j => (r i j).2.2.2.2.2.2
  have hl : H = 1 + L := by ext; simp [L]; omega
  rw [hl,tr_add,tr_one,t] at hh hd
  rw [u] at hd dd
  refine ⟨L,D,t,u,?_,dd,?_,?_,fun i j => (r i j).2.1⟩
  · simp only [mul_add,add_mul,mul_neg,one_mul,mul_one] at hh
    unfold Square; ext i j
    have a := congrArg (fun U : Mat (Fin n) => U i j) hh
    simp only [scale_at,add_at,neg_at] at a ⊢; grind
  · simp only [mul_add,add_mul,mul_neg,one_mul,mul_one] at hd
    unfold Anti; ext i j
    have a := congrArg (fun U : Mat (Fin n) => U i j) hd
    simp only [add_at,neg_at] at a ⊢; omega
  · intro i j
    have z := (r i j).2.2.1
    have s : Sign (H i j) := (r i j).1
    change H i j + H j i = _ at z
    by_cases c : i = j
    · subst j; simp [L,On]; simp at z; omega
    · simpa [L,On,c] using s

end Double

open Double in
theorem Amicable.double {n : Nat} (e : Amicable n) : Amicable (2*n) := by
  obtain ⟨L,D,t,u,s,p,a,f,g⟩ := core e
  rw [show 2*n = size (Fin 2 × Fin n) by simp]
  apply extract (W ⊗ L + J ⊗ (1 : Mat (Fin n))) (W ⊗ D)
  · simp only [tr_add,tr_tensor,wt,jt,t,tr_one,neg_tensor,tensor_neg]
    ext; simp; omega
  · rw [tr_tensor,wt,u]
  · apply State.recast ((ws.tensor s).add (js.tensor sq_one) (wj.tensor (comm_one _).swap))
    simp; omega
  · apply State.recast (ws.tensor p)
    simp
  · exact (((comm_self W).tensorAnti a).swap.add (wj.tensor (comm_one _).swap)).swap
  · intro ⟨i,x⟩ ⟨j,y⟩
    apply On.change (((f x y).scale (sw i j)).add ((sj i j).mul (on_one x y)) (by grind))
    grind
  · intro ⟨i,x⟩ ⟨j,y⟩
    exact ((show On True (D x y) from ⟨fun _ => g x y, by simp⟩).scale (sw i j)).1 trivial

theorem Amicable.raise {s t v : Nat} (e : Amicable (2^s*v)) (le : s ≤ t) :
    Amicable (2^t*v) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction d with
  | zero => exact e
  | succ d ih =>
    rw [← Nat.add_assoc,Nat.pow_succ',Nat.mul_assoc]
    exact ih.double

theorem all_larger (v t : Nat) (hv : v % 2 = 1) (ht : 2*(v-1) ≤ t) :
    Amicable (2^t*v) := (all_odd v hv).raise (by omega)

#print axioms all_larger
end Skew
