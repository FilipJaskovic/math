import FJ.Combinatorics.MaximalDeterminants.Aligned

/-! Kawakami's additive principle with a linear bound on the number of terms.
The discrepancy parameter isolates the optional row-balancing improvement. -/

namespace FJ.MaxDet

variable {α β γ : Type} [DecidableEq α] {I : List α} {J : List β} {A W : Matrix α β}

theorem HSum.sum {L : List γ} {f : γ → Matrix α β} {c : γ → Nat}
    (h : ∀ i ∈ L, HSum I J (f i) (c i)) : HSum I J (msum L f) (L.map c).sum := by
  induction L with
  | nil => exact HSum.zero _ _
  | cons i L ih =>
    rw [List.map_cons,List.sum_cons]
    exact (h i (by simp)).plus (ih fun _ hi => h _ (List.mem_cons_of_mem _ hi))
      (fun _ _ _ _ => rfl)

theorem HSum.sum_const {L : List γ} {f : γ → Matrix α β} {n : Nat}
    (h : ∀ i ∈ L, HSum I J (f i) n) : HSum I J (msum L f) (L.length*n) := by
  have t := HSum.sum (c := Function.const γ n) h
  rwa [List.map_const,List.sum_replicate_nat] at t

def signedUnit (z : Int) : Int := if 0 < z then 1 else if z < 0 then -1 else 0

def Within (k : Nat) (z : Int) := -(k : Int) ≤ z ∧ z ≤ k

theorem whole_row (h : Hadamard I J A) {i : α} (hi : i ∈ I)
    {k : Nat} {z : β → Int} (p : ∀ j ∈ J, Within k (z j)) :
    HSum I J (fun l j => δ i l * (4*(z j : Rat))) (4*k) := by
  induction k generalizing z with
  | zero =>
    rw [Nat.mul_zero]
    apply (HSum.zero I J).congr
    intro l _ j hj
    have r := p j hj
    rw [show z j = 0 by unfold Within at r; omega]; simp
  | succ k ih =>
    let w := fun j => signedUnit (z j)
    have r : ∀ j ∈ J, Within k (z j - w j) := by
      intro j hj; have t := p j hj
      unfold Within at t ⊢; unfold w signedUnit; split <;> omega
    have v : ∀ j ∈ J, (w j : Rat) = 0 ∨ Sign (w j : Rat) := by
      intro j _; unfold w signedUnit Sign; split <;> (try split) <;> simp only [Rat.intCast_neg,Rat.intCast_one,Rat.intCast_zero] <;> grind
    rw [Nat.mul_succ]
    refine (ih r).plus (unit_row h hi v) ?_
    intro l _ j _
    rw [Rat.intCast_sub]; grind

omit [DecidableEq α] in
theorem col_discrepancy {i : β} (hi : i ∈ J) (h : Signs W I J) (g : Signs A I J)
    (q : rowSign I (transpose A) i = rowSign I (transpose W) i) :
    ∃ z : Int, Within (I.length/2) z ∧
       total I (fun l => W l i - A l i) = 4*(z : Rat) := by
  obtain ⟨z,t⟩ := (signs_mod_four (h.transposed i hi) (g.transposed i hi)).mp q.symm
  have e : total I (fun l => W l i - A l i) = 4*(z : Rat) := by rw [total_sub]; exact t
  have a : ∀ l ∈ I, -2 ≤ W l i - A l i := by
    intro l hl; have := h l hl i hi; have := g l hl i hi; unfold Sign at *; grind
  have b : ∀ l ∈ I, W l i - A l i ≤ 2 := by
    intro l hl; have := h l hl i hi; have := g l hl i hi; unfold Sign at *; grind
  have u := total_mono a
  have v := total_mono b
  rw [total_const,e] at u v
  have r : -(I.length : Int) ≤ 2*z := by
    apply Rat.intCast_le_intCast.mp
    rw [Rat.intCast_neg,Rat.intCast_natCast,Rat.intCast_mul,Rat.intCast_ofNat]; grind
  have s : 2*z ≤ (I.length : Int) := by
    apply Rat.intCast_le_intCast.mp
    rw [Rat.intCast_natCast,Rat.intCast_mul,Rat.intCast_ofNat]; grind
  refine ⟨z,?_,e⟩
  unfold Within; omega

theorem transfer_rows (h : Hadamard I J A) (d : I.Nodup) (e : J.Nodup) (even : J.length%2 = 0)
    (s : Signs W I J) (p : ∀ i ∈ I, rowSign J A i = rowSign J W i)
    {k : α} (hk : k ∈ I) :
    HSum I J (fun l j => W l j-A l j-δ k l * total I (fun i => W i j-A i j))
      ((I.length-1)*4) := by
  let f := fun i => shuttle i k (W i) (A i)
  have h4 : ∀ i ∈ I.erase k, HSum I J (f i) 4 := by
    intro i hi
    obtain ⟨a,b⟩ := d.mem_erase_iff.mp hi
    exact transfer_four h e even b hk a (s i b) (h.1 i b) (p i b).symm
  have t := HSum.sum_const h4
  rw [List.length_erase_of_mem hk] at t
  apply t.congr
  intro l hl j _
  have g : msum (I.erase k) f l j = msum I f l j := by
    rw [msum,msum,total_perm (List.perm_cons_erase hk),total_cons]
    rw [show f k l j = 0 by unfold f shuttle; grind]; grind
  rw [g,msum]
  rw [total_congr (l := I) (g := fun i => δ l i * (W i j-A i j)-δ k l*(W i j-A i j))
    (fun i _ => by unfold f shuttle; rw [δ_symm i l]; grind),
    total_sub,total_δ d hl (fun i => W i j-A i j),mul_total]

theorem additive_discrepancy (h : Hadamard I J A) (d : I.Nodup) (e : J.Nodup)
    (even : J.length%2 = 0) (n : 0 < I.length) (s : Signs W I J)
    (p : ∀ i ∈ I, rowSign J A i = rowSign J W i) {k : Nat}
    (q : ∀ j ∈ J, ∃ z : Int, Within k z ∧ total I (fun i => W i j-A i j) = 4*(z : Rat)) :
    HSum I J W (1+(I.length-1)*4+4*k) := by
  classical
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil I (by intro t; simp [t] at n)
  have a : ∀ j, ∃ z : Int, j ∈ J → Within k z ∧ total I (fun i => W i j-A i j) = 4*(z : Rat) := by
    intro j
    by_cases b : j ∈ J
    · obtain ⟨z,g⟩ := q j b; exact ⟨z,fun _ => g⟩
    exact ⟨0,fun c => False.elim (b c)⟩
  let z := fun j => (a j).choose
  have t (j : β) (hj : j ∈ J) : Within k (z j) ∧
      total I (fun i => W i j-A i j) = 4*(z j : Rat) := (a j).choose_spec hj
  have r := transfer_rows h d e even s p hu
  refine (h.singleton.add r).plus (whole_row h hu (fun j hj => (t j hj).1)) ?_
  intro _ _ j hj
  rw [(t j hj).2]; grind

theorem additive_sign [DecidableEq β] (h : Hadamard I J A) (d : I.Nodup) (e : J.Nodup)
    (n : 0 < I.length) (l : I.length = J.length) (m : J.length%4 = 0)
    (s : Signs W I J) (u : Uniform I J W) (v : Uniform J I (transpose W)) :
    HSum I J W (6*I.length-3) := by
  obtain ⟨B,t,p,q⟩ := h.align d e n l m s u v
  rw [show 6*I.length-3 = 1+(I.length-1)*4+4*(I.length/2) by omega]
  exact additive_discrepancy t d e (by omega) n s p
    (fun j hj => col_discrepancy hj s t.1 (q j hj))

end FJ.MaxDet
