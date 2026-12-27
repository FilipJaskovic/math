import FJ.Combinatorics.HadamardOrders.Slots

/-! Complementary sign words on arbitrary dyadic intervals, evaluated on
the cyclic group of order v. All operations are over the integers. -/
namespace Skew
variable {α : Type} [Index α] [DecidableEq α] {v q a n : Nat}
variable {U V Z : Mat α}

theorem Comm.mul (h : Comm U V) (g : Comm U Z) : Comm U (V * Z) := by
  unfold Comm at *
  rw [← assoc,h,assoc,g,assoc]

inductive Circ : Mat (Fin v) → Prop where
  | atom (s) : Circ (shift s)
  | add {A B} : Circ A → Circ B → Circ (A+B)
  | neg {A} : Circ A → Circ (-A)
  | mul {A B} : Circ A → Circ B → Circ (A*B)

namespace Circ
variable {A B : Mat (Fin v)}

theorem transpose (h : Circ A) : Circ Aᵀ := by
  induction h with
  | atom s => rw [shift_tr]; exact atom _
  | add _ _ u w => exact u.add w
  | neg _ u => exact u.neg
  | mul _ _ u w => rw [tr_mul]; exact w.mul u

theorem atoms (h : Circ A) (s : Fin v) : Comm (shift s) A := by
  induction h with
  | atom t => exact shift_comm s t
  | add _ _ u w => exact u.add w
  | neg _ u => exact u.neg
  | mul _ _ u w => exact u.mul w

theorem commute (h : Circ A) (g : Circ B) : Comm A B := by
  induction g with
  | atom t => exact (h.atoms t).swap
  | add _ _ u w => exact u.add w
  | neg _ u => exact u.neg
  | mul _ _ u w => exact u.mul w

end Circ

structure Run (q a : Nat) (A : Mat (Fin v)) : Prop where
  circ : Circ A
  entries : ∀ i j, On (q < delta i j ∧ delta i j ≤ q+a) (A i j)

theorem oneRun (e : q+1 < v) : Run q 1 (shift (⟨q+1,e⟩ : Fin v)) := by
  refine ⟨.atom _,fun i j => ?_⟩
  rw [shift_at]
  simp only [On,Sign]
  split <;> omega

theorem shift_apply (s : Fin v) (A : Mat (Fin v)) (i j : Fin v) :
    (shift s * A) i j = A (i+s) j := by
  simp [mul_at,shift,ite_mul,sum_delta _ Index.nodup,Index.mem]

theorem delta_step (i j s : Fin v) : delta i j = (s.val + delta (i+s) j) % v := by
  let t : Fin v := ⟨delta (i+s) j,(delta_bounds (i+s) j).1⟩
  have e : (i+s)+t = j := (delta_add _ _ _).mpr rfl
  have f : i + (s+t) = j := by
    rw [← e]
    simp [Fin.add_def,Nat.mod_add_mod,Nat.add_mod_mod,Nat.add_assoc]
  exact (delta_add i j (s+t)).mp f

theorem Run.translate {A : Mat (Fin v)} (h : Run q a A) (s : Fin v)
    (e : q+a+s.val < v) : Run (q+s.val) a (shift s * A) := by
  refine ⟨(Circ.atom s).mul h.circ, fun i j => ?_⟩
  rw [shift_apply]
  apply On.change (h.entries _ _)
  have f := delta_step i j s
  have r := (delta_bounds (i+s) j).1
  by_cases z : s.val + delta (i+s) j < v
  · rw [Nat.mod_eq_of_lt z] at f; omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at f; omega

theorem translated_norm {A : Mat (Fin v)} (h : Circ A) (s : Fin v) :
    (shift s * A) * (shift s * A)ᵀ = A * Aᵀ := by
  rw [show shift s * A = A * shift s from h.atoms s,tr_mul,assoc,
    ← assoc (shift s),shift_tr,shift_norm,one_mul]

theorem Run.join {A B : Mat (Fin v)} (h : Run q a A) (g : Run (q+a) a B) :
    Run q (a*2) (A+B) ∧ Run q (a*2) (A + -B) := by
  refine ⟨⟨h.circ.add g.circ,fun i j => ?_⟩,⟨h.circ.add g.circ.neg,fun i j => ?_⟩⟩
  · apply On.change ((h.entries i j).add (g.entries i j) (by omega)); omega
  · apply On.change ((h.entries i j).add (g.entries i j).neg (by omega)); omega

theorem golay (n q : Nat) (e : q+2^n < v) :
    ∃ U V : Mat (Fin v), Run q (2^n) U ∧ Run q (2^n) V ∧
      U * Uᵀ + V * Vᵀ = (2*2^n:Int) •ₘ 1 := by
  induction n with
  | zero =>
    let t : Fin v := ⟨q+1,e⟩
    refine ⟨shift t,shift t,oneRun e,oneRun e,?_⟩
    rw [shift_tr,shift_norm]
    ext; simp; omega
  | succ n ih =>
    rw [Nat.pow_succ] at e
    obtain ⟨U,V,u,w,g⟩ := ih (by omega)
    let t : Fin v := ⟨2^n,by omega⟩
    have d : q+2^n+t.val < v := by change q+2^n+2^n < v; omega
    obtain ⟨h,k⟩ := u.join (w.translate t d)
    rw [Nat.pow_succ]
    refine ⟨_,_,h,k,?_⟩
    rw [tr_add,tr_add,tr_neg]
    simp only [mul_add,add_mul,mul_neg,neg_mul,translated_norm w.circ]
    ext i j
    have z := congrArg (fun M : Mat (Fin v) => M i j) g
    simp only [scale_at,add_at,neg_at,Int.pow_succ] at z ⊢
    grind

theorem halves (n q : Nat) (e : q+2^(n+1) < v) :
    ∃ U V : Mat (Fin v), Run q (2^n) U ∧ Run (q+2^n) (2^n) V ∧
      U * Uᵀ + V * Vᵀ = (2^(n+1):Int) •ₘ 1 := by
  rw [Nat.pow_succ] at e
  obtain ⟨U,V,u,w,g⟩ := golay n q (v:=v) (by omega)
  let t : Fin v := ⟨2^n,by omega⟩
  have d : q+2^n+t.val < v := by change q+2^n+2^n < v; omega
  refine ⟨_,_,u,w.translate t d,?_⟩
  rw [translated_norm w.circ,g,Int.pow_succ']

end Skew
