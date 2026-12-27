import FJ.Combinatorics.HadamardOrders.Matrix
/-! An elementary polynomial root bound over a commutative domain.
Monic polynomials suffice for multiplicative orders. -/
namespace Skew.Singer
open Lean.Grind Index
set_option linter.unusedSectionVars false

class Domain (F : Type) [CommRing F] : Prop where
  nz : (1 : F) ≠ 0
  prod : ∀ {x y : F}, x ≠ 0 → y ≠ 0 → x * y ≠ 0

variable {F : Type} [CommRing F] [Domain F]

theorem cancel {x a b : F} (h : x ≠ 0) (e : x * a = x * b) : a = b := by
  apply Classical.byContradiction
  intro hn
  exact Domain.prod h (show a - b ≠ 0 by grind) (by grind)

theorem sub_ne {x y : F} (h : x ≠ y) : x - y ≠ 0 := by grind

theorem pow_ne {x : F} (h : x ≠ 0) (n : Nat) : x ^ n ≠ 0 := by
  induction n with
  | zero => rw [Semiring.pow_zero]; exact Domain.nz
  | succ n ih => rw [Semiring.pow_succ]; exact Domain.prod ih h

theorem pow_times (x : F) (m n : Nat) : x ^ (m*n) = (x ^ m) ^ n := by
  induction n with
  | zero => rw [Nat.mul_zero, Semiring.pow_zero, Semiring.pow_zero]
  | succ n ih => rw [Nat.mul_succ, Semiring.pow_add, ih, Semiring.pow_succ]

inductive Monic : Nat → (F → F) → Prop
  | unit : Monic 0 (fun _ => 1)
  | step {n : Nat} {f : F → F} (h : Monic n f) (c : F) :
      Monic (n+1) (fun x => x * f x + c)

namespace Monic
variable {n : Nat} {f : F → F}

theorem powers (n : Nat) : Monic n (fun x : F => x ^ n) := by
  induction n with
  | zero => simp only [Semiring.pow_zero]; exact unit
  | succ n ih =>
    have t : (fun x : F => x ^ (n + 1)) = (fun x => x * x ^ n + 0) := by
      funext x; rw [Semiring.pow_succ]; grind
    rw [t]; exact ih.step _

theorem minus_one (h : 0 < n) : Monic n (fun x : F => x ^ n - 1) := by
  cases n with
  | zero => omega
  | succ n =>
    have t : (fun x : F => x ^ (n + 1) - 1) = (fun x => x * x ^ n + -1) := by
      funext x; rw [Semiring.pow_succ]; grind
    rw [t]; exact (powers n).step _

theorem divide (a : F) (h : Monic (n+1) f) :
    ∃ q : F → F, Monic n q ∧ ∀ x, f x - f a = (x - a) * q x := by
  induction n generalizing f with
  | zero =>
    cases h with
    | step h c =>
      cases h
      exact ⟨_, unit, fun x => by grind⟩
  | succ n ih =>
    cases h with
    | @step _ g h c =>
      obtain ⟨q,hq,e⟩ := ih h
      refine ⟨_, hq.step (g a), fun x => ?_⟩
      have := e x
      grind

theorem roots (h : Monic n f) (l : List F) (nd : l.Nodup)
    (r : ∀ x ∈ l, f x = 0) : l.length ≤ n := by
  induction l generalizing n f with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,nd⟩ := List.nodup_cons.mp nd
    have ra := r a (by simp)
    cases n with
    | zero => cases h; exact False.elim (Domain.nz ra)
    | succ n =>
      obtain ⟨q,hq,e⟩ := divide a h
      suffices t : l.length ≤ n by simpa using t
      apply ih hq nd
      intro x hx
      have rx := r x (List.mem_cons_of_mem _ hx)
      have xa : x ≠ a := fun e => ha (e ▸ hx)
      apply cancel (sub_ne xa)
      rw [← e x, rx, ra]; grind

end Monic

theorem distinct_image {α β : Type} {l : List α} (nd : l.Nodup)
    {f : α → β} (inj : ∀ i ∈ l, ∀ j ∈ l, f i = f j → i = j) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,nd⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih nd (fun i hi j hj => inj i (by simp [hi]) j (by simp [hj]))⟩
    intro hm
    obtain ⟨i,hi,e⟩ := List.mem_map.mp hm
    have := inj i (by simp [hi]) a (by simp) e
    exact ha (this ▸ hi)

theorem contains_all {α : Type} [Index α] (l : List α) (nd : l.Nodup)
    (h : size α ≤ l.length) (x : α) : x ∈ l := by
  apply Classical.byContradiction
  intro hx
  have t := (List.nodup_cons.mpr ⟨hx,nd⟩).length_le_of_subset
    (show (x :: l) ⊆ elems from fun _ _ => mem _)
  rw [List.length_cons] at t
  unfold size at h; omega

end Skew.Singer
