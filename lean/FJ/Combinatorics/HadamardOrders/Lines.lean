import FJ.Combinatorics.HadamardOrders.Frobenius
/-! Projective representatives from the powers of a primitive element. -/
namespace Skew.Singer
open Lean.Grind Index Ext
set_option linter.unusedSectionVars false

structure Chart {F : Type} [CommRing F] [Index F] (c : F) (α : Type) where
  gen : Ext c
  order : Order gen (size (Ext c)-1)
  pos : α → Nat
  lt : ∀ i, pos i < size F+1
  inj : ∀ i j, pos i = pos j → i = j
  onto : ∀ m < size F+1, ∃ i, pos i = m

namespace Chart

variable {F α : Type} [CommRing F] [Domain F] [Index F] {c : F} [NonSquare c]
  (C : Chart c α)

def unit := norm C.gen
def line (i : α) := C.gen ^ C.pos i
def minor (i j : α) := det (C.line i) (C.line j)

theorem line_ne (i : α) : C.line i ≠ 0 := pow_ne C.order.nonzero _

theorem dimension (F : Type) [CommRing F] [Domain F] [Index F] (c : F) :
    size (Ext c)-1 = (size F+1)*(size F-1) := by
  have p := card_gt F
  rw [card]; generalize size F = n at *
  cases n with
  | zero => omega
  | succ n => rw [Nat.add_sub_cancel]; grind

theorem unit_order : Order C.unit (size F-1) := by
  have k := C.order.power _ _ (dimension F c)
  rw [scalar_step] at k
  refine ⟨norm_ne C.order.nonzero,k.pos,fun n => ?_⟩
  rw [← k.returns,← base_pow]
  exact ⟨fun h => by rw [show norm C.gen ^ n = 1 from h,base_one],fun h => base_inj h⟩

theorem scale_line {z : Ext c} (hz : z ≠ 0) :
    ∃ i : α, ∃ s : F, s ≠ 0 ∧ z = base s * C.line i := by
  have p := C.order.bound
  obtain ⟨n,_,e⟩ := C.order.generate (by omega) hz
  obtain ⟨i,f⟩ := C.onto (n%(size F+1)) (Nat.mod_lt _ (by omega))
  refine ⟨i,C.unit ^ (n / (size F+1)),pow_ne C.unit_order.nonzero _,?_⟩
  unfold unit line
  rw [base_pow,← scalar_step,← pow_times,← Semiring.pow_add,f,Nat.add_comm,
      Nat.mod_add_div,e]

theorem base_period (n : Nat) (h : (C.gen ^ n).im = 0) : size F+1 ∣ n := by
  have z : C.gen ^ n = base (C.gen ^ n).re := Ext.ext rfl h
  have k : (C.gen ^ n).re ≠ 0 := by
    intro e
    exact pow_ne C.order.nonzero n (by rw [z,e,base_zero])
  have t : C.gen ^ (n * (size F-1)) = 1 := by
    rw [pow_times,z,← base_pow,norm_one k,base_one]
  have u := (C.order.returns _).mp t
  rw [dimension] at u
  exact Nat.dvd_of_mul_dvd_mul_right (by have := card_gt F; omega) u

private theorem zero_le {i j : α} (e : C.minor i j = 0) (p : C.pos i ≤ C.pos j) :
    i = j := by
  let n := C.pos j-C.pos i
  have f : C.line j = C.line i * C.gen ^ n := by
    unfold line; rw [← Semiring.pow_add,Nat.add_sub_of_le p]
  change det (C.line i) (C.line j) = 0 at e
  have t : det (C.line i*1) (C.line i*C.gen ^ n) = 0 := by
    rw [Semiring.mul_one,← f,e]
  rw [det_mul] at t
  have z : (C.gen ^ n).im = 0 := by
    have d : det (1 : Ext c) (C.gen ^ n) = (C.gen ^ n).im := by
      simp only [det, one_re,one_im]; grind
    rw [d] at t
    exact Classical.byContradiction fun h => Domain.prod (norm_ne (C.line_ne i)) h t
  have q := C.lt j
  have := Nat.eq_zero_of_dvd_of_lt (C.base_period n z) (by unfold n; omega)
  apply C.inj; unfold n at this; omega

theorem reverse (i j : α) : C.minor j i = -C.minor i j := det_swap _ _

theorem vanishes (i j : α) : C.minor i j = 0 ↔ i = j := by
  constructor
  · intro e
    by_cases h : C.pos i ≤ C.pos j
    · exact C.zero_le e h
    exact (C.zero_le (i:=j) (j:=i) (by rw [C.reverse,e]; grind) (by omega)).symm
  · intro h; subst j; exact det_self _

theorem apart {i j : α} (h : i ≠ j) : C.minor i j ≠ 0 :=
  fun e => h ((C.vanishes i j).mp e)

end Chart
end Skew.Singer
