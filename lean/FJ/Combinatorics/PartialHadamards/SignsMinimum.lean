import FJ.Combinatorics.PartialHadamards.SignsKernel

/-!
# Characteristic covectors of the scaled lattice

Translate the integral coordinate tests and the minimum over odd-sum lifts
to the characteristic minimum of an `IntLattice`. Unimodularity ensures
that the minimum over rational covectors equals the integral one.
-/

namespace FJ.Combinatorics.PartialHadamards

open FJ.Lattices.LongShadows

variable {m n r : Nat} {E : ModCode m n} {U : IntLattice r} {P : IntVec n → Prop}

namespace ScaledModel

theorem char_iff (M : ScaledModel P U) (hn : 0 < n) (u : IntVec r) :
    U.IsCharCovector (ofInt u) ↔ ScaledChar P (M.vec u) := by
  constructor
  · intro hu
    refine ⟨M.mem u, fun x hx => ?_⟩
    obtain ⟨v, rfl⟩ := M.onto hx
    obtain ⟨k, hk⟩ := hu.2 v
    rw [U.dotQ_ofInt, ← Rat.intCast_sub] at hk
    have he : U.dotI u v - U.normI v = 2*k := Rat.intCast_inj.mp (by
      rw [hk, Rat.intCast_mul]; rfl)
    refine ⟨k, ?_⟩
    rw [M.dot, M.norm, ← Int.mul_sub, he]
    grind
  · intro hu
    refine ⟨fun v => ⟨_, U.dotQ_ofInt u v⟩, fun v => ?_⟩
    obtain ⟨k, hk⟩ := hu.2 _ (M.mem v)
    rw [M.dot, M.norm] at hk
    have he : U.dotI u v - U.normI v = 2*k := by
      apply Int.eq_of_mul_eq_mul_left (show (n : Int) ≠ 0 by omega)
      rw [Int.mul_sub, hk]
      grind
    refine ⟨k, ?_⟩
    rw [U.dotQ_ofInt, ← Rat.intCast_sub, he, Rat.intCast_mul]
    rfl

theorem charMin_of_min (M : ScaledModel P U) (hn : 0 < n) (hu : U.IsUnimodular)
    {s : Int} (hmin : (∃ w, ScaledChar P w ∧ dotI w w = (n : Int)*s) ∧
      ∀ w, ScaledChar P w → (n : Int)*s ≤ dotI w w) :
    U.charMin = (s : Rat) := by
  apply Rat.le_antisymm
  · obtain ⟨w, hw, hsq⟩ := hmin.1
    obtain ⟨u, rfl⟩ := M.onto hw.1
    have h := U.charMin_le ((M.char_iff hn u).mpr hw)
    rw [M.norm] at hsq
    rw [U.normQ_ofInt, Int.eq_of_mul_eq_mul_left (by omega : (n : Int) ≠ 0) hsq] at h
    exact h
  · obtain ⟨w, hw, hwmin⟩ := U.exists_charMin_witness
    obtain ⟨u, rfl⟩ := hu _ hw.1
    have h := hmin.2 _ ((M.char_iff hn u).mp hw)
    rw [M.norm] at h
    rw [← hwmin, U.normQ_ofInt]
    exact Rat.intCast_le_intCast.mpr (Int.le_of_mul_le_mul_left h (by omega))

theorem axis_char (M : ScaledModel E.L U) (hE : E.IsCode)
    (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1)
    {v : IntVec r} {i : Fin n} (h : M.vec v = smulInt (n : Int) (unitInt i)) :
    U.IsCharCovector (ofInt v) := by
  rw [M.char_iff (by omega), h]
  exact hE.axis_scaledChar hn hm hodd i

theorem charMin_int (M : ScaledModel E.L U) (hE : E.IsCode)
    (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) :
    U.charMin = ((n - 8*E.d : Int) : Rat) :=
  M.charMin_of_min (by omega) (M.unimodular hE hn hm) (hE.L_min hn hm hodd)

theorem charMin_add (M : ScaledModel E.L U) (hE : E.IsCode)
    (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) :
    U.charMin + 8*(E.d : Rat) = n := by
  rw [M.charMin_int hE hn hm hodd, Rat.intCast_sub, Rat.intCast_mul,
    Rat.intCast_natCast, Rat.intCast_natCast]
  change (n : Rat) - 8*(E.d : Rat) + 8*(E.d : Rat) = n
  grind

theorem charMin_mul (M : ScaledModel E.L U) (hE : E.IsCode)
    (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) :
    (m : Rat) * U.charMin = 4*(E.mu : Rat) := by
  have he := hE.min_identity hn hm hodd
  have h : (m : Int) * (n - 8*E.d) = 4*(E.mu : Int) := by
    rw [show (n : Int) = 4*m by omega] at he ⊢
    grind
  rw [M.charMin_int hE hn hm hodd]
  have hq := congrArg (fun z : Int => (z : Rat)) h
  rw [Rat.intCast_mul, Rat.intCast_mul 4] at hq
  exact hq

theorem charMin_eq (M : ScaledModel E.L U) (hE : E.IsCode)
    (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) :
    U.charMin = 4*(E.mu : Rat) / m := by
  rw [← M.charMin_mul hE hn hm hodd, Rat.mul_comm, rat_mul_div_cancel (rat_natCast_ne_zero (by omega))]

end ScaledModel

namespace ModCode.IsCode

theorem lattice_charMin (hE : E.IsCode) (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) :
    (hE.lattice hn hm hodd).charMin = 4*(E.mu : Rat) / m :=
  (hE.model hn hm hodd).charMin_eq hE hn hm hodd

theorem lattice_charMin_add (hE : E.IsCode) (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) :
    (hE.lattice hn hm hodd).charMin + 8*(E.d : Rat) = n :=
  (hE.model hn hm hodd).charMin_add hE hn hm hodd

end ModCode.IsCode

end FJ.Combinatorics.PartialHadamards
