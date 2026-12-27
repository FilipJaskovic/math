import FJ.Combinatorics.HadamardOrders.RootBound
/-! Multiplicative orders. Split the common factor between two coprime
orders to realize their least common multiple. -/
namespace Skew.Singer
open Lean.Grind Index
set_option linter.unusedSectionVars false

structure Order {F : Type} [CommRing F] (x : F) (a : Nat) : Prop where
  nonzero : x ≠ 0
  pos : 0 < a
  returns : ∀ n : Nat, x ^ n = 1 ↔ a ∣ n

namespace Order
variable {F : Type} [CommRing F] [Domain F] {x y : F} {a b : Nat}

theorem last (u : Order x a) : x ^ a = 1 :=
  (u.returns a).mpr (Nat.dvd_refl _)

theorem power (u : Order x a) (k l : Nat) (e : a = k*l) :
    Order (x ^ k) l := by
  have p := u.pos
  have pk : 0 < k := by cases k <;> simp_all
  have pl : 0 < l := by cases l <;> simp_all
  refine ⟨pow_ne u.nonzero _,pl,fun n => ?_⟩
  rw [← pow_times, u.returns, e]
  exact ⟨Nat.dvd_of_mul_dvd_mul_left pk, Nat.mul_dvd_mul_left k⟩

theorem product (u : Order x a) (v : Order y b) (h : Nat.Coprime a b) :
    Order (x*y) (a*b) := by
  refine ⟨Domain.prod u.nonzero v.nonzero, Nat.mul_pos u.pos v.pos,fun n => ?_⟩
  rw [CommSemiring.mul_pow]
  constructor
  · intro hn
    apply h.mul_dvd_of_dvd_of_dvd
    · apply h.dvd_of_dvd_mul_left
      rw [← u.returns, Nat.mul_comm, pow_times]
      have r := congrArg (· ^ b) hn
      rw [CommSemiring.mul_pow, ← pow_times y, Nat.mul_comm n b, pow_times,
          v.last, Semiring.one_pow, Semiring.one_pow] at r
      grind
    · apply h.symm.dvd_of_dvd_mul_left
      rw [← v.returns, Nat.mul_comm, pow_times]
      have r := congrArg (· ^ a) hn
      rw [CommSemiring.mul_pow, ← pow_times x, Nat.mul_comm n a, pow_times,
          u.last, Semiring.one_pow, Semiring.one_pow] at r
      grind
  · intro d
    rw [(u.returns _).mpr (Nat.dvd_trans (Nat.dvd_mul_right a b) d),
        (v.returns _).mpr (Nat.dvd_trans (Nat.dvd_mul_left b a) d)]
    grind

private theorem split_factor {c d e f : Nat} (hf : 0 < f)
    (h : Nat.Coprime (c*e) d) :
    ∃ r s, e*f = r*s ∧ Nat.Coprime (c*r) (d*s) := by
  by_cases a : (c*e).gcd f = 1
  · exact ⟨e, f, rfl, h.mul_right a⟩
  let g := (c*e).gcd f
  have gd : g ∣ f := Nat.gcd_dvd_right _ _
  have ge : g ∣ c*e := Nat.gcd_dvd_left _ _
  have gp : 0 < g := Nat.pos_of_dvd_of_pos gd hf
  have g1 : 1 < g := by change g ≠ 1 at a; omega
  obtain ⟨f',ef⟩ := gd
  have fp : 0 < f' := by cases f' <;> simp_all
  have fl : f' < f := by
    have := Nat.mul_lt_mul_of_pos_right g1 fp
    rw [Nat.one_mul, ← ef] at this
    exact this
  have h' : Nat.Coprime (c * (e*g)) d := by
    rw [← Nat.mul_assoc]
    exact h.mul_left (Nat.Coprime.coprime_dvd_left ge h)
  obtain ⟨r,s,e',k⟩ := split_factor fp h'
  exact ⟨r,s,by rw [ef,←Nat.mul_assoc,e'],k⟩
termination_by f

theorem common (u : Order x a) (v : Order y b) :
    ∃ z : F, ∃ n, Order z n ∧ a ∣ n ∧ b ∣ n := by
  let g := a.gcd b
  let c := a/g
  let d := b/g
  have gp : 0 < g := Nat.gcd_pos_of_pos_left b u.pos
  have ac : c*g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have bd : d*g = b := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  have cd : Nat.Coprime c d := Nat.coprime_div_gcd_div_gcd gp
  obtain ⟨e,f,ef,h⟩ := split_factor (c:=c) (d:=d) (e:=1) gp (by simpa using cd)
  rw [Nat.one_mul] at ef
  have ea : a = f * (c*e) := by rw [← ac, ef]; ac_rfl
  have eb : b = e * (d*f) := by rw [← bd, ef]; ac_rfl
  have w := (u.power _ _ ea).product (v.power _ _ eb) h
  exact ⟨_,_,w,⟨d,by rw [ea]; ac_rfl⟩,⟨c,by rw [eb]; ac_rfl⟩⟩
end Order
end Skew.Singer
