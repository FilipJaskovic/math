import FJ.Combinatorics.PartialHadamards.SeparationRows
import FJ.Combinatorics.PartialHadamards.SeparationSplit

/-!
# Separation for outer products

The rank test uses only primes dividing the outer row weight. For a
specific perpendicular sign we can instead use a coprime denominator
or the sparse obstruction at denominator three.
-/

namespace FJ.Combinatorics.PartialHadamards.OuterDesign.Valid

open FJ.Lattices.LongShadows

variable {p q u N c : Nat} {D : OuterDesign q u N} {δ x : IntVec (N*q)}
  {B : Fin N → ModCode p (q+1)}
variable (hB : D.Valid δ B)
include hB

theorem local_of_coprime (htwo : ∀ i, 2 ≤ (B i).t) (hx : IsSign x)
    (ho : ∀ y, IsRow (D.code δ B) y → dotI x y = 0) (hc : 0 < c)
    (hg : Nat.Coprime c (q*u)) (hm : (D.code δ B).L (smulInt (c : Int) x)) :
    D.Local δ B x := by
  obtain ⟨R⟩ := hB.lift_of_multiple hx ho hc hm
  exact R.local_of_integral htwo (R.integral_of_independent (P := fun _ => True)
    (fun _ hn => False.elim (hn trivial)) (D.independentMod_of_coprime _ hg))

theorem local_of_three (htwo : ∀ i, 2 ≤ (B i).t) (hx : IsSign x)
    (ho : ∀ y, IsRow (D.code δ B) y → dotI x y = 0)
    (hm : (D.code δ B).L (smulInt 3 x)) : D.Local δ B x := by
  obtain ⟨R⟩ := hB.lift_of_multiple hx ho (by decide : 0 < 3) hm
  exact R.local_of_three htwo

theorem separates_of_independent (htwo : ∀ i, 2 ≤ (B i).t) (P : Fin N → Prop)
    (hcomp : ∀ i, ¬ P i → (B i).t = q+1)
    (hI : ∀ r, Prime r → r ∣ q*u → D.IndependentMod P r) : D.Separates δ B := by
  intro x hx ho
  obtain ⟨R⟩ := hB.lift hx ho
  exact R.local_of_integral htwo (R.integral_of_independent (R.support hcomp)
    (D.independentMod_of_primes P R.hc fun r hr _ => hI r hr))

end FJ.Combinatorics.PartialHadamards.OuterDesign.Valid
