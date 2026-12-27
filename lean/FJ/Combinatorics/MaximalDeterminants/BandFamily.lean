import FJ.Combinatorics.MaximalDeterminants.ConferencePair

/-! The matching value occurs, in particular, on an infinite dyadic family. -/

namespace FJ.MaxDet.Band

theorem dyadic_matching (t : Nat) :
    let m := 2^t
    ∃ (α : Type) (_ : DecidableEq α) (I : List α) (H : Matrix α α),
      I.length = 4*m ∧ I.Nodup ∧ Signs H I I ∧
      Q I I H (4*m) = 16*(4*m) ∧
      minor H I I * minor H I I = (16*((m : Rat)*m-1))^(2*m) := by
  obtain ⟨α,k,J,B,v,d,h⟩ := Design.dyadic_core t
  letI := k
  let K := Design.extend J
  let L := Design.complete B
  have p : K.length = 2^t := (Design.length_extend J).trans v
  have s : 0 < K.length := by unfold K; simp
  have u := Design.extend_unique d
  have b : Skew K L := Design.core_skew h
  have c := conference_pair (b.hadamard u) b.conference b.conference u s
  have f := tagged_nodup u u
  let R := tagged K K
  have z : R.length = 2*(2^t) := by unfold R; rw [length_tagged,p]; omega
  have y : (R.length : Rat) = 2*(K.length : Rat) := by
    rw [z,Rat.natCast_mul,Rat.natCast_ofNat,p]
  refine ⟨_,inferInstance,tagged R R,_,?_,tagged_nodup f f,c.signs,?_,?_⟩
  · rw [length_tagged,z]; omega
  · have g := c.error f y
    rw [p] at g; exact g
  have g := c.det_sq f f rfl
  change (let H := signedBlocks (surround (addId L)) (separated L L)
          minor H (tagged R R) (tagged R R) * minor H (tagged R R) (tagged R R) =
            (16*((K.length : Rat)*K.length-1))^R.length) at g
  rw [z,p] at g
  exact g

variable {α β : Type} [DecidableEq α] [DecidableEq β] {I : List α} {J : List β}
  {H : Matrix α β} {n : Rat}

theorem Both.classify (g : Both I J H n) (h : High I J H n) :
    Hadamard I J H ∨ Tight I J H n := by
  by_cases z : 0 < energy I I (quarter J H n)
  · exact .inr ⟨g,g.sharp_energy h z⟩
  left
  refine ⟨g.signs,?_⟩
  intro i hi k hk
  have f := Rat.le_antisymm (Rat.not_lt.mp z) (energy_nonneg _ _ _)
  have w := (total_zero_iff (l := I) (fun u _ => cost_nonneg I (quarter J H n) u)).mp f
  rw [g.gram_decomp,dot_zero (w i hi) k hk,g.size]; grind

end FJ.MaxDet.Band
