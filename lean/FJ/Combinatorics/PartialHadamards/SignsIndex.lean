import FJ.Combinatorics.PartialHadamards.SignsCongruences
import FJ.Combinatorics.PartialHadamards.PathsIndex

/-!
# Reduction and intersection indices

Subtract the total from one entry and multiply by the even number `m+1`.
This gives a sum-zero constant-parity lift of the same residue. A transversal
for two codes then lifts to a transversal for each pair of lattices.
-/

namespace FJ.Combinatorics.PartialHadamards.ModCode

open FJ.Lattices.LongShadows

variable {m n : Nat} {E : ModCode m n} {x y : IntVec n}

/-- An explicit lift, using coordinate `i` to correct the sum. -/
def zeroSumLift (m : Nat) (i : Fin n) (x : IntVec n) : IntVec n :=
  smulInt ((m : Int) + 1) (subInt x (smulInt (sumFinInt x) (unitInt i)))

theorem IsCode.zeroSumLift_congr (hE : E.IsCode) (i : Fin n) (hx : x ∈ E) :
    ∃ z, subInt (zeroSumLift m i x) x = smulInt (m : Int) z := by
  obtain ⟨k, hk⟩ := hE.sum_dvd hx
  refine ⟨subInt x (smulInt (((m : Int)+1)*k) (unitInt i)), ?_⟩
  funext j
  simp only [zeroSumLift, subInt, smulInt, hk]
  grind

theorem IsCode.zeroSumLift_sub (hE : E.IsCode) (i : Fin n) (F : ModCode m n) (hx : x ∈ E) :
    subInt (zeroSumLift m i x) x ∈ F := by
  obtain ⟨z, hz⟩ := hE.zeroSumLift_congr i hx
  rw [hz]
  exact F.multiple_mem z

theorem IsCode.zeroSumLift_mem (hE : E.IsCode) (i : Fin n) (hodd : m%2 = 1) (hx : x ∈ E) :
    E.K (zeroSumLift m i x) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := E.add_mem (hE.zeroSumLift_sub i E hx) hx
    rwa [show addInt (subInt (zeroSumLift m i x) x) x = zeroSumLift m i x by
      funext j; simp only [addInt, subInt]; omega] at h
  · unfold zeroSumLift smulInt subInt
    rw [sumFinInt_mul_left, sumFinInt_sub, sumFinInt_mul_left, sum_unit]
    simp
  · intro j k
    unfold zeroSumLift smulInt
    rw [Int.mul_emod, Int.mul_emod ((m : Int) + 1) (_ : Int) 2,
      show ((m : Int) + 1) % 2 = 0 by omega]
    simp

theorem IsCode.reduction_K (hE : E.IsCode) (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) :
    x ∈ E ↔ ∃ y z, E.K y ∧ subInt y x = smulInt (m : Int) z := by
  constructor
  · intro hx
    let i : Fin n := ⟨0, by omega⟩
    obtain ⟨z, hz⟩ := hE.zeroSumLift_congr i hx
    exact ⟨_, z, hE.zeroSumLift_mem i hodd hx, hz⟩
  · rintro ⟨y, z, hy, hz⟩
    have h := E.sub_mem hy.1 (E.multiple_mem z)
    rwa [← hz, show subInt y (subInt y x) = x by funext j; simp only [subInt]; omega] at h

theorem IsCode.reduction_L (hE : E.IsCode) (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) :
    x ∈ E ↔ ∃ y z, E.L y ∧ subInt y x = smulInt (m : Int) z := by
  constructor
  · intro hx
    obtain ⟨y, z, hy, hz⟩ := (hE.reduction_K hn hm hodd).mp hx
    exact ⟨y, z, (K_iff.mp hy).1, hz⟩
  · rintro ⟨y, z, hy, hz⟩
    have h := E.sub_mem hy.1 (E.multiple_mem z)
    rwa [← hz, show subInt y (subInt y x) = x by funext j; simp only [subInt]; omega] at h

private theorem index_lift (hE : E.IsCode) (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1)
    (F : ModCode m n) {P Q : IntVec n → Prop}
    (hP : IsIntSubgroup P) (hQ : IsIntSubgroup Q)
    (hKP : ∀ {x}, E.K x → P x) (hPE : ∀ {x}, P x → x ∈ E)
    (he : ∀ {x}, P x → (Q x ↔ x ∈ F)) :
    IndexEq P Q (E.index F) := by
  let i : Fin n := ⟨0, by omega⟩
  let f := zeroSumLift m i
  have hf {x} (hx : x ∈ E) : P (f x) := hKP (hE.zeroSumLift_mem i hodd hx)
  have hc {x} (hx : x ∈ E) : subInt (f x) x ∈ F := hE.zeroSumLift_sub i F hx
  apply (E.indexEq F (by omega)).transport hQ f hf
  · intro x y hx hy
    rw [he (hP.sub_mem (hf hx) (hf hy))]
    have h := F.sub_mem (hc hx) (hc hy)
    constructor
    · intro hxy
      have h' := F.sub_mem hxy h
      rwa [show subInt (subInt (f x) (f y)) (subInt (subInt (f x) x) (subInt (f y) y)) =
        subInt x y by funext j; simp only [subInt]; omega] at h'
    · intro hxy
      have h' := F.add_mem hxy h
      rwa [show addInt (subInt x y) (subInt (subInt (f x) x) (subInt (f y) y)) =
        subInt (f x) (f y) by funext j; simp only [addInt, subInt]; omega] at h'
  · intro x hx
    refine ⟨x, hPE hx, (he (hP.sub_mem hx (hf (hPE hx)))).mpr ?_⟩
    rw [show subInt x (f x) = negInt (subInt (f x) x) by funext j; simp only [subInt, negInt]; omega]
    exact F.neg_mem (hc (hPE hx))

theorem IsCode.index_L (hE : E.IsCode) (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1)
    (F : ModCode m n) : IndexEq E.L F.L (E.index F) :=
  index_lift hE hn hm hodd F E.L_subgroup F.L_subgroup
    (fun hx => (K_iff.mp hx).1) (fun hx => hx.1) (fun hx => ⟨fun h => h.1, fun h => ⟨h, hx.2⟩⟩)

theorem IsCode.index_K (hE : E.IsCode) (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1)
    (F : ModCode m n) : IndexEq E.K F.K (E.index F) :=
  index_lift hE hn hm hodd F E.K_subgroup F.K_subgroup
    (fun hx => hx) (fun hx => hx.1) (fun hx => ⟨fun h => h.1, fun h => ⟨h, hx.2⟩⟩)

end FJ.Combinatorics.PartialHadamards.ModCode
