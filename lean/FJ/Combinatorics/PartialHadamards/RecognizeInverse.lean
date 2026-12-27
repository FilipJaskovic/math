import FJ.Combinatorics.PartialHadamards.RecognizeFrame
import FJ.Combinatorics.PartialHadamards.SignsMinimum
import FJ.Combinatorics.PartialHadamards.SignsIndex

/-!
# Transfer and recovery of a characteristic frame

Every presentation of the scaled lattice of a code determines the
normalizing unit and the columns. Their pairings give back the original
presentation, so forming a code and lifting it are inverse operations.
-/

namespace FJ.Combinatorics.PartialHadamards

open FJ.Lattices.LongShadows

variable {m n : Nat} {U V : IntLattice n} {E : ModCode m n}

namespace CharacteristicFrame

variable (M : CharacteristicFrame U)

theorem charMin_mul (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) :
    (m : Rat) * U.charMin = 4*((M.code m).mu : Rat) :=
  (M.model hn hm hodd).charMin_mul (M.isCode hn hm hodd) hn hm hodd

theorem charMin_add (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) :
    U.charMin + 8*((M.code m).d : Rat) = n :=
  (M.model hn hm hodd).charMin_add (M.isCode hn hm hodd) hn hm hodd

theorem index (N : CharacteristicFrame V) (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) :
    IndexEq M.image N.image ((M.code m).index (N.code m)) := by
  rw [← (M.recognize hn hm hodd).2, ← (N.recognize hn hm hodd).2]
  exact (M.isCode hn hm hodd).index_L hn hm hodd (N.code m)

theorem code_eq_iff (hE : E.IsCode) (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) :
    M.code m = E ↔ M.image = E.L := by
  constructor
  · intro he
    rw [← (M.recognize hn hm hodd).2, he]
  · intro he
    apply ModCode.le_antisymm
    · apply ModCode.span_le
      rw [he]
      exact fun hx => hx.1
    · intro x hx
      obtain ⟨y, z, hy, hz⟩ := (hE.reduction_L hn hm hodd).mp hx
      rw [← he] at hy
      have h := (M.code m).sub_mem (ModCode.mem_span m hy) ((M.code m).multiple_mem z)
      rwa [← hz, show subInt y (subInt y x) = x by funext j; simp only [subInt]; omega] at h

/-- An even vector has scaled coordinates twice an element of the
even-sum part of the full residue preimage. -/
theorem even_iff (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) (x : IntVec n) :
    U.normI x % 2 = 0 ↔
      ∃ a, (M.code m).D a ∧ M.combine a = smulInt (2*m : Int) x := by
  constructor
  · intro hx
    let a : IntVec n := fun i => M.coordinates x i / 2
    have hc : M.coordinates x = smulInt 2 a := by
      funext i
      have h := M.coordinates_parity x i
      simp only [smulInt, a]
      omega
    have he : M.combine a = smulInt (2*m : Int) x := by
      apply M.coordinates_inj (by omega)
      rw [M.coordinates_combine, M.coordinates_smul, hc]
      funext i
      simp only [smulInt, ← Int.mul_assoc, show (2*m : Int)*2 = n by omega]
    exact ⟨a, (M.combine_even_iff hn hm hodd a).mp ⟨x, he⟩, he⟩
  · rintro ⟨a, _, he⟩
    have h := congrArg M.coordinates he
    rw [M.coordinates_combine, M.coordinates_smul] at h
    let i : Fin n := ⟨0, by omega⟩
    have h' := congrFun h i
    simp only [smulInt, show (n : Int) = (2*m : Int)*2 by omega] at h'
    rw [Int.mul_assoc (2*m : Int)] at h'
    have h'' := Int.eq_of_mul_eq_mul_left (show (2*m : Int) ≠ 0 by omega) h'
    rw [← M.coordinates_parity x i, ← h'']
    omega

end CharacteristicFrame

/-- The axes scaled by the width and the all-ones vector recover the characteristic
columns and the normalizing unit inside any model of the scaled lattice. -/
theorem ScaledModel.exists_frame (B : ScaledModel E.L U) (hE : E.IsCode)
    (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) :
    ∃ M : CharacteristicFrame U, M.coordinates = B.vec ∧ M.code m = E := by
  obtain ⟨e, he⟩ := B.onto hE.ones_mem_L
  have axes (i : Fin n) : ∃ v, B.vec v = smulInt (n : Int) (unitInt i) :=
    B.onto (E.multiple_mem_L hn (unitInt i))
  let cols := fun i => Classical.choose (axes i)
  have hc (i : Fin n) : B.vec (cols i) = smulInt (n : Int) (unitInt i) :=
    Classical.choose_spec (axes i)
  have hpair (x : IntVec n) (i : Fin n) : U.dotI x (cols i) = B.vec x i := by
    apply Int.eq_of_mul_eq_mul_left (show (n : Int) ≠ 0 by omega)
    rw [← B.dot, hc, dotI_smul_right, dotI_unit_right]
  let M : CharacteristicFrame U := {
    unimodular := B.unimodular hE hn hm
    col := cols
    orth := by
      intro i j
      rw [hpair, hc]
      by_cases h : i = j <;> simp [smulInt, unitInt, h, Ne.symm]
    char := fun i => B.axis_char hE hn hm hodd (hc i)
    e := e
    unit := by
      rw [B.isUnit_iff (by omega), he, dotI_ones_left, sum_ones]
    normalized := by
      intro i
      rw [hpair, he]
      rfl
  }
  have hM : M.coordinates = B.vec := funext fun x => funext (hpair x)
  refine ⟨M, hM, (M.code_eq_iff hE hn hm hodd).mpr ?_⟩
  funext x
  apply propext
  unfold CharacteristicFrame.image
  rw [hM]
  exact ⟨by rintro ⟨y, rfl⟩; exact B.mem y, B.onto⟩

theorem ModCode.IsCode.exists_frame (hE : E.IsCode)
    (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) :
    ∃ M : CharacteristicFrame (hE.lattice hn hm hodd), M.code m = E := by
  obtain ⟨M, _, hM⟩ := (hE.model hn hm hodd).exists_frame hE hn hm hodd
  exact ⟨M, hM⟩

end FJ.Combinatorics.PartialHadamards
