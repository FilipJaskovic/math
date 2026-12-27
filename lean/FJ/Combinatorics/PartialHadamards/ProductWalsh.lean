import FJ.Combinatorics.PartialHadamards.CodeRows
import FJ.Combinatorics.PartialHadamards.DesignIndex
import FJ.Combinatorics.PartialHadamards.ProductDependence

/-!
# Attaining every positive deficit at the lower endpoint

Repeat each column of the order-four Walsh matrix `m` times. Every
self-dual extension of its row span has the same four counted lines.
-/

namespace FJ.Combinatorics.PartialHadamards
open FJ.Lattices.LongShadows

namespace Walsh

/-- Order-four Walsh matrix, with the three nonconstant rows ordered by
the position of their second positive entry. -/
def four (i j : Fin 4) : Int := if i.val = 0 ∨ j.val = 0 ∨ i = j then 1 else -1

def repeated (m : Nat) (i : Fin 4) : IntVec (4*m) := fun j => four i (outerIndex j)

def family (m : Nat) : List (IntVec (4*m)) := [0, 1, 2, 3].map (repeated m)

theorem repeated_dot (m : Nat) (i j : Fin 4) :
    dotI (repeated m i) (repeated m j) = dotI (four i) (four j) * m := by
  unfold dotI
  rw [sumFinInt_prod, ← sumFinInt_mul_right]
  apply sumFinInt_congr
  intro k
  rw [← sum_ones m, ← sumFinInt_mul_left]
  apply sumFinInt_congr
  intro l
  simp only [repeated, outerIndex_pairIndex, ones, Int.mul_one]

theorem isPartial (m : Nat) : IsPartialHadamard (family m) := by
  constructor
  · intro x hx j
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    unfold repeated four
    split <;> simp
  · have h : ∀ i j : Fin 4, i ≠ j → dotI (four i) (four j) = 0 := by decide
    apply List.pairwise_map.mpr
    exact (show ([0, 1, 2, 3] : List (Fin 4)).Nodup by decide).imp
      (fun {i j} hij => by rw [repeated_dot, h i j hij, Int.zero_mul])

theorem ones_mem (m : Nat) : ones (4*m) ∈ family m := by
  refine List.mem_map.mpr ⟨0, by simp, ?_⟩
  funext j
  simp [repeated, four, ones]

theorem product (m : Nat) : rowProduct (family m) = ones (4*m) := by
  have h : ∀ j : Fin 4, four 0 j * (four 1 j * (four 2 j * (four 3 j * 1))) = 1 := by decide
  funext j
  exact h (outerIndex j)

theorem constant (m : Nat) : ConstantProduct (family m) := by
  intro i j
  rw [product]
  rfl

theorem maximal {m : Nat} (hodd : m%2=1) : MaximalRows (family m) :=
  (isPartial m).maximal_of_product rfl hodd (List.ne_nil_of_mem (ones_mem m))
    (show 2 ∣ 4 by decide) (constant m)

theorem extension {m : Nat} (hm : 3 ≤ m) (hodd : m%2=1) {E : ModCode m (4*m)}
    (hE : E.IsCode) (hle : rowSpan m (family m) ≤ E) :
    E.t = 4 ∧ E.mu = m ∧ 2*E.d + 1 = m ∧ E.r = 8*E.d := by
  have he := ((isPartial m).length_add_deficit_eq_iff rfl hm hodd hE
    (fun _ hx => hle (mem_rowSpan m hx)) (List.ne_nil_of_mem (ones_mem m))).mpr
      ⟨show 4 ∣ 4 by decide, constant m⟩
  have hle' := (isPartial m).length_le_t (by omega) (ones_mem m) hle
  have hcount : (family m).length = 4 := rfl
  have := hE.t_add_r rfl hm hodd
  have := hE.lower_row_bound rfl hm hodd
  have hmu := hE.scaled_mu_eq rfl hm hodd
  rw [show ((4*m : Nat) : Int) - 8*E.d = 4 by omega, Int.mul_comm] at hmu
  omega

end Walsh

/-- The lower endpoint in Theorem A occurs at every positive deficit. -/
theorem exists_lower_endpoint (d : Nat) (hd : 1 ≤ d) :
    ∃ E : ModCode (2*d+1) (4*(2*d+1)),
      E.IsCode ∧ E.t = 4 ∧ E.mu = 2*d+1 ∧ E.d = d ∧ E.r = 8*d := by
  have ho : (2*d+1)%2 = 1 := by omega
  obtain ⟨E, hE, hle⟩ :=
    (Walsh.isPartial (2*d+1)).exists_extension rfl ho (Walsh.ones_mem _)
  obtain ⟨ht, hmu, he, hr⟩ := Walsh.extension (by omega) ho hE hle
  exact ⟨E, hE, ht, hmu, by omega, by omega⟩

end FJ.Combinatorics.PartialHadamards
