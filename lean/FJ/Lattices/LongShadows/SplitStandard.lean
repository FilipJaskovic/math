import FJ.Lattices.LongShadows.SplitProduct

/-!
# The standard lattice

Characteristic covectors of `ℤⁿ` are exactly the integral vectors with
all coordinates odd. Their minimum is attained by the all-ones vector.
-/

namespace FJ.Lattices.LongShadows.IntLattice

variable {n : Nat}

theorem dotQ_stdLattice (x y : RatVec n) :
    (stdLattice n).dotQ x y = sumFinRat fun i => x i * y i := by
  rw [← SymBilin.std_dot]
  unfold dotQ SymBilin.dot
  congr 1
  funext i j
  by_cases h : i = j <;> simp [bilin, SymBilin.ofIntGram, stdLattice, SymBilin.std, h]

theorem dotI_stdLattice (x y : IntVec n) :
    (stdLattice n).dotI x y = sumFinInt fun i => x i * y i := by
  apply Rat.intCast_inj.mp
  rw [← dotQ_ofInt, dotQ_stdLattice, sumFinInt_cast_rat]
  exact sumFinRat_congr fun _ => (Rat.intCast_mul _ _).symm

theorem dotI_stdLattice_unit (x : IntVec n) (i : Fin n) :
    (stdLattice n).dotI x (unitInt i) = x i := by
  rw [dotI_stdLattice, sumFinInt_congr (g := fun j => if j = i then x j else 0)
    (fun j => by by_cases h : j = i <;> simp [h, unitInt])]
  exact sumFinInt_single i x

theorem isUnimodular_stdLattice (n : Nat) : (stdLattice n).IsUnimodular := by
  intro x hx
  have int (i : Fin n) : ∃ z : Int, x i = z := by
    have h := hx (unitInt i)
    rw [dotQ_stdLattice, sumFinRat_congr (g := fun j => if j = i then x j else 0)
      (fun j => by by_cases e : j = i <;> simp [e, unitInt, ofInt]),
      sumFinRat_single i x] at h
    exact h
  exact ⟨fun i => Classical.choose (int i), funext fun i => Classical.choose_spec (int i)⟩

private theorem odd_pair (x z : Int) (h : x % 2 = 1) : (x * z - z * z) % 2 = 0 := by
  rw [Int.sub_emod, Int.mul_emod, Int.mul_emod z z, h]
  rcases show z % 2 = 0 ∨ z % 2 = 1 by omega with hz | hz <;> rw [hz] <;> decide

theorem isCharCovector_stdLattice (x : RatVec n) :
    (stdLattice n).IsCharCovector x ↔ ∃ z : IntVec n, x = ofInt z ∧ ∀ i, z i % 2 = 1 := by
  constructor
  · intro hx
    obtain ⟨z, rfl⟩ := isUnimodular_stdLattice _ _ hx.1
    refine ⟨z, rfl, fun i => ?_⟩
    obtain ⟨k, hk⟩ := hx.2 (unitInt i)
    rw [dotQ_ofInt, normI_as_dotI, dotI_stdLattice_unit, dotI_stdLattice_unit,
      ← Rat.intCast_sub] at hk
    have hi : z i - unitInt i i = 2 * k := Rat.intCast_inj.mp (by
      rw [hk, Rat.intCast_mul]; rfl)
    simp [unitInt] at hi
    omega
  · rintro ⟨z, rfl, hz⟩
    refine ⟨fun v => ⟨_, dotQ_ofInt _ _ _⟩, fun v => ?_⟩
    have hs (l : List (Fin n)) :
        sumListInt (l.map fun i => z i * v i - v i * v i) % 2 = 0 := by
      induction l with
      | nil => rfl
      | cons i l ih =>
        rw [List.map_cons, sumListInt_cons, Int.add_emod, odd_pair _ _ (hz i), ih]
        rfl
    have hp : (sumFinInt fun i => z i * v i - v i * v i) % 2 = 0 := hs _
    rw [sumFinInt_sub] at hp
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hp
    refine ⟨k, ?_⟩
    rw [dotQ_ofInt, normI_as_dotI, dotI_stdLattice, dotI_stdLattice,
      ← Rat.intCast_sub, hk, Rat.intCast_mul]
    rfl

theorem charMin_stdLattice (n : Nat) : (stdLattice n).charMin = (n : Rat) := by
  have count : (sumFinRat fun _ : Fin n => 1) = (n : Rat) := by
    rw [sumFinRat, sumListRat_map_const, List.length_finRange, Rat.mul_one]
  apply Rat.le_antisymm
  · let w : IntVec n := fun _ => 1
    have hc : (stdLattice n).IsCharCovector (ofInt w) :=
      (isCharCovector_stdLattice _).mpr ⟨w, rfl, fun _ => rfl⟩
    have hn : (stdLattice n).normQ (ofInt w) = (n : Rat) := by
      change (stdLattice n).dotQ _ _ = _
      rw [dotQ_stdLattice]
      simpa only [ofInt, w, Rat.intCast_one, Rat.mul_one] using count
    exact hn ▸ (stdLattice n).charMin_le hc
  · obtain ⟨x, hx, hn⟩ := (stdLattice n).exists_charMin_witness
    obtain ⟨z, rfl, hz⟩ := (isCharCovector_stdLattice x).mp hx
    rw [← hn, ← count]
    change _ ≤ (stdLattice n).dotQ _ _
    rw [dotQ_stdLattice]
    apply Transfer.sumRat_le
    intro i
    have hp := int_sq_pos (show z i ≠ 0 by have := hz i; omega)
    simp only [ofInt, ← Rat.intCast_mul]
    exact Rat.intCast_le_intCast.mpr hp

end FJ.Lattices.LongShadows.IntLattice
