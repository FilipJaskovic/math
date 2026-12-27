import FJ.Lattices.LongShadows.PackingBasic
import FJ.CodingTheory.BinaryShadows.Fourier

/-!
# Binary labels of the projected lattice

Two bit lifts of the same vector differ by a relation on the projected
positions. Thus the sign of a functional is independent of the chosen
lift and gives a character of the whole embedded lattice.
-/

namespace FJ.Lattices.LongShadows.IntLattice.LeadingList.Bulk

open Classical FJ.BinaryShadows Circuits

variable {m n : Nat} {L : IntLattice n} {a b w : IntVec n}
  {T : L.LeadingList a b w m} {P : List (Fin m)}

variable (D : Bulk T P) {u v : RatVec n} {x y c : Word m}

/-- The binary relation code on the selected positions. -/
def kernel (T : L.LeadingList a b w m) (P : List (Fin m)) : Code m :=
  fun x => On P x ∧ T.H (bits x)

include D in
theorem rel_diff (hx : On P x) (hy : On P y) :
    T.H (subInt (bits x) (bits y)) ↔ T.H (bits (x ⊞ y)) := by
  have hm : ∀ i, subInt (bits x) (bits y) i ≠ 0 → Two T.H i := by
    intro i hi
    apply D.two i
    exact by
      by_cases h : i ∈ P
      · exact h
      · simp [subInt, bits, bit_false hx h, bit_false hy h] at hi
  rw [mem_iff_residues T.H_subgroup _ hm]
  have he : residues (subInt (bits x) (bits y)) = x ⊞ y := by
    funext i
    cases ex : x i <;> cases ey : y i <;> simp [residues, subInt, bits, ex, ey]
  rw [he]

include D in
theorem kernel_linear : Linear (kernel T P) where
  zero_mem := ⟨on_zero P, T.H_subgroup.zero_mem⟩
  add_mem hx hy := ⟨on_plus hx.1 hy.1, (D.rel_diff hx.1 hy.1).mp
    (T.H_subgroup.sub_mem hx.2 hy.2)⟩

include D in
theorem bitlift_same (hx : On P x) (hy : On P y) (hu : BitLift T u x) (hv : BitLift T u y) :
    kernel T P (x ⊞ y) := by
  obtain ⟨p, hp⟩ := hu
  obtain ⟨q, hq⟩ := hv
  refine ⟨on_plus hx hy, (D.rel_diff hx hy).mp (D.ortho.H ⟨subInt p q, ?_⟩)⟩
  rw [ofInt_sub, hp, hq, F_sub]
  funext i
  simp only [subRat, addRat]
  grind

include D in
theorem bitlift_add (hx : On P x) (hu : BitLift T u x) (hv : BitLift T v y) :
    BitLift T (addRat u v) (x ⊞ y) := by
  let d : IntVec m := fun i => if x i && y i then 1 else 0
  have hd : T.H (smulInt 2 d) := by
    apply double_mem T.H_subgroup
    intro i hi
    apply D.two i
    apply hx
    cases he : x i
    · simp [d, he] at hi
    · rfl
  have he : bits (x ⊞ y) = subInt (addInt (bits x) (bits y)) (smulInt 2 d) := by
    funext i
    cases ex : x i <;> cases ey : y i <;> simp [subInt, addInt, smulInt, bits, d, ex, ey]
  obtain ⟨p, hp⟩ := hu
  obtain ⟨q, hq⟩ := hv
  refine ⟨subInt (addInt p q) (T.lift (smulInt 2 d)), ?_⟩
  rw [ofInt_sub, ofInt_add, hp, hq, T.lift_spec hd, he, F_sub, T.F_add]
  funext i
  simp only [subRat, addRat]
  grind

include D in
theorem bitlift_shift (hx : On P x) (hu : BitLift T u x) (hy : kernel T P y) :
    BitLift T u (x ⊞ y) := by
  have hv : BitLift T (zeroRat n) y := by
    refine ⟨T.lift (bits y), ?_⟩
    rw [T.lift_spec hy.2]
    funext i
    simp [addRat, zeroRat, Rat.zero_add]
  have h := D.bitlift_add hx hu hv
  rw [show addRat u (zeroRat n) = u from by funext i; simp [addRat, zeroRat, Rat.add_zero]] at h
  exact h

noncomputable def η (z : IntVec D.r) : Word m := choose (D.preimage z)

theorem η_on (z : IntVec D.r) : On P (D.η z) := (choose_spec (D.preimage z)).1

theorem η_lifts (z : IntVec D.r) : BitLift T (D.emb (ofInt z)) (D.η z) :=
  (choose_spec (D.preimage z)).2

theorem η_eval (hc : Functional T.H P c) (z : IntVec D.r) (hx : On P x)
    (hl : BitLift T (D.emb (ofInt z)) x) : dot c (D.η z) = dot c x := by
  have h := D.bitlift_same (D.η_on z) hx (D.η_lifts z) hl
  have hd := hc.2 _ h.1 h.2
  rw [dot_add_right] at hd
  cases ex : dot c (D.η z) <;> cases ey : dot c x <;> simp [ex, ey] at hd ⊢

/-- Compose a functional of the removed labels with the lifting map. -/
noncomputable def twist (hc : Functional T.H P c) : SignChar D.r where
  val z := bsign (dot c (D.η z))
  pm z := by cases dot c (D.η z) <;> simp [bsign]
  add y z := by
    have hl := D.bitlift_add (D.η_on y) (D.η_lifts y) (D.η_lifts z)
    rw [← D.emb_add, ← ofInt_add] at hl
    rw [D.η_eval hc _ (on_plus (D.η_on y) (D.η_on z)) hl, dot_add_right, bsign_xor]

theorem twist_eval (hc : Functional T.H P c) (z : IntVec D.r) (hx : On P x)
    (hl : BitLift T (D.emb (ofInt z)) x) : (D.twist hc).val z = bsign (dot c x) :=
  congrArg bsign (D.η_eval hc z hx hl)

theorem twist_def (hc : Functional T.H P c) (z : IntVec D.r) :
    (D.twist hc).val z = bsign (dot c (D.η z)) := rfl

end FJ.Lattices.LongShadows.IntLattice.LeadingList.Bulk
