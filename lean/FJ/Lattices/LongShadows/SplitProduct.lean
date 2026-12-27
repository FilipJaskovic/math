import FJ.Lattices.LongShadows.SplitMap
import FJ.Lattices.LongShadows.SplitSum

/-!
# Lattice properties of orthogonal sums and powers

The two coordinate inclusions test duality and characteristic parity
separately. Projecting short generators and adjoining the two sets of
generators give the corresponding equivalence for generation.
-/

namespace FJ.Lattices.LongShadows.IntLattice

open Transfer

variable {n m k D : Nat}

theorem ofInt_join (x : IntVec n) (y : IntVec m) :
    ofInt (joinVec x y) = joinVec (ofInt x) (ofInt y) := by
  apply join_ext
  · change ofInt (left (join x y)) = _
    rw [left_join, left_join]
  · change ofInt (right (join x y)) = _
    rw [right_join, right_join]

theorem addInt_join (x : IntVec n) (y : IntVec m) (x' : IntVec n) (y' : IntVec m) :
    addInt (joinVec x y) (joinVec x' y') = joinVec (addInt x x') (addInt y y') := by
  apply join_ext
  · change addInt (left (join x y)) (left (join x' y')) = _
    rw [left_join, left_join, left_join]
  · change addInt (right (join x y)) (right (join x' y')) = _
    rw [right_join, right_join, right_join]

theorem join_add_parts (x : IntVec n) (y : IntVec m) :
    addInt (joinVec x (zeroInt m)) (joinVec (zeroInt n) y) = joinVec x y := by
  rw [addInt_join]
  congr 1 <;> funext i <;> simp [addInt, zeroInt]

theorem join_zero_zero (n m : Nat) :
    joinVec (zeroInt n) (zeroInt m) = zeroInt (n + m) :=
  join_parts (zeroInt (n + m))

theorem intVec_zero_rank (x : IntVec 0) : x = zeroInt 0 := funext fun i => Fin.elim0 i

theorem ratVec_zero_rank (x : RatVec 0) : x = zeroRat 0 := funext fun i => Fin.elim0 i

variable (L : IntLattice n) (M : IntLattice m)

theorem normQ_join (x : RatVec n) (y : RatVec m) :
    (orthSum L M).normQ (joinVec x y) = L.normQ x + M.normQ y :=
  dotQ_join L M x y x y

theorem normI_join (x : IntVec n) (y : IntVec m) :
    (orthSum L M).normI (joinVec x y) = L.normI x + M.normI y :=
  dotI_join L M x y x y

theorem normNat_join (x : IntVec n) (y : IntVec m) :
    (orthSum L M).normNat (joinVec x y) = L.normNat x + M.normNat y := by
  apply Int.ofNat_inj.mp
  rw [Int.natCast_add, normNat_cast, normNat_cast, normNat_cast, normI_join]

theorem normI_zeroInt : L.normI (zeroInt n) = 0 := L.dotI_zero_left _

theorem normNat_zeroInt : L.normNat (zeroInt n) = 0 := by
  unfold normNat; rw [normI_zeroInt]; rfl

theorem normNat_powVec (x : IntVec n) (k : Nat) :
    (orthPow L k).normNat (powVec x k) = L.normNat x * k := by
  induction k with
  | zero => exact normNat_zeroInt (stdLattice 0)
  | succ k ih => rw [orthPow, powVec, normNat_join, ih, Nat.mul_succ]

theorem incl_left : PreservesDot L (orthSum L M) (fun x => joinVec x (zeroInt m)) := by
  intro x y
  rw [dotI_join, dotI_zero_left, Int.add_zero]

theorem incl_right : PreservesDot M (orthSum L M) (fun y => joinVec (zeroInt n) y) := by
  intro x y
  rw [dotI_join, dotI_zero_left, Int.zero_add]

theorem dualMem_join (x : RatVec n) (y : RatVec m) :
    (orthSum L M).DualMem (joinVec x y) ↔ L.DualMem x ∧ M.DualMem y := by
  constructor
  · intro h
    constructor
    · intro u
      have hh := h (joinVec u (zeroInt m))
      rw [ofInt_join, dotQ_join, ofInt_zero, show M.dotQ y (zeroRat m) = 0 from
        M.bilin.dot_zero_right _, Rat.add_zero] at hh
      exact hh
    · intro v
      have hh := h (joinVec (zeroInt n) v)
      rw [ofInt_join, dotQ_join, ofInt_zero, show L.dotQ x (zeroRat n) = 0 from
        L.bilin.dot_zero_right _, Rat.zero_add] at hh
      exact hh
  · rintro ⟨hx, hy⟩ z
    obtain ⟨u, v, rfl⟩ := split_join z
    rw [ofInt_join, dotQ_join]
    exact Integral.add (hx u) (hy v)

theorem isCharCovector_join (x : RatVec n) (y : RatVec m) :
    (orthSum L M).IsCharCovector (joinVec x y) ↔ L.IsCharCovector x ∧ M.IsCharCovector y := by
  constructor
  · rintro ⟨hd, hp⟩
    obtain ⟨hx, hy⟩ := (dualMem_join L M x y).mp hd
    refine ⟨⟨hx, fun u => ?_⟩, ⟨hy, fun v => ?_⟩⟩
    · have h := hp (joinVec u (zeroInt m))
      rw [ofInt_join, dotQ_join, normI_join, normI_zeroInt, Int.add_zero, ofInt_zero,
        show M.dotQ y (zeroRat m) = 0 from M.bilin.dot_zero_right _, Rat.add_zero] at h
      exact h
    · have h := hp (joinVec (zeroInt n) v)
      rw [ofInt_join, dotQ_join, normI_join, normI_zeroInt, Int.zero_add, ofInt_zero,
        show L.dotQ x (zeroRat n) = 0 from L.bilin.dot_zero_right _, Rat.zero_add] at h
      exact h
  · rintro ⟨hx, hy⟩
    refine ⟨(dualMem_join _ _ _ _).mpr ⟨hx.1, hy.1⟩, fun z => ?_⟩
    obtain ⟨u, v, rfl⟩ := split_join z
    obtain ⟨a, ha⟩ := hx.2 u
    obtain ⟨b, hb⟩ := hy.2 v
    refine ⟨a + b, ?_⟩
    rw [ofInt_join, dotQ_join, normI_join, Rat.intCast_add, Rat.intCast_add]
    grind

theorem charMin_orthSum : (orthSum L M).charMin = L.charMin + M.charMin := by
  apply Rat.le_antisymm
  · obtain ⟨x, hx, ex⟩ := L.exists_charMin_witness
    obtain ⟨y, hy, ey⟩ := M.exists_charMin_witness
    rw [← ex, ← ey, ← normQ_join]
    exact charMin_le _ ((isCharCovector_join _ _ _ _).mpr ⟨hx, hy⟩)
  · obtain ⟨z, hz, ez⟩ := (orthSum L M).exists_charMin_witness
    obtain ⟨x, y, rfl⟩ := split_join z
    obtain ⟨hx, hy⟩ := (isCharCovector_join _ _ _ _).mp hz
    rw [← ez, normQ_join]
    have := L.charMin_le hx
    have := M.charMin_le hy
    grind

theorem isUnimodular_orthSum : (orthSum L M).IsUnimodular ↔ L.IsUnimodular ∧ M.IsUnimodular := by
  constructor
  · intro h
    constructor
    · intro x hx
      have h0 : M.DualMem (zeroRat m) := fun _ => ⟨0, M.bilin.dot_zero_left _⟩
      obtain ⟨z, hz⟩ := h _ ((dualMem_join L M x _).mpr ⟨hx, h0⟩)
      exact ⟨left z, (left_join x (zeroRat m)).symm.trans (congrArg left hz)⟩
    · intro y hy
      have h0 : L.DualMem (zeroRat n) := fun _ => ⟨0, L.bilin.dot_zero_left _⟩
      obtain ⟨z, hz⟩ := h _ ((dualMem_join L M _ y).mpr ⟨h0, hy⟩)
      exact ⟨right z, (right_join (zeroRat n) y).symm.trans (congrArg right hz)⟩
  · rintro ⟨hL, hM⟩ z hz
    obtain ⟨x, y, rfl⟩ := split_join z
    obtain ⟨hx, hy⟩ := (dualMem_join _ _ _ _).mp hz
    obtain ⟨u, rfl⟩ := hL _ hx
    obtain ⟨v, rfl⟩ := hM _ hy
    exact ⟨joinVec u v, (ofInt_join u v).symm⟩

theorem no_units_orthSum :
    (∀ v, ¬(orthSum L M).IsUnit v) ↔ (∀ v, ¬L.IsUnit v) ∧ (∀ v, ¬M.IsUnit v) := by
  constructor
  · intro h
    exact ⟨fun v hv => h _ (((L.incl_left M).norm v).trans hv),
      fun v hv => h _ (((L.incl_right M).norm v).trans hv)⟩
  · rintro ⟨hL, hM⟩ z hz
    obtain ⟨x, y, rfl⟩ := split_join z
    unfold IsUnit at hz
    rw [normI_join] at hz
    have hx : L.normI x ≠ 1 := hL x
    have hy : M.normI y ≠ 1 := hM y
    have := L.normI_nonneg x
    have := M.normI_nonneg y
    omega

theorem generatedUpTo_orthSum (D : Nat) :
    (orthSum L M).GeneratedUpTo D ↔ L.GeneratedUpTo D ∧ M.GeneratedUpTo D := by
  constructor
  · intro h
    constructor
    · intro S hS hs x
      have hpre : IsIntSubgroup (fun z : IntVec (n+m) => S (left z)) :=
        ⟨hS.zero_mem, fun ha hb => hS.add_mem ha hb, fun ha => hS.neg_mem ha⟩
      have hc : ∀ z, (orthSum L M).normNat z ≤ D → S (left z) := by
        intro z hz
        obtain ⟨a, b, rfl⟩ := split_join z
        rw [normNat_join] at hz
        rw [left_join]
        exact hs _ (by omega)
      exact (left_join x (zeroInt m)) ▸ h _ hpre hc (join x (zeroInt m))
    · intro S hS hs y
      have hpre : IsIntSubgroup (fun z : IntVec (n+m) => S (right z)) :=
        ⟨hS.zero_mem, fun ha hb => hS.add_mem ha hb, fun ha => hS.neg_mem ha⟩
      have hc : ∀ z, (orthSum L M).normNat z ≤ D → S (right z) := by
        intro z hz
        obtain ⟨a, b, rfl⟩ := split_join z
        rw [normNat_join] at hz
        rw [right_join]
        exact hs _ (by omega)
      exact (right_join (zeroInt n) y) ▸ h _ hpre hc (join (zeroInt n) y)
  · rintro ⟨hL, hM⟩ S hS hs z
    obtain ⟨x, y, rfl⟩ := split_join z
    change S (joinVec x y)
    rw [← join_add_parts]
    exact hS.add_mem (hL.image (L.incl_left M) hS hs x) (hM.image (L.incl_right M) hS hs y)

theorem isUnimodular_zero (A : IntLattice 0) : A.IsUnimodular :=
  fun x _ => ⟨zeroInt 0, (ratVec_zero_rank x).trans (ofInt_zero _).symm⟩

theorem charMin_zero (A : IntLattice 0) : A.charMin = 0 := by
  obtain ⟨x, _, hx⟩ := A.exists_charMin_witness
  rw [← hx, ratVec_zero_rank x]
  exact A.bilin.dot_zero_left _

theorem no_units_zero (A : IntLattice 0) (v : IntVec 0) : ¬A.IsUnit v := by
  rw [IsUnit, intVec_zero_rank v, normI_zeroInt]; decide

theorem generatedUpTo_zero (A : IntLattice 0) (D : Nat) : A.GeneratedUpTo D := by
  intro S hS _ v
  rw [intVec_zero_rank v]
  exact hS.zero_mem

theorem LatticeEquiv.orthSum_zero (A : IntLattice 0) : LatticeEquiv (orthSum L A) L := by
  have hs : Function.Surjective (fun x => joinVec (n := n) x (zeroInt 0)) := by
    intro z
    obtain ⟨x, y, rfl⟩ := split_join z
    exact ⟨x, by rw [intVec_zero_rank y]⟩
  exact ((incl_left L A).equivAt hs (zeroInt n)).equiv.symm

theorem LatticeEquiv.zero_orthSum (A : IntLattice 0) : LatticeEquiv (orthSum A M) M := by
  have hs : Function.Surjective (fun y => joinVec (m := m) (zeroInt 0) y) := by
    intro z
    obtain ⟨x, y, rfl⟩ := split_join z
    exact ⟨y, by rw [intVec_zero_rank x]⟩
  exact ((incl_right A M).equivAt hs (zeroInt m)).equiv.symm

theorem charMin_orthPow (k : Nat) :
    (orthPow L k).charMin = L.charMin * (k : Rat) := by
  induction k with
  | zero =>
    change (stdLattice 0).charMin = L.charMin * 0
    rw [charMin_zero, Rat.mul_zero]
  | succ k ih =>
    rw [orthPow, charMin_orthSum, ih, Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl,
      Rat.mul_add, Rat.mul_one]

variable {L M}

theorem IsUnimodular.orthSum (hL : L.IsUnimodular) (hM : M.IsUnimodular) :
    (L.orthSum M).IsUnimodular := (isUnimodular_orthSum L M).mpr ⟨hL, hM⟩

theorem IsUnimodular.orthPow (hL : L.IsUnimodular) (k : Nat) :
    (L.orthPow k).IsUnimodular := by
  induction k with
  | zero => exact isUnimodular_zero (stdLattice 0)
  | succ k ih => exact ih.orthSum hL

theorem GeneratedUpTo.orthSum (hL : L.GeneratedUpTo D) (hM : M.GeneratedUpTo D) :
    (L.orthSum M).GeneratedUpTo D := (generatedUpTo_orthSum L M D).mpr ⟨hL, hM⟩

theorem GeneratedUpTo.orthPow (hL : L.GeneratedUpTo D) (k : Nat) :
    (L.orthPow k).GeneratedUpTo D := by
  induction k with
  | zero => exact generatedUpTo_zero (stdLattice 0) D
  | succ k ih => exact ih.orthSum hL

theorem no_units_orthPow (hL : ∀ v, ¬L.IsUnit v) (k : Nat) :
    ∀ v, ¬(L.orthPow k).IsUnit v := by
  induction k with
  | zero => exact no_units_zero (stdLattice 0)
  | succ k ih => exact (no_units_orthSum _ _).mpr ⟨ih, hL⟩

theorem IsCharCovector.powVec {w : IntVec n} (hw : L.IsCharCovector (ofInt w)) (k : Nat) :
    (L.orthPow k).IsCharCovector (ofInt (powVec w k)) := by
  induction k with
  | zero =>
    obtain ⟨x, hx⟩ := (stdLattice 0).exists_charCovector
    rw [ratVec_zero_rank x, ← ofInt_zero] at hx
    exact hx
  | succ k ih =>
    rw [orthPow, IntLattice.powVec, ofInt_join]
    exact (isCharCovector_join _ _ _ _).mpr ⟨ih, hw⟩

end FJ.Lattices.LongShadows.IntLattice
