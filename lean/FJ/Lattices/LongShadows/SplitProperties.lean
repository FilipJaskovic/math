import FJ.Lattices.LongShadows.SplitStandard

/-!
# Integral subgroups and unit reduction

An integer basis gives the induced metric on a subgroup. For the
perpendicular to the unit lines this identifies the abstract reduced
lattice with a canonical subgroup, so reduction respects isometry.
-/

namespace FJ.Lattices.LongShadows.IntLattice

open Transfer

variable {n m k : Nat} {L : IntLattice n} {M : IntLattice m} {N : IntLattice k}

/-- The induced Gram matrix computes all pairings in the sublattice. -/
theorem dotI_basis (L : IntLattice n) (b : Fin k → IntVec n) (x y : IntVec k) :
    L.dotI (linCombInt x b) (linCombInt y b) =
      dotIntGram (fun i j => L.dotI (b i) (b j)) x y := by
  rw [L.dotI_linComb_left]
  apply sumFinInt_congr
  intro i
  rw [L.dotI_linComb_right, ← sumFinInt_mul_left]
  apply sumFinInt_congr
  intro j
  rw [Int.mul_comm (L.dotI _ _) (x i), Int.mul_assoc, Int.mul_comm (L.dotI _ _) (y j)]

theorem exists_isometric_subgroup (L : IntLattice n) (S : IntVec n → Prop)
    (hS : IsIntSubgroup S) :
    ∃ (m : Nat) (M : IntLattice m) (f : IntVec m → IntVec n),
      m ≤ n ∧ PreservesDot M L f ∧ (∀ x, S x ↔ ∃ y, f y = x) := by
  obtain ⟨m, b, hmn, _, hspan, hinj⟩ := exists_int_basis n S hS
  have hpos : ∀ x : IntVec m, x ≠ zeroInt m →
      0 < normIntGram (fun i j => L.dotI (b i) (b j)) x := by
    intro x hx
    unfold normIntGram
    rw [← dotI_basis]
    apply L.posDef
    intro h
    have hz : linCombInt (zeroInt m) b = zeroInt n :=
      funext fun _ => sumFinInt_zero _ (fun _ => Int.zero_mul _)
    exact hx (hinj _ _ (h.trans hz.symm))
  let M : IntLattice m := ⟨fun i j => L.dotI (b i) (b j), fun _ _ => L.dotI_comm _ _, hpos⟩
  refine ⟨m, M, fun c => linCombInt c b, hmn, dotI_basis L b, fun x => ?_⟩
  rw [hspan]
  exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩

namespace PreservesDot

theorem comp {f : IntVec n → IntVec m} {g : IntVec m → IntVec k}
    (hg : PreservesDot M N g) (hf : PreservesDot L M f) :
    PreservesDot L N (fun x => g (f x)) := by
  intro x y
  rw [hg, hf]

/-- Two embeddings with the same image identify their source lattices. -/
theorem equiv_of_range {f : IntVec n → IntVec k} {g : IntVec m → IntVec k}
    (hf : PreservesDot L N f) (hg : PreservesDot M N g)
    (hr : ∀ z, (∃ x, f x = z) ↔ ∃ y, g y = z) : LatticeEquiv L M := by
  have he (x : IntVec n) : ∃ y, g y = f x := (hr _).mp ⟨x, rfl⟩
  let p x := Classical.choose (he x)
  have hp : ∀ x, g (p x) = f x := fun x => Classical.choose_spec (he x)
  have hd : PreservesDot L M p := by
    intro x y
    rw [← hg, hp, hp, hf]
  have hs : Function.Surjective p := by
    intro y
    obtain ⟨x, hx⟩ := (hr _).mpr ⟨y, rfl⟩
    exact ⟨x, hg.injective ((hp x).trans hx)⟩
  exact (hd.equivAt hs (zeroInt n)).equiv

theorem range_subgroup {f : IntVec n → IntVec m} (hf : PreservesDot L M f) :
    IsIntSubgroup (fun y => ∃ x, f x = y) := by
  constructor
  · exact ⟨_, hf.map_zero⟩
  · rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨_, hf.map_add x y⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, hf.map_neg x⟩

theorem rank_le {f : IntVec n → IntVec m} (hf : PreservesDot L M f) : n ≤ m := by
  obtain ⟨k, N, g, hkm, hg, hr⟩ := M.exists_isometric_subgroup _ hf.range_subgroup
  exact Nat.le_trans (Nat.le_of_eq (hf.equiv_of_range hg hr).rank_eq) hkm

theorem redSubgroup {f : IntVec n → IntVec m} (hf : PreservesDot L M f)
    (hs : Function.Surjective f) {x : IntVec n} (hx : L.redSubgroup x) :
    M.redSubgroup (f x) := by
  intro y hy
  obtain ⟨u, rfl⟩ := hs y
  rw [hf]
  exact hx u ((hf.norm u).symm.trans hy)

end PreservesDot

/-- Inclusion of the reduced lattice in the original coordinates. -/
noncomputable def reducedInclusion (L : IntLattice n) (x : IntVec L.reducedRank) : IntVec n :=
  linCombInt x L.reducedBasis

theorem reducedInclusion_dot (L : IntLattice n) :
    PreservesDot L.reducedLattice L L.reducedInclusion := L.dotI_basis L.reducedBasis

theorem reducedInclusion_range (L : IntLattice n) (x : IntVec n) :
    L.redSubgroup x ↔ ∃ y, L.reducedInclusion y = x := by
  rw [L.reducedBasis_spec.2.2.1]
  exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩

theorem LatticeEquiv.reducedLattice_equiv (e : LatticeEquiv L M) :
    LatticeEquiv L.reducedLattice M.reducedLattice := by
  obtain ⟨f, g, hl, hr, _, hd⟩ := e
  have hf : PreservesDot L M f := hd
  apply (hf.comp L.reducedInclusion_dot).equiv_of_range M.reducedInclusion_dot
  intro z
  rw [← M.reducedInclusion_range]
  constructor
  · rintro ⟨a, rfl⟩
    exact hf.redSubgroup (fun y => ⟨g y, hr y⟩) ((L.reducedInclusion_range _).mpr ⟨a, rfl⟩)
  · intro hz
    obtain ⟨a, ha⟩ := (L.reducedInclusion_range _).mp
      ((hf.inverse hr).redSubgroup (fun x => ⟨f x, hl x⟩) hz)
    exact ⟨a, (congrArg f ha).trans (hr z)⟩

theorem LatticeEquiv.reducedRank_eq (e : LatticeEquiv L M) :
    L.reducedRank = M.reducedRank := e.reducedLattice_equiv.rank_eq

theorem reducedLattice_equiv_of_no_units (hL : ∀ v, ¬L.IsUnit v) :
    LatticeEquiv L.reducedLattice L := by
  have hs : Function.Surjective L.reducedInclusion := fun z =>
    (L.reducedInclusion_range z).mp fun u hu => False.elim (hL u hu)
  exact (L.reducedInclusion_dot.equivAt hs (zeroInt _)).equiv

theorem reducedRank_eq_of_no_units (hL : ∀ v, ¬L.IsUnit v) : L.reducedRank = n :=
  (reducedLattice_equiv_of_no_units hL).rank_eq

/-- Removing the unit lines leaves `n - s(L)` unchanged. -/
theorem charMin_reduction (L : IntLattice n) :
    (n : Rat) - L.charMin = (L.reducedRank : Rat) - L.reducedLattice.charMin := by
  obtain ⟨j, hj, he⟩ := L.unit_splitting
  have hn := congrArg (fun x : Nat => (x : Rat)) hj
  rw [Rat.natCast_add] at hn
  rw [he.charMin_eq, charMin_orthSum, charMin_stdLattice]
  grind

theorem LatticeEquiv.orthSum {p : Nat} {P : IntLattice p}
    (e : LatticeEquiv L M) (e' : LatticeEquiv N P) :
    LatticeEquiv (L.orthSum N) (M.orthSum P) := by
  obtain ⟨f, g, _, hr, _, hd⟩ := e
  obtain ⟨f', g', _, hr', _, hd'⟩ := e'
  let a : IntVec (n + k) → IntVec (m + p) := fun x => joinVec (f (left x)) (f' (right x))
  have ha : PreservesDot (L.orthSum N) (M.orthSum P) a := by
    intro x y
    unfold a
    rw [dotI_join, hd, hd', dotI_orthSum]
  have hs : Function.Surjective a := by
    intro z
    obtain ⟨x, y, rfl⟩ := split_join z
    refine ⟨joinVec (g x) (g' y), ?_⟩
    unfold a
    rw [left_join, right_join, hr, hr']
  exact (ha.equivAt hs (zeroInt _)).equiv

theorem LatticeEquiv.orthPow (e : LatticeEquiv L M) (k : Nat) :
    LatticeEquiv (L.orthPow k) (M.orthPow k) := by
  induction k with
  | zero => exact LatticeEquiv.refl (stdLattice 0)
  | succ k ih => exact ih.orthSum e

end FJ.Lattices.LongShadows.IntLattice
