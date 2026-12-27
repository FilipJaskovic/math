import FJ.Lattices.LongShadows.SplitProperties

/-!
# Splitting off unimodular sublattices

Restricting the functional defined by an ambient lattice vector to a
unimodular sublattice represents it by a vector of that sublattice.
The difference belongs to the integral orthogonal complement. No
condition on the determinant of the ambient lattice is needed.
-/

namespace FJ.Lattices.LongShadows.IntLattice

open Transfer

variable {n d m k : Nat} {L : IntLattice n} {B : IntLattice d} {M : IntLattice m}

/-- The map from the direct sum specified by its two restrictions. -/
def sumMap (f : IntVec d → IntVec n) (g : IntVec m → IntVec n) (z : IntVec (d + m)) :
    IntVec n := addInt (f (left z)) (g (right z))

theorem sumMap_join (f : IntVec d → IntVec n) (g : IntVec m → IntVec n)
    (x : IntVec d) (y : IntVec m) :
    sumMap f g (joinVec x y) = addInt (f x) (g y) := by
  rw [sumMap, left_join, right_join]

namespace PreservesDot

variable {f : IntVec d → IntVec n} {g : IntVec m → IntVec n}

theorem orthSum (hf : PreservesDot B L f) (hg : PreservesDot M L g)
    (hp : ∀ x y, L.dotI (f x) (g y) = 0) :
    PreservesDot (B.orthSum M) L (sumMap f g) := by
  intro x y
  unfold sumMap
  rw [L.dotI_add_left, L.dotI_add_right, L.dotI_add_right, hf, hg, hp,
    L.dotI_comm (g _) (f _), hp, Int.add_zero, Int.zero_add, dotI_orthSum]

/-- Restrict an integral functional and represent it on the unimodular domain. -/
theorem project (hf : PreservesDot B L f) (hu : B.IsUnimodular) (x : IntVec n) :
    ∃ z, ∀ u, L.dotI (subInt x (f z)) (f u) = 0 := by
  let c : IntVec d := fun i => L.dotI x (f (unitInt i))
  have hd : B.DualMem (B.dualOfInt c) := (B.dualMem_iff_exists_dualOfInt _).mpr ⟨c, rfl⟩
  obtain ⟨z, hz⟩ := hu _ hd
  refine ⟨z, fun u => ?_⟩
  rw [L.dotI_sub_left, hf, Int.sub_eq_zero]
  apply Rat.intCast_inj.mp
  rw [← B.dotQ_ofInt, ← hz, B.dualOfInt_dot]
  apply congrArg (fun t : Int => (t : Rat))
  rw [hf.map_basis u, L.dotI_linComb_right]
  exact sumFinInt_congr fun _ => Int.mul_comm _ _

/-- A unimodular sublattice is an orthogonal direct summand. The same
complement works for every distinguished vector of the sublattice. -/
theorem split (hf : PreservesDot B L f) (hu : B.IsUnimodular) :
    ∃ (m : Nat) (M : IntLattice m), d + m = n ∧
      ∀ w, LatticeEquivAt L (f w) (B.orthSum M) (joinVec w (zeroInt m)) := by
  let S : IntVec n → Prop := fun x => ∀ y, L.dotI x (f y) = 0
  have hS : IsIntSubgroup S := by
    refine ⟨fun _ => L.dotI_zero_left _, ?_, ?_⟩
    · intro x y hx hy u
      rw [L.dotI_add_left, hx u, hy u, Int.add_zero]
    · intro x hx u
      rw [L.dotI_neg_left, hx u, Int.neg_zero]
  obtain ⟨m, M, g, _, hg, hr⟩ := L.exists_isometric_subgroup S hS
  have hp : ∀ x y, L.dotI (f x) (g y) = 0 := by
    intro x y
    rw [L.dotI_comm]
    exact (hr _).mpr ⟨y, rfl⟩ x
  have hs : Function.Surjective (sumMap f g) := by
    intro x
    obtain ⟨z, hz⟩ := hf.project hu x
    obtain ⟨y, hy⟩ := (hr _).mp hz
    refine ⟨joinVec z y, ?_⟩
    rw [sumMap_join, hy]
    funext i; simp [addInt, subInt]; omega
  have he := (hf.orthSum hg hp).equivAt hs
  refine ⟨m, M, (he (zeroInt _)).equiv.rank_eq, fun w => ?_⟩
  have he' := (he (joinVec w (zeroInt m))).symm
  have hw : sumMap f g (joinVec w (zeroInt m)) = f w := by
    rw [sumMap_join, hg.map_zero]
    funext i; simp [addInt, zeroInt]
  rw [hw] at he'
  exact he'

end PreservesDot

/-- Join a family of maps in the same order used to form `orthPow`. -/
def powerMap : {k : Nat} → (Fin k → IntVec d → IntVec n) → IntVec (d * k) → IntVec n
  | 0, _ => fun _ => zeroInt n
  | k + 1, f => sumMap (powerMap (fun i : Fin k => f i.castSucc)) (f (Fin.last k))

variable {f : Fin k → IntVec d → IntVec n}

theorem powerMap_orth {z : IntVec n} (hp : ∀ i x, L.dotI (f i x) z = 0)
    (y : IntVec (d * k)) : L.dotI (powerMap f y) z = 0 := by
  induction k with
  | zero => exact L.dotI_zero_left _
  | succ k ih =>
    rw [powerMap, sumMap, L.dotI_add_left, hp, Int.add_zero]
    exact ih (f := fun i => f i.castSucc) (fun _ _ => hp _ _) _

private theorem cast_ne_last (i : Fin k) : i.castSucc ≠ Fin.last k := by
  intro h
  have he : i.val = k := congrArg Fin.val h
  omega

theorem powerMap_dot (hf : ∀ i, PreservesDot B L (f i))
    (hp : ∀ i j, i ≠ j → ∀ x y, L.dotI (f i x) (f j y) = 0) :
    PreservesDot (orthPow B k) L (powerMap f) := by
  induction k with
  | zero =>
    intro x y
    change L.dotI (zeroInt n) (zeroInt n) = (stdLattice 0).dotI x y
    rw [L.dotI_zero_left, intVec_zero_rank x, dotI_zero_left]
  | succ k ih =>
    rw [orthPow, powerMap]
    apply PreservesDot.orthSum (ih (f := fun i => f i.castSucc) (fun i => hf _) ?_) (hf _)
    · intro x y
      exact powerMap_orth (fun i z => hp _ _ (cast_ne_last i) z y) x
    · intro i j h
      exact hp _ _ fun e => h (Fin.castSucc_inj.mp e)

/-- Orthogonal parts combine to a part. -/
theorem isPart_powerMap {w : IntVec n} {u : IntVec d}
    (hp : ∀ i j, i ≠ j → ∀ x y, L.dotI (f i x) (f j y) = 0)
    (hw : ∀ i, L.IsPart w (f i u)) : L.IsPart w (powerMap f (powVec u k)) := by
  induction k with
  | zero =>
    change L.dotI w (zeroInt n) = L.normI (zeroInt n)
    rw [L.dotI_zero_right, L.normI_zeroInt]
  | succ k ih =>
    let g : Fin k → IntVec d → IntVec n := fun i => f i.castSucc
    have hg := ih (f := g) (fun _ _ h => hp _ _ fun e => h (Fin.castSucc_inj.mp e))
      (fun i => hw i.castSucc)
    have hlast := hw (Fin.last k)
    have ho : L.dotI (powerMap g (powVec u k)) (f (Fin.last k) u) = 0 :=
      powerMap_orth (fun i x => hp _ _ (cast_ne_last i) x u) _
    rw [powerMap, powVec, sumMap_join]
    unfold IsPart at hg hlast ⊢
    rw [L.dotI_add_right, L.normI_add, ho, hg, hlast, Int.mul_zero, Int.add_zero]

/-- The projections fill the given norm, so the remaining component
of the distinguished lift vanishes. -/
theorem split_power {w : IntVec n} {u : IntVec d}
    (hu : B.IsUnimodular) (hf : ∀ i, PreservesDot B L (f i))
    (hp : ∀ i j, i ≠ j → ∀ x y, L.dotI (f i x) (f j y) = 0)
    (hw : ∀ i, L.IsPart w (f i u)) (hn : L.normNat w = B.normNat u * k) :
    ∃ (m : Nat) (M : IntLattice m), d * k + m = n ∧
      LatticeEquivAt L w (orthSum (orthPow B k) M) (joinVec (powVec u k) (zeroInt m)) := by
  have he := powerMap_dot hf hp
  have hpart := isPart_powerMap hp hw
  have hn' : L.normNat w = L.normNat (powerMap f (powVec u k)) := by
    rw [he.normNat, normNat_powVec, hn]
  have hw' : w = powerMap f (powVec u k) := by
    apply L.eq_of_normI_sub
    unfold IsPart at hpart
    rw [hpart, ← L.normNat_cast, ← L.normNat_cast, hn']
    omega
  obtain ⟨m, M, hr, h⟩ := he.split (hu.orthPow k)
  exact ⟨m, M, hr, hw'.symm ▸ h (powVec u k)⟩

end FJ.Lattices.LongShadows.IntLattice
