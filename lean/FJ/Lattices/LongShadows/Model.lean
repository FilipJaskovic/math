import FJ.Lattices.LongShadows.ModelEmbedding

/-!
# Uniqueness of the rank-23 model

This is the intrinsic uniqueness lemma of §7.  The integer intersection
and unimodularity guarantee every allowed mask occurs, by binary double
orthogonality.  The independent sign changes already used for §11 then
identify the lattice with the explicit model.
-/

namespace FJ.Lattices.LongShadows.IntLattice.Model

variable {n : Nat}

/-- Represent an integer-valued additive map by its values on the axes. -/
private theorem additive_ip (f : IntVec n → Int)
    (hf : ∀ x y, f (addInt x y) = f x + f y) :
    ∃ c, ∀ x, f x = ip c x := by
  let c : IntVec n := fun i => f (unitInt i)
  have hz : f (zeroInt n) = 0 := by
    have := hf (zeroInt n) (zeroInt n)
    rw [show addInt (zeroInt n) (zeroInt n) = zeroInt n by funext i; rfl] at this
    omega
  refine ⟨c, subgroup_total (S := fun x => f x = ip c x) ?_ ?_⟩
  · constructor
    · rw [ip_zero, hz]
    · intro x y hx hy
      rw [ip_add, hf, hx, hy]
    · intro x hx
      have h := hf x (negInt x)
      rw [show addInt x (negInt x) = zeroInt n by funext i; simp only [addInt, negInt, zeroInt]; omega, hz] at h
      rw [ip_neg]
      omega
  · exact fun i => (ip_unit c i).symm

/-- Double perpendicularity over the binary field, obtained by applying
integer diagonalization to the preimage containing all doubled axes. -/
private theorem binary_double_orthogonal {H : IntVec n → Prop} (hH : IsIntSubgroup H)
    (hd : ∀ x, H (smulInt 2 x)) (t : IntVec n)
    (ht : ∀ y, (∀ x, H x → ip y x % 2 = 0) → ip y t % 2 = 0) : H t := by
  obtain ⟨u, c, r, hr, d, hdpos, _, hv, hadd, hmem⟩ := diag_subgroup n H hH
  have two (i : Fin n) : ∃ v, H v ∧ c v i = 2 := by
    let x := linCombInt (unitInt i) u
    refine ⟨smulInt 2 x, hd x, ?_⟩
    rw [show smulInt 2 x = addInt x x by funext j; simp only [smulInt, addInt]; omega,
      hadd, show c x = unitInt i from hv _]
    simp [addInt, unitInt]
  apply (hmem _).mpr
  constructor
  · intro j
    let i : Fin n := ⟨j.val, by omega⟩
    obtain ⟨v, hV, hvi⟩ := two i
    have hd2 : (d j : Int) ∣ 2 := hvi ▸ ((hmem v).mp hV).1 j
    have hle := Int.le_of_dvd (by decide : (0 : Int) < 2) hd2
    have hpos := hdpos j
    by_cases h1 : (d j : Int) = 1
    · rw [h1]; exact Int.one_dvd _
    have h2 : (d j : Int) = 2 := by omega
    obtain ⟨y, hy⟩ := additive_ip (fun x => c x i)
      (fun x z => by rw [hadd]; rfl)
    rw [h2]
    change 2 ∣ c t i
    rw [hy]
    apply Int.dvd_of_emod_eq_zero
    apply ht
    intro x hx
    rw [← hy]
    have hxi : (d j : Int) ∣ c x i := ((hmem x).mp hx).1 j
    rw [h2] at hxi
    exact Int.emod_eq_zero_of_dvd hxi
  · intro i hi
    obtain ⟨v, hV, hvi⟩ := two i
    have := ((hmem v).mp hV).2 i hi
    omega

variable {L : IntLattice n} {a : Fin 23 → RatVec n}

/-- Equality of the integer-coordinate intersection with M. -/
def IntegerIntersection (a : Fin 23 → RatVec n) : Prop :=
  ∀ y, (∃ p : IntVec n, ofInt p = linCombRat (ofInt y) a) ↔ Kernel y

private theorem IntegerIntersection.doubles (hk : IntegerIntersection a) :
    ∀ j, ∃ p, ofInt p = smulRat 2 (a j) := by
  intro j
  obtain ⟨p, hp⟩ := (hk _).mpr (kernel_double (unitInt j))
  refine ⟨p, ?_⟩
  rw [hp]
  funext k
  unfold linCombRat
  rw [sumFinRat_congr (g := fun i => if i = j then 2 * a i k else 0)
    (fun i => by by_cases h : i = j <;> simp [ofInt, smulInt, unitInt, h])]
  exact sumFinRat_single j (fun i => 2 * a i k)

private theorem all_masks (hu : L.IsUnimodular) (ho : Orth L a)
    (hspan : ∀ p : IntVec n, InSpan a (ofInt p)) (hk : IntegerIntersection a)
    {t : IntVec 23} (ht : Mask t) : ∃ u, Present a u ∧ ∀ j, t j % 2 = u j % 2 := by
  let H := fun x : IntVec 23 => ∃ u, Present a u ∧ ∀ j, x j % 2 = u j % 2
  have hs := present_subgroup a
  have hH : IsIntSubgroup H := by
    constructor
    · exact ⟨_, hs.zero_mem, fun _ => rfl⟩
    · rintro x y ⟨u, hu', hx⟩ ⟨v, hv, hy⟩
      refine ⟨_, hs.add_mem hu' hv, fun j => ?_⟩
      unfold addInt
      have := hx j
      have := hy j
      omega
    · rintro x ⟨u, hu', hx⟩
      refine ⟨_, hs.neg_mem hu', fun j => ?_⟩
      have := hx j
      unfold negInt
      omega
  have hd (x) : H (smulInt 2 x) := by
    refine ⟨_, hs.zero_mem, fun j => ?_⟩
    unfold zeroInt smulInt
    omega
  apply binary_double_orthogonal hH hd t
  intro y hy
  apply ht
  apply (hk _).mp
  have hdual : L.DualMem (linCombRat (ofInt y) a) := by
    intro p
    obtain ⟨z, hz, _⟩ := axes_coordinates ho hk.doubles (hspan p)
    have hm := hy z ⟨z, ⟨p, hz⟩, fun _ => rfl⟩
    obtain ⟨k, hki⟩ := Int.dvd_of_emod_eq_zero hm
    have he := ho.pair y z
    unfold Realizes at hz
    rw [← hz, hki, Rat.intCast_mul] at he
    change L.bilin.dot _ _ = 2 * (k : Rat) at he
    rw [L.bilin.dot_smul_right] at he
    refine ⟨k, ?_⟩
    change L.bilin.dot _ _ = _
    grind
  obtain ⟨p, hp⟩ := hu _ hdual
  exact ⟨p, hp.symm⟩

private theorem present_parity (ho : Orth L a)
    (hw : L.IsCharCovector (linCombRat (ofInt W) a)) {t : IntVec 23} (ht : Present a t) :
    Parity t := by
  obtain ⟨p, hp⟩ := ht
  obtain ⟨k, hk⟩ := hw.2 p
  have hn := hp.dot hp ho
  have he := ho.pair W t
  unfold Realizes at hp
  rw [← hp] at he
  change L.bilin.dot _ _ = _ at he
  rw [L.bilin.dot_smul_right] at he
  change L.bilin.dot _ _ - _ = _ at hk
  have hwi : ip W t = 2 * L.normI p + 4 * k := by
    apply Rat.intCast_inj.mp
    rw [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_mul]
    change (ip W t : Rat) = 2 * (L.normI p : Rat) + 4 * (k : Rat)
    grind
  unfold Parity
  rw [hwi, hn]
  change (4 * L.normI p - 2 * (2 * L.normI p + 4 * k)) % 8 = 0
  omega

/-- Lemma 7.1. In the space of the 23 specified axes, the integer
intersection and the characteristic vector determine the unimodular
lattice up to isometry. -/
theorem unique (hu : L.IsUnimodular) (ho : Orth L a)
    (hspan : ∀ p : IntVec n, InSpan a (ofInt p)) (hk : IntegerIntersection a)
    (hw : L.IsCharCovector (linCombRat (ofInt W) a)) :
    LatticeEquiv O23 L := by
  have hm (y) (hy : Kernel y) : Present a (smulInt 2 y) := by
    obtain ⟨p, hp⟩ := (hk _).mpr hy
    exact ⟨p, (realizes_double _ _ _).mpr hp⟩
  have hl (i) : ∃ t, Present a t ∧ Parity t ∧ ∀ j, t j % 2 = row i j % 2 := by
    obtain ⟨t, ht, he⟩ := all_masks hu ho hspan hk (gen_mask i)
    exact ⟨t, ht, present_parity ho hw ht, fun j => (he j).symm.trans (gen_mod i j)⟩
  obtain ⟨f, hadd, hdot, _, _, hsurj⟩ := axes_embedding ho hk.doubles hm hl
  have hs (p) := hsurj p (hspan p)
  let g := fun p => Classical.choose (hs p)
  have hg (p) : f (g p) = p := Classical.choose_spec (hs p)
  refine ⟨f, g, ?_, hg, hadd, hdot⟩
  intro x
  have he : O23.normI (subInt (g (f x)) x) = 0 := by
    rw [O23.normI_sub]
    change O23.dotI _ _ - 2 * O23.dotI _ _ + O23.dotI _ _ = 0
    rw [← hdot, ← hdot, ← hdot, hg]
    omega
  have hz := (O23.normI_eq_zero_iff _).mp he
  funext j
  have := congrFun hz j
  simp only [subInt, zeroInt] at this
  omega

end FJ.Lattices.LongShadows.IntLattice.Model
