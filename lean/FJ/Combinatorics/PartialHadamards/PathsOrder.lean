import FJ.Combinatorics.PartialHadamards.PathsIndexEq

/-!
# Additive orders in quotients

The positive generator of the scalar annihilator measures the cost of adjoining
one vector. All statements use integer lifts.
-/

namespace FJ.Combinatorics.PartialHadamards

open FJ.Lattices.LongShadows

/-- The order of the class of x modulo M is d. -/
structure HasOrder {n : Nat} (M : IntVec n → Prop) (x : IntVec n) (d : Nat) : Prop where
  pos : 0 < d
  iff : ∀ a : Int, M (smulInt a x) ↔ (d : Int) ∣ a

namespace HasOrder

variable {n : Nat} {M L : IntVec n → Prop} {x : IntVec n} {d e : Nat}

theorem multiple (h : HasOrder M x d) : M (smulInt d x) :=
  (h.iff d).mpr (Int.dvd_refl _)

theorem dvd (h : HasOrder M x d) (he : M (smulInt e x)) : d ∣ e :=
  Int.natCast_dvd_natCast.mp ((h.iff e).mp he)

theorem unique (h : HasOrder M x d) (h' : HasOrder M x e) : d = e :=
  Nat.dvd_antisymm (h.dvd h'.multiple) (h'.dvd h.multiple)

theorem one_iff (hM : IsIntSubgroup M) : HasOrder M x 1 ↔ M x := by
  constructor
  · intro h
    have hm := h.multiple
    rwa [show smulInt ((1 : Nat) : Int) x = x by funext i; simp [smulInt]] at hm
  · intro hx
    refine ⟨by decide, fun a => ⟨fun _ => ?_, fun _ => hM.smul_mem a hx⟩⟩
    simp

theorem gt_one (h : HasOrder M x d) (hM : IsIntSubgroup M) (hx : ¬ M x) : 1 < d := by
  have hd : d ≠ 1 := fun hd => hx ((one_iff hM).mp (hd ▸ h))
  have := h.pos
  omega

/-- Every torsion class has an order. -/
theorem exists_of_multiple (hM : IsIntSubgroup M) (he : 0 < e)
    (hx : M (smulInt e x)) : ∃ d, HasOrder M x d := by
  obtain ⟨d, ⟨hd, hdx⟩, hmin⟩ :=
    exists_min_nat (fun k : Nat => 0 < k ∧ M (smulInt k x)) ⟨e, he, hx⟩
  have hmul {a : Int} (ha : (d : Int) ∣ a) : M (smulInt a x) := by
    obtain ⟨c, rfl⟩ := ha
    rw [show smulInt ((d : Int) * c) x = smulInt c (smulInt d x) by
      funext i; simp only [smulInt]; rw [Int.mul_comm (d : Int), Int.mul_assoc]]
    exact hM.smul_mem c hdx
  refine ⟨d, hd, fun a => ⟨?_, fun ha => hmul ha⟩⟩
  intro ha
  have h₀ := Int.emod_nonneg a (show (d : Int) ≠ 0 by omega)
  have h₁ := Int.emod_lt_of_pos a (show 0 < (d : Int) by omega)
  apply Int.dvd_of_emod_eq_zero
  apply Classical.byContradiction
  intro hn
  apply hmin (a % d).toNat ((Int.toNat_lt h₀).mpr h₁)
  refine ⟨by omega, ?_⟩
  rw [Int.toNat_of_nonneg h₀, Int.emod_def, show smulInt (a - d * (a / d)) x =
      subInt (smulInt a x) (smulInt (d * (a / d)) x) by
    funext i; simp [smulInt, subInt, Int.sub_mul]]
  exact hM.sub_mem ha (hmul (Int.dvd_mul_right _ _))

/-- If the order factors as e · d, multiplying the generator by e leaves order d. -/
theorem scale (h : HasOrder M x (e * d)) : HasOrder M (smulInt e x) d := by
  have hp := Nat.pos_of_mul_pos_left h.pos
  have hq := Nat.pos_of_mul_pos_right h.pos
  refine ⟨by omega, fun a => ?_⟩
  rw [show smulInt a (smulInt e x) = smulInt (e * a) x by
    funext i; simp only [smulInt]; rw [Int.mul_comm (e : Int) a, Int.mul_assoc],
    h.iff, Int.natCast_mul]
  constructor
  · exact Int.dvd_of_mul_dvd_mul_left (by omega)
  · exact Int.mul_dvd_mul_left _

theorem congr (h : HasOrder M x d) (a b : Int) :
    M (subInt (smulInt a x) (smulInt b x)) ↔ (d : Int) ∣ a - b := by
  rw [show subInt (smulInt a x) (smulInt b x) = smulInt (a - b) x by
    funext i; simp [subInt, smulInt, Int.sub_mul]]
  exact h.iff _

/-- The residues 0 through d−1 give a transversal whenever x generates the image. -/
theorem indexEq (h : HasOrder M x d) (hL : IsIntSubgroup L) (hM : IsIntSubgroup M)
    (hx : L x) (hgen : ∀ {y}, L y → ∃ a : Int, M (subInt y (smulInt a x))) :
    IndexEq L M d := by
  let f := fun a : Nat => smulInt (a : Int) x
  refine ⟨(List.range d).map f, by simp, ?_, List.pairwise_map.mpr ?_, ?_⟩
  · intro z hz
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hz
    exact hL.smul_mem a hx
  · apply List.nodup_range.imp_of_mem
    intro i j hi hj hne he
    have hi' := List.mem_range.mp hi
    have hj' := List.mem_range.mp hj
    have hd := (h.congr i j).mp he
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
    exact hne (by omega)
  · intro z hz
    obtain ⟨a, ha⟩ := hgen hz
    have hd := h.pos
    have h₀ := Int.emod_nonneg a (show (d : Int) ≠ 0 by omega)
    have h₁ := Int.emod_lt_of_pos a (show 0 < (d : Int) by omega)
    refine ⟨f (a % d).toNat, List.mem_map.mpr ⟨_, List.mem_range.mpr
      ((Int.toNat_lt h₀).mpr h₁), rfl⟩, ?_⟩
    simp only [f, Int.toNat_of_nonneg h₀]
    rw [show subInt z (smulInt (a % d) x) =
        addInt (subInt z (smulInt a x)) (subInt (smulInt a x) (smulInt (a % d) x)) by
      funext i; simp only [addInt, subInt]; omega]
    apply hM.add_mem ha
    rw [h.congr, Int.emod_def, show a - (a - d * (a / d)) = d * (a / d) by omega]
    exact Int.dvd_mul_right _ _

end HasOrder

end FJ.Combinatorics.PartialHadamards
