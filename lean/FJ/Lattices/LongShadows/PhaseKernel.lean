import FJ.Lattices.LongShadows.PhaseAverage
import FJ.Lattices.LongShadows.PhaseCube

/-!
# Nonvanishing of the twisted cube sum

The signed kernel is supported on pairs with difference in the
relation subgroup. An extension of the twisting character evaluates
the cube to a nonzero product, so the kernel cannot sum to zero.
-/
namespace FJ.Lattices.LongShadows.Phase

open Classical IntLattice

variable {m : Nat} {H : IntVec m → Prop} {s : IntVec m → Int}

structure SignOn (H : IntVec m → Prop) (s : IntVec m → Int) : Prop where
  group : IsIntSubgroup H
  pm : ∀ x, s x = 1 ∨ s x = -1
  add : ∀ ⦃x y⦄, H x → H y → s (addInt x y) = s x * s y

def phaseOf (s : IntVec m → Int) (x : IntVec m) := if s x = 1 then (0 : Circle) else Circle.half

theorem SignOn.phase (hs : SignOn H s) : AddOn H (phaseOf s) := by
  intro x y hx hy
  unfold phaseOf
  rw [hs.add hx hy]
  rcases hs.pm x with ex | ex <;> rcases hs.pm y with ey | ey <;> simp [ex, ey]

theorem SignOn.value_zero (hs : SignOn H s) : s (zeroInt m) = 1 := by
  have he := hs.phase.zero hs.group
  unfold phaseOf at he
  split at he
  · assumption
  · exact False.elim (Circle.half_ne_zero he)

theorem SignOn.reverse (hs : SignOn H s) (x y : IntVec m) (h : H (subInt x y)) :
    H (subInt y x) ∧ s (subInt y x) = s (subInt x y) := by
  have hr : H (subInt y x) := by
    rw [show subInt y x = negInt (subInt x y) by funext i; simp only [subInt, negInt]; omega]
    exact hs.group.neg_mem h
  have ht := hs.add hr h
  rw [show addInt (subInt y x) (subInt x y) = zeroInt m by
    funext i; simp only [addInt, subInt, zeroInt]; omega, hs.value_zero] at ht
  exact ⟨hr, by rcases hs.pm (subInt x y) with h1 | h1 <;> rw [h1] at ht ⊢ <;> omega⟩

private noncomputable def coefficient (H : IntVec m → Prop) (s : IntVec m → Int)
    (J x y : Fin m → Bool) : Int :=
  if H (subInt (bitVec x) (bitVec y)) then
    bitSign J x * bitSign J y * s (subInt (bitVec x) (bitVec y))
  else 0

private theorem coeff_symm (hs : SignOn H s) (J x y : Fin m → Bool) :
    coefficient H s J x y = coefficient H s J y x := by
  unfold coefficient
  by_cases h : H (subInt (bitVec x) (bitVec y))
  · obtain ⟨he, ht⟩ := hs.reverse _ _ h
    rw [if_pos h, if_pos he, ht, Int.mul_comm (bitSign J x)]
  · have hn : ¬ H (subInt (bitVec y) (bitVec x)) := fun hy => h (hs.reverse _ _ hy).1
    rw [if_neg h, if_neg hn]

private theorem coeff_diag (hs : SignOn H s) (J x : Fin m → Bool) :
    coefficient H s J x x = 1 := by
  unfold coefficient
  rw [show subInt (bitVec x) (bitVec x) = zeroInt m by funext i; simp [subInt, zeroInt],
    if_pos hs.group.zero_mem, hs.value_zero]
  rcases bit_pm J x with he | he <;> rw [he] <;> decide

private theorem coeff_mult (hs : SignOn H s) (J x y z : Fin m → Bool)
    (h : H (subInt (bitVec x) (bitVec y))) :
    coefficient H s J x z = coefficient H s J x y * coefficient H s J y z := by
  have he : subInt (bitVec x) (bitVec z) =
      addInt (subInt (bitVec x) (bitVec y)) (subInt (bitVec y) (bitVec z)) := by
    funext i; simp only [subInt, addInt]; omega
  unfold coefficient
  rw [he, if_pos h]
  by_cases hy : H (subInt (bitVec y) (bitVec z))
  · rw [if_pos hy, if_pos (hs.group.add_mem h hy), hs.add h hy]
    rcases bit_pm J y with e | e <;> rw [e] <;> grind
  · have hn : ¬ H (addInt (subInt (bitVec x) (bitVec y)) (subInt (bitVec y) (bitVec z))) := by
      intro hx
      have := hs.group.sub_mem hx h
      rw [show subInt (addInt (subInt (bitVec x) (bitVec y)) (subInt (bitVec y) (bitVec z)))
          (subInt (bitVec x) (bitVec y)) = subInt (bitVec y) (bitVec z) by
        funext i; simp only [subInt, addInt]; omega] at this
      exact hy this
    rw [if_neg hy, if_neg hn, Int.mul_zero]

private theorem coeff_negative (hs : SignOn H s) (J x y : Fin m → Bool)
    (hn : coefficient H s J x y < 0) :
    H (subInt (bitVec x) (bitVec y)) ∧ coefficient H s J x y = -1 := by
  unfold coefficient at hn ⊢
  split at hn
  · rename_i h
    refine ⟨h, ?_⟩
    rw [if_pos h]
    rcases bit_pm J x with e | e <;> rcases bit_pm J y with d | d <;>
      rcases hs.pm (subInt (bitVec x) (bitVec y)) with c | c <;>
      rw [e,d,c] at hn ⊢ <;> omega
  · omega

private theorem signed_cancel {N : Nat} (F : RootField N) (a : F.Carrier)
    (x y c : Int) (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1)
    (hc : c = 1 ∨ c = -1) (he : x*y*c = -1) :
    F.add (signed F x (if c = 1 then a else F.neg a)) (signed F y a) = F.zero := by
  have hr := (F.add_comm (F.neg a) a).trans (F.add_neg a)
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    rcases hc with rfl | rfl <;> first | (exfalso; omega) | simp [signed, neg_neg, F.add_neg, hr]

/-- Every compatible rational character gives a nonzero coefficient at its support. -/
theorem cube_sum_ne_zero (hs : SignOn H s) (p : IntVec m → Circle) (hp : Additive p)
    (ep : ∀ x, H x → p x = phaseOf s x)
    (J : Fin m → Bool) (hJ : ∀ i, J i = true ↔ p (unitInt i) ≠ 0) :
    sumListInt ((allBools m).map fun x => sumListInt ((allBools m).map fun y =>
      if H (subInt (bitVec x) (bitVec y)) then
        bitSign J x * bitSign J y * s (subInt (bitVec x) (bitVec y))
      else 0)) ≠ 0 := by
  obtain ⟨_, F, g, hg, hadd, hker, hhalf⟩ := exists_root_eval p hp
  let v (x : Fin m → Bool) := signed F (bitSign J x) (g (bitVec x))
  have hne := cube_nonzero F J g hg hadd (fun i => (hJ i).trans (not_congr (hker _).symm))
  have cancel (x y) (hn : coefficient H s J x y < 0) :
      (∀ z, coefficient H s J x z = -coefficient H s J y z) ∧ F.add (v x) (v y) = F.zero := by
    obtain ⟨hh, he⟩ := coeff_negative hs J x y hn
    refine ⟨fun z => ?_, ?_⟩
    · rw [coeff_mult hs J x y z hh, he, Int.neg_one_mul]
    · let d := subInt (bitVec x) (bitVec y)
      have hd : p d = phaseOf s d := ep _ hh
      have hx : g (bitVec x) = if s d = 1 then g (bitVec y) else F.neg (g (bitVec y)) := by
        have hxy : addInt d (bitVec y) = bitVec x := by
          funext i; simp [d, addInt, subInt]
        rw [← hxy, hadd]
        unfold phaseOf at hd
        by_cases hc : s d = 1
        · rw [if_pos hc] at hd ⊢
          rw [(hker _).mpr hd, F.one_mul]
        · rw [if_neg hc] at hd ⊢
          rw [hhalf _ hd, F.neg_mul, F.one_mul]
      unfold coefficient at he
      rw [if_pos hh] at he
      unfold v
      rw [hx]
      exact signed_cancel F _ _ _ _ (bit_pm J x) (bit_pm J y) (hs.pm d) he
  exact fun h => hne ((signed_square F (coefficient H s J) v (coeff_symm hs J)
    (fun x => by rw [coeff_diag hs]; decide) cancel (allBools m)).2 h)

end FJ.Lattices.LongShadows.Phase
