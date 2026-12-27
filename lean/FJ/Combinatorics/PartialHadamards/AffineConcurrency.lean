import FJ.Combinatorics.PartialHadamards.AffineIncidence

/-!
# Concurrency and the normalized word

A negative real letter on a distinguished old line forces every old
distinguished line to pass through the same point. The scaled difference
then determines the letters on every line of the new class.
-/

namespace FJ.Combinatorics.PartialHadamards.Affine

open FJ.Lattices.LongShadows Paired

variable {m r ν : Nat} {e f : Parallel r ν} {S D : List (Parallel r ν)}
variable {T : Parallel r ν → Fin r} {i j P : Fin ν}
variable {z : IntVec ν × IntVec ν}

/-- The two integer coordinates of the normalized word centered at `P`.
The list includes the last class. -/
def candidate (D : List (Parallel r ν)) (P : Fin ν) : IntVec ν × IntVec ν :=
  (subInt (subInt (ones ν) (plane ν)) (unitInt P),
   subInt (subInt (smulInt 2 (coverage D (through P))) (plane ν)) (smulInt r (unitInt P)))

theorem candidate_inf (D : List (Parallel r ν)) (hP : P.val ≠ 0) (hi : i.val = 0) :
    (candidate D P).1 i = 1 ∧ (candidate D P).2 i = 0 := by
  have hn : i ≠ P := fun he => hP (he ▸ hi)
  simp [candidate, subInt, ones, plane, unitInt, smulInt, hi, hn, coverage_inf _ _ hi]

theorem candidate_finite (D : List (Parallel r ν)) (P : Fin ν) (hi : i.val ≠ 0) :
    (candidate D P).1 i = -(unitInt P i) ∧
    (candidate D P).2 i = 2 * coverage D (through P) i - 1 - r * unitInt P i := by
  simp [candidate, subInt, ones, plane, smulInt, hi]

theorem candidate_center (hd : 2 * D.length = r + 1) (hP : P.val ≠ 0) :
    (candidate D P).1 P = -1 ∧ (candidate D P).2 P = 0 := by
  obtain ⟨ha, hb⟩ := candidate_finite D P hP
  rw [ha, hb, coverage_at_center D hP]
  simp [unitInt]; omega

theorem candidate_off (D : List (Parallel r ν)) (hi : i.val ≠ 0) (hne : i ≠ P) :
    (candidate D P).1 i = 0 ∧ (candidate D P).2 i = 2 * coverage D (through P) i - 1 := by
  obtain ⟨ha, hb⟩ := candidate_finite D P hi
  rw [ha, hb]; simp [unitInt, hne]

theorem candidate_letter (h : Compatible D) (hd : 2 * D.length = r + 1) (hP : P.val ≠ 0) (i : Fin ν) :
    Letter ((candidate D P).1 i) ((candidate D P).2 i) := by
  by_cases hi : i.val = 0
  · exact Or.inl (candidate_inf D hP hi)
  by_cases hne : i = P
  · subst i; exact Or.inr (Or.inr (Or.inl (candidate_center hd hP)))
  have := candidate_off D hi hne
  have := coverage_bit h hP hne
  unfold Letter; omega

theorem candidate_scaled (D : List (Parallel r ν)) (P : Fin ν) (hi : i.val ≠ 0) :
    scaled r (candidate D P) i = 2 * coverage D (through P) i - 1 := by
  obtain ⟨ha, hb⟩ := candidate_finite D P hi
  rw [scaled, ha, hb]; grind

theorem candidate_inj (D : List (Parallel r ν)) {P Q : Fin ν}
    (h : candidate D P = candidate D Q) : P = Q := by
  have hh := congrFun (congrArg Prod.fst h) P
  by_cases hp : P = Q
  · exact hp
  · simp [candidate, subInt, unitInt, hp] at hh; omega

namespace LineTests

variable (H : LineTests m S e z)
include H

/-- All distinguished lines concur at one negative real letter, and the number
of old classes is forced to be `(r-1)/2`. -/
theorem concurrent (A : Params m r ν) (h : Compatible (e :: S)) (hk : S.length ≤ K r) :
    ∃ P : Fin ν, P.val ≠ 0 ∧ z.1 P = -1 ∧ S.length = K r ∧
      ∀ f ∈ S, Distinguished f z (f.idx P) := by
  obtain ⟨T, hT⟩ := H.select A
  obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil S (H.nonempty A)
  obtain ⟨P, hP, hneg⟩ := (hT f hf).negative H.letter
  have hP₀ := (f.mem_points.mp hP).1
  have hP' : scaled r z P = (r : Int) := by
    have hl := H.letter P
    have hb : z.2 P = 0 := by unfold Letter at hl; omega
    rw [scaled, hb, hneg]; grind
  have := A.split
  obtain ⟨j, hj, hj'⟩ := uncovered h (by omega) T (e.idx P)
  obtain ⟨hj₀, hej⟩ := e.mem_points.mp hj
  have he := H.scaled_diff A hk hT hP₀ hj₀ hej.symm
  rw [hP', hj'] at he
  have hpos := coverage_pos hf hP
  have hle := (coverage_bounds S T P).2
  have hsj := (H.letter j).scaled r
  change scaled r z j = -(r : Int) ∨ scaled r z j = 1 ∨ scaled r z j = r ∨ scaled r z j = -1 at hsj
  have ht : coverage S T P = S.length := by omega
  refine ⟨P, hP₀, hneg, by omega, ?_⟩
  intro g hg
  have hmem := (coverage_total_iff _ _ _).mp ht g hg
  rw [(g.mem_points.mp hmem).2]
  exact hT g hg

theorem scaled_shape (A : Params m r ν) (h : Compatible (e :: S)) (hk : S.length = K r)
    (hP : P.val ≠ 0) (hneg : z.1 P = -1) (hT : ∀ f ∈ S, Distinguished f z (f.idx P))
    (hi : i.val ≠ 0) : scaled r z i = 2 * coverage (e :: S) (through P) i - 1 := by
  have hd {j : Fin ν} := H.scaled_diff A (Nat.le_of_eq hk) (T := through P) (i := i) (j := j) hT
  rw [coverage_cons, e.inc_eq hi]
  unfold through
  by_cases he : e.idx i = e.idx P
  · rw [if_pos he]
    have hP' : scaled r z P = (r : Int) := by
      have hl := H.letter P
      have hb : z.2 P = 0 := by unfold Letter at hl; omega
      rw [scaled, hb, hneg]; grind
    have hh := hd hi hP he
    rw [coverage_at_center S hP, hP', hk] at hh
    have := A.split
    unfold through at hh
    omega
  rw [if_neg he]
  obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil S (H.nonempty A)
  obtain ⟨j, hj, hj', _⟩ := h.head_cross hf (e.idx i) (f.idx P)
  obtain ⟨hj₀, hej⟩ := e.mem_points.mp hj
  have hne : j ≠ P := fun hjp => he (hej.symm.trans (congrArg e.idx hjp))
  obtain ⟨hja, hjb⟩ := (hT f hf).other H.letter (f.mem_points.mpr ⟨hP, rfl⟩) hneg hj' hne
  have hsj : scaled r z j = 1 := by simp [scaled, hja, hjb]
  have hh := hd hi hj₀ hej.symm
  rw [coverage_off_center h.tail hP hne hf hj', hsj] at hh
  unfold through at hh
  omega

/-- Rigidity from the two line tests alone. -/
theorem rigid (A : Params m r ν) (h : Compatible (e :: S)) (hk : S.length ≤ K r) :
    S.length = K r ∧ ∃ P : Fin ν, P.val ≠ 0 ∧ z = candidate (e :: S) P := by
  obtain ⟨P, hP, hneg, hk', hT⟩ := H.concurrent A h hk
  have hd : 2 * (e :: S).length = r + 1 := by
    rw [List.length_cons]; have := A.split; omega
  have he : ∀ i, z.1 i = (candidate (e :: S) P).1 i ∧ z.2 i = (candidate (e :: S) P).2 i := by
    intro i
    by_cases hi : i.val = 0
    · obtain ⟨ha, hb⟩ := H.norm i hi
      obtain ⟨hc, hd⟩ := candidate_inf (e :: S) hP hi
      exact ⟨ha.trans hc.symm, hb.trans hd.symm⟩
    have hs := (H.scaled_shape A h hk' hP hneg hT hi).trans (candidate_scaled (e :: S) P hi).symm
    apply A.root.letter_eq A.hm (H.letter i) (candidate_letter h hd hP i)
    apply A.root.cancel_r
    have hsub := Int.dvd_sub (A.root.scaled_u (candidate (e :: S) P) i) (A.root.scaled_u z i)
    unfold scaled at hs
    rw [hs] at hsub
    change (m : Int) ∣ (r : Int) * (u r z i - u r (candidate (e :: S) P) i)
    rw [Int.mul_sub]
    rw [Int.neg_mul, Int.neg_mul, show ∀ a b c : Int, -a - c - (-b - c) = b - a by
      intro a b c; omega] at hsub
    exact hsub
  exact ⟨hk', P, hP, Prod.ext (funext fun i => (he i).1) (funext fun i => (he i).2)⟩

end LineTests
end FJ.Combinatorics.PartialHadamards.Affine
