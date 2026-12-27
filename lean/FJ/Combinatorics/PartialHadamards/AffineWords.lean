import FJ.Combinatorics.PartialHadamards.AffineConcurrency
import FJ.Combinatorics.PartialHadamards.Paired

/-!
# Membership of normalized words

The canonical word at a finite point is balanced and its second projection
annihilates the entire enlarged span. Its first projection belongs to an
intermediate submodule exactly when the new line through that point has
entered the submodule. Consequently all these words persist under growth.
-/

namespace FJ.Combinatorics.PartialHadamards.Affine

open FJ.Lattices.LongShadows Paired Classical

variable {m r ν : Nat} {e f : Parallel r ν} {S D : List (Parallel r ν)}
variable {T : Parallel r ν → Fin r} {i j P : Fin ν}
variable {z : IntVec ν × IntVec ν} {U V W : ModCode m ν}

theorem coverage_sum (D : List (Parallel r ν)) (T : Parallel r ν → Fin r) :
    sumFinInt (coverage D T) = (D.length : Int) * r := by
  rw [← dotI_ones_right]
  unfold coverage
  rw [sum_list_dot D (fun f => f.inc (T f)) (ones ν)]
  simp only [dotI_ones_right, Parallel.sum_inc, sum_const]

theorem coverage_on_class (h : Compatible D) (hf : f ∈ D) (T : Parallel r ν → Fin r) (t : Fin r) :
    f.lineSum t (coverage D T) =
      (D.length : Int) + ((r : Int) * (if t = T f then 1 else 0) - 1) := by
  rw [f.lineSum_dot]
  unfold coverage
  rw [sum_list_dot D (fun g => g.inc (T g)) (f.inc t)]
  have he : ∀ g ∈ D, dotI (g.inc (T g)) (f.inc t) =
      1 + (if g = f then (r : Int) * (if t = T f then 1 else 0) - 1 else 0) := by
    intro g hg
    rw [← f.lineSum_dot]
    by_cases hgf : g = f
    · subst g; rw [if_pos rfl, f.lineSum_inc]; omega
    · rw [if_neg hgf, (h.cross f hf g hg (Ne.symm hgf)).lineSum]; rfl
  rw [sumListInt_map_congr D he, sumListInt_map_add, sum_const, Int.mul_one,
    sumListInt_map_single D h.nodup f (fun _ => (r : Int) * (if t = T f then 1 else 0) - 1), if_pos hf]

/-- Sum of the centered line indicators through `P`. -/
def centeredSum (D : List (Parallel r ν)) (P : Fin ν) : IntVec ν :=
  fun i => sumListInt (D.map fun f => f.ell (f.idx P) i)

theorem centeredSum_full (m : Nat) (D : List (Parallel r ν)) (P : Fin ν) :
    centeredSum D P ∈ full m D := by
  induction D with
  | nil => exact (full m []).zero_mem
  | cons f D ih =>
    exact (full m (f :: D)).add_mem (ell_mem_full List.mem_cons_self m (f.idx P))
      (full_le_cons m f D ih)

theorem centeredSum_eq (D : List (Parallel r ν)) (P i : Fin ν) :
    centeredSum D P i = coverage D (through P) i + (D.length : Int) * (r * plane ν i) := by
  simp only [centeredSum, Parallel.ell, addInt, smulInt, sumListInt_map_add, sum_const]
  rfl

theorem candidate_lineA (f : Parallel r ν) (D : List (Parallel r ν)) (P : Fin ν) (t : Fin r) :
    f.lineSum t (candidate D P).1 = -f.inc t P := by
  rw [candidate, f.lineSum_sub, f.lineSum_sub, f.lineSum_ones, f.lineSum_plane, f.lineSum_unit]
  omega

theorem candidate_lineB (h : Compatible D) (hd : 2 * D.length = r + 1)
    (hf : f ∈ D) (hP : P.val ≠ 0) (t : Fin r) :
    f.lineSum t (candidate D P).2 = (r : Int) * f.inc t P - 1 := by
  rw [candidate, f.lineSum_sub, f.lineSum_smul, f.lineSum_unit, f.lineSum_sub, f.lineSum_smul,
    f.lineSum_plane, coverage_on_class h hf, f.inc_eq hP]
  unfold through
  simp only [eq_comm (a := t) (b := f.idx P)]
  omega

namespace Params

variable (A : Params m r ν)
include A

theorem candidate_A (D : List (Parallel r ν)) (P : Fin ν) :
    (candidate D P).1 = subInt (unitInt A.inf) (unitInt P) := by
  funext i
  simp only [candidate, A.plane_eq, subInt]
  omega

theorem candidate_sumA (D : List (Parallel r ν)) (P : Fin ν) :
    sumFinInt (candidate D P).1 = 0 := by
  rw [A.candidate_A]
  unfold subInt
  rw [sumFinInt_sub, sum_unit, sum_unit]; rfl

theorem candidate_sumB (hd : 2 * D.length = r + 1) (P : Fin ν) :
    sumFinInt (candidate D P).2 = 0 := by
  rw [candidate]
  unfold subInt smulInt
  rw [sumFinInt_sub, sumFinInt_sub, sumFinInt_mul_left, sumFinInt_mul_left,
    coverage_sum, A.sum_plane, sum_unit]
  have h : 2 * (D.length : Int) = r + 1 := by omega
  grind

theorem candidate_perp (h : Compatible D) (hd : 2 * D.length = r + 1) (hP : P.val ≠ 0) :
    v r (candidate D P) ∈ (full m D).perp := by
  apply (A.full_perp_iff D).mpr
  constructor
  · unfold v subInt smulInt
    rw [sumFinInt_sub, sumFinInt_mul_left, A.candidate_sumA, A.candidate_sumB hd,
      Int.mul_zero, Int.sub_zero]
    exact Int.dvd_zero _
  intro f hf t
  obtain ⟨ha, hb⟩ := candidate_inf D hP (i := A.inf) rfl
  have hv : v r (candidate D P) A.inf = 1 := by simp [v, subInt, smulInt, ha, hb]
  rw [hv, v, f.lineSum_sub, f.lineSum_smul, candidate_lineA, candidate_lineB h hd hf hP]
  have hs := Int.dvd_mul_of_dvd_left (c := -f.inc t P) A.root.sq
  rwa [show -f.inc t P - r * ((r : Int) * f.inc t P - 1) - r * 1 =
    ((r : Int)*r+1) * -f.inc t P by grind]

theorem candidate_projection (hd : 2 * D.length = r + 1) (P i : Fin ν) :
    (m : Int) ∣ u r (candidate D P) i - (1 + 2 * (r : Int) * centeredSum D P i) := by
  rw [centeredSum_eq]
  simp only [candidate, u, addInt, subInt, smulInt, ones]
  have he : 2 * (D.length : Int) = r + 1 := by omega
  have hdvd := Int.dvd_mul_of_dvd_left
    (c := -(2 * (D.length : Int) * plane ν i + unitInt P i)) A.root.sq
  rwa [show 1 - plane ν i - unitInt P i + r * (2 * coverage D (through P) i - plane ν i - r * unitInt P i) -
      (1 + 2 * r * (coverage D (through P) i + D.length * (r * plane ν i))) =
      ((r : Int) * r + 1) * -(2 * (D.length : Int) * plane ν i + unitInt P i) by grind]

theorem candidate_mem_iff (hd : 2 * (e :: S).length = r + 1) (P : Fin ν) (hU : full m S ≤ U) :
    u r (candidate (e :: S) P) ∈ U ↔ e.ell (e.idx P) ∈ U := by
  let a := addInt (ones ν) (smulInt (2*(r : Int)) (centeredSum S P))
  let b := smulInt (2*(r : Int)) (e.ell (e.idx P))
  have ha : a ∈ U := U.add_mem (hU (ones_mem_full _ _)) (U.smul_mem _ (hU (centeredSum_full m S P)))
  have he : ∀ i, (m : Int) ∣ u r (candidate (e :: S) P) i - addInt a b i := by
    intro i
    have hs : centeredSum (e :: S) P i = e.ell (e.idx P) i + centeredSum S P i := rfl
    have hp := A.candidate_projection hd P i
    rw [hs] at hp
    rwa [show addInt a b i = 1 + 2 * (r : Int) * (e.ell (e.idx P) i + centeredSum S P i) by
      unfold a b addInt smulInt ones; grind]
  rw [U.mem_iff_of_dvd_sub he]
  constructor
  · intro hx
    have hb := U.sub_mem hx ha
    rw [show subInt (addInt a b) a = b by funext i; simp only [addInt, subInt]; omega] at hb
    exact A.mem_of_smul_two_r hb
  · intro h
    exact U.add_mem ha (U.smul_mem _ h)

/-- Exact word dictionary for every intermediate submodule. -/
theorem word_iff (h : Compatible (e :: S)) (hk : S.length ≤ K r)
    (h₁ : full m S ≤ U) (h₂ : U ≤ full m (e :: S)) :
    Word r U z ↔ S.length = K r ∧
      ∃ P : Fin ν, P.val ≠ 0 ∧ e.ell (e.idx P) ∈ U ∧ z = candidate (e :: S) P := by
  constructor
  · intro hz
    obtain ⟨hk', P, hP, rfl⟩ := (LineTests.of_word A h h₁ h₂ hz).rigid A h hk
    have hd : 2 * (e :: S).length = r + 1 := by rw [List.length_cons]; have := A.split; omega
    exact ⟨hk', P, hP, (A.candidate_mem_iff hd P h₁).mp hz.memU, rfl⟩
  · rintro ⟨hk', P, hP, hell, rfl⟩
    have hd : 2 * (e :: S).length = r + 1 := by rw [List.length_cons]; have := A.split; omega
    exact ⟨candidate_letter h hd hP, fun _ hi => candidate_inf _ hP hi, A.candidate_sumA _ _,
      A.candidate_sumB hd _, (A.candidate_mem_iff hd P h₁).mpr hell,
      ModCode.perp_antitone h₂ (A.candidate_perp h hd hP)⟩

theorem partial_word_iff (h : Compatible (e :: S)) (hk : S.length ≤ K r) (hW : W ≤ e.code m) :
    Word r ((full m S).add W) z ↔ S.length = K r ∧
      ∃ P : Fin ν, P.val ≠ 0 ∧ e.ell (e.idx P) ∈ W ∧ z = candidate (e :: S) P := by
  have ht : (full m S).add W ≤ full m (e :: S) := by
    rw [full_cons]; exact ModCode.add_le ((full m S).le_add_left _)
      (ModCode.le_trans hW ((full m S).le_add_right _))
  rw [A.word_iff h hk ((full m S).le_add_left W) ht]
  simp only [A.partial_mem_iff h hW (e.ell_mem m _)]

theorem words_mono (h : Compatible (e :: S)) (hk : S.length ≤ K r)
    (h₁ : full m S ≤ U) (huv : U ≤ V) (h₂ : V ≤ full m (e :: S)) (hz : Word r U z) : Word r V z := by
  obtain ⟨hk', P, hP, hell, rfl⟩ := (A.word_iff h hk h₁ (ModCode.le_trans huv h₂)).mp hz
  exact (A.word_iff h hk (ModCode.le_trans h₁ huv) h₂).mpr ⟨hk', P, hP, huv hell, rfl⟩

end Params
end FJ.Combinatorics.PartialHadamards.Affine
