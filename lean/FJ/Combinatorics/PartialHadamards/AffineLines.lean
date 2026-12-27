import FJ.Combinatorics.PartialHadamards.AffineArithmetic

/-!
# The distinguished line in each old class

Only two local tests on a balanced word are needed for rigidity. The
second projection has prescribed line sums in the old classes, and the
first projection satisfies a difference identity along each new line.
These tests make sense independently of the intermediate submodule.
-/

namespace FJ.Combinatorics.PartialHadamards.Affine

open FJ.Lattices.LongShadows Paired

variable {m r ν : Nat} {e f : Parallel r ν} {S : List (Parallel r ν)}
variable {z : IntVec ν × IntVec ν} {i j : Fin ν} {t : Fin r}

structure LineTests (m : Nat) (S : List (Parallel r ν)) (e : Parallel r ν)
    (z : IntVec ν × IntVec ν) : Prop where
  letter : ∀ i, Letter (z.1 i) (z.2 i)
  norm : ∀ i, i.val = 0 → z.1 i = 1 ∧ z.2 i = 0
  sumA : sumFinInt z.1 = 0
  sumB : sumFinInt z.2 = 0
  old : ∀ f ∈ S, ∀ t, (m : Int) ∣ f.lineSum t (v r z) - r
  new : ∀ i j, i.val ≠ 0 → j.val ≠ 0 → e.idx i = e.idx j →
    (m : Int) ∣ (r : Int) * (u r z i - u r z j) -
      sumListInt (S.map fun f => f.lineSum (f.idx i) (u r z) - f.lineSum (f.idx j) (u r z))

/-- The sums of both coordinates are determined by one exceptional line. -/
structure Distinguished (f : Parallel r ν) (z : IntVec ν × IntVec ν) (t : Fin r) : Prop where
  A : ∀ s, f.lineSum s z.1 = if s = t then -1 else 0
  B : ∀ s, f.lineSum s z.2 = if s = t then (r : Int) - 1 else -1

namespace LineTests

theorem of_word (A : Params m r ν) (h : Compatible (e :: S)) {U : ModCode m ν}
    (h₁ : full m S ≤ U) (h₂ : U ≤ full m (e :: S)) (hz : Word r U z) : LineTests m S e z := by
  refine ⟨hz.letter, hz.norm, hz.sumA, hz.sumB, ?_, ?_⟩
  · intro f hf t
    have hv := (A.full_perp_iff S).mp (ModCode.perp_antitone h₁ hz.memV)
    have h₀ : v r z A.inf = 1 := by
      obtain ⟨ha, hb⟩ := hz.norm A.inf rfl
      simp [v, subInt, smulInt, ha, hb]
    have := hv.2 f hf t
    rwa [h₀, Int.mul_one] at this
  · exact fun _ _ hi hj hij => projection_diff h (h₂ hz.memU) hi hj hij

variable (H : LineTests m S e z)
include H

theorem totalA (A : Params m r ν) (f : Parallel r ν) :
    sumFinInt (fun t => f.lineSum t z.1) = -1 := by
  rw [f.sum_lines, A.dot_plane, H.sumA, (H.norm A.inf rfl).1]
  rfl

theorem old_types (A : Params m r ν) (hf : f ∈ S) (t : Fin r) :
    (f.lineSum t z.1 = r ∧ f.lineSum t z.2 = 0) ∨
    (f.lineSum t z.1 = 0 ∧ f.lineSum t z.2 = -1) ∨
    (f.lineSum t z.1 = -1 ∧ f.lineSum t z.2 = (r : Int) - 1) := by
  have bound : ∀ x : IntVec ν, (∀ i, x i = 1 ∨ x i = -1) →
      -(r : Int) ≤ f.lineSum t x ∧ f.lineSum t x ≤ r := by
    intro x hx
    have h₁ := sum_mono (f.points t) (f := fun _ => -1) (g := x)
      (fun i _ => by have := hx i; omega)
    have h₂ := sum_mono (f.points t) (f := x) (g := fun _ => 1)
      (fun i _ => by have := hx i; omega)
    rw [sum_const, f.points_length, Int.mul_neg_one] at h₁
    rw [sum_const, f.points_length, Int.mul_one] at h₂
    exact ⟨h₁, h₂⟩
  have ha := bound (addInt z.1 z.2) (fun i => (H.letter i).signs.1)
  have hb := bound (subInt z.1 z.2) (fun i => (H.letter i).signs.2)
  rw [f.lineSum_add] at ha
  rw [f.lineSum_sub] at hb
  have h := H.old f hf t
  have he := even_sum_sub_length (f.points t) (v r z) (fun i _ => (H.letter i).v_odd A.odd)
  rw [f.points_length] at he
  change 2 ∣ f.lineSum t (v r z) - r at he
  rw [v, f.lineSum_sub, f.lineSum_smul] at h he
  exact A.line_types ha hb h he

theorem distinguished (A : Params m r ν) (hf : f ∈ S) : ∃ t, Distinguished f z t := by
  have ht := H.totalA A f
  have hr : (3 : Int) ≤ r := by have := A.hr; omega
  have hn : ∀ s, f.lineSum s z.1 ≤ 0 := by
    intro s
    apply Int.le_of_not_gt
    intro hp
    have he : f.lineSum s z.1 = r := by have := H.old_types A hf s; omega
    let F : Fin r → Int := fun t => (if t = s then (r : Int) + 1 else 0) - 1
    have hle : sumFinInt F ≤ sumFinInt (fun t => f.lineSum t z.1) := by
      apply sum_mono
      intro t _
      unfold F
      by_cases h : t = s
      · rw [if_pos h, h]; omega
      · rw [if_neg h]; have := H.old_types A hf t; omega
    unfold F at hle
    rw [sumFinInt_sub, sumFinInt_single s (fun _ => (r : Int) + 1),
      show sumFinInt (fun _ : Fin r => 1) = r from sum_ones r] at hle
    omega
  have hex : ∃ t, f.lineSum t z.1 = -1 := by
    apply Classical.byContradiction
    intro h
    have h₀ : sumFinInt (fun t => f.lineSum t z.1) = 0 := by
      apply sumFinInt_zero
      intro s
      have hh := H.old_types A hf s
      have := hn s
      have h' : f.lineSum s z.1 ≠ -1 := fun he => h ⟨s, he⟩
      omega
    omega
  obtain ⟨t, hneg⟩ := hex
  have he : ∀ s, f.lineSum s z.1 = if s = t then -1 else 0 := by
    intro s
    have hle : ∀ j ∈ List.finRange r, f.lineSum j z.1 ≤ if j = t then -1 else 0 := by
      intro j _
      split
      · rename_i h; rw [h, hneg]; exact Int.le_refl _
      · exact hn j
    have htot : sumFinInt (fun j => f.lineSum j z.1) = sumFinInt (fun j => if j = t then -1 else 0) := by
      rw [ht, sumFinInt_single t (fun _ => -1)]
    exact sum_equal_forces hle htot s (List.mem_finRange s)
  refine ⟨t, he, ?_⟩
  intro s
  have hh := H.old_types A hf s
  have := he s
  split <;> split at this <;> omega

/-- Choose all distinguished lines at once. Values off the list are irrelevant. -/
theorem select (A : Params m r ν) :
    ∃ T : Parallel r ν → Fin r, ∀ f ∈ S, Distinguished f z (T f) := by
  have hex : ∀ f : Parallel r ν, ∃ t, f ∈ S → Distinguished f z t := by
    intro f
    by_cases hf : f ∈ S
    · obtain ⟨t, ht⟩ := H.distinguished A hf
      exact ⟨t, fun _ => ht⟩
    · exact ⟨⟨0, by have := A.hr; omega⟩, fun h => False.elim (hf h)⟩
  exact ⟨fun f => Classical.choose (hex f), fun f => Classical.choose_spec (hex f)⟩

end LineTests

namespace Distinguished

variable (D : Distinguished f z t)
include D

theorem sum_u (hi : i.val ≠ 0) :
    f.lineSum (f.idx i) (u r z) = -(r : Int) + ((r : Int)*r - 1) * f.inc t i := by
  rw [u, f.lineSum_add, f.lineSum_smul, D.A, D.B, f.inc_eq hi]
  split <;> grind

theorem letters (hl : ∀ j, Letter (z.1 j) (z.2 j)) (hi : i ∈ f.points t) :
    (z.1 i = -1 ∧ z.2 i = 0) ∨ (z.1 i = 0 ∧ z.2 i = 1) := by
  have hb : ∀ j ∈ f.points t, z.2 j - z.1 j ≤ 1 := by
    intro j _
    have := (hl j).signs.2
    omega
  have ht : sumListInt ((f.points t).map fun j => z.2 j - z.1 j) =
      sumListInt ((f.points t).map fun _ => 1) := by
    rw [sumListInt_map_sub, sum_const, f.points_length]
    change f.lineSum t z.2 - f.lineSum t z.1 = _
    rw [D.A, D.B, if_pos rfl, if_pos rfl]; omega
  have he := sum_equal_forces hb ht i hi
  have := hl i
  unfold Letter at this
  omega

theorem negative (hl : ∀ j, Letter (z.1 j) (z.2 j)) : ∃ i ∈ f.points t, z.1 i = -1 := by
  apply Classical.byContradiction
  intro hn
  have hs : f.lineSum t z.1 = -1 := by rw [D.A, if_pos rfl]
  have h₀ : ∀ i ∈ f.points t, z.1 i ≠ -1 := fun i hi h => hn ⟨i, hi, h⟩
  have he : f.lineSum t z.1 = 0 := by
    apply sumListInt_map_zero
    intro i hi
    have := h₀ i hi
    have := D.letters hl hi
    omega
  omega

theorem other (hl : ∀ j, Letter (z.1 j) (z.2 j)) (hi : i ∈ f.points t) (hneg : z.1 i = -1)
    (hj : j ∈ f.points t) (hne : j ≠ i) : z.1 j = 0 ∧ z.2 j = 1 := by
  have hb : ∀ k ∈ f.points t, z.1 k ≤ if k = i then -1 else 0 := by
    intro k hk
    have := D.letters hl hk
    split
    · rename_i he; rw [he, hneg]; exact Int.le_refl _
    · omega
  have ht : sumListInt ((f.points t).map z.1) =
      sumListInt ((f.points t).map fun k => if k = i then -1 else 0) := by
    rw [sumListInt_map_single _ (f.points_nodup t) i (fun _ => -1), if_pos hi]
    change f.lineSum t z.1 = _
    rw [D.A, if_pos rfl]
  have he := sum_equal_forces hb ht j hj
  rw [if_neg hne] at he
  exact (D.letters hl hj).resolve_left (fun h => by omega)

end Distinguished
end FJ.Combinatorics.PartialHadamards.Affine
