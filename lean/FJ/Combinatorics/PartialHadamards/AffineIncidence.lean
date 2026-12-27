import FJ.Combinatorics.PartialHadamards.AffineLines

/-!
# Incidence counts and the scaled difference

Each old distinguished line meets a given new line exactly once.
Along that line the change in the scaled letter is twice the change in
the number of incident distinguished lines.
-/

namespace FJ.Combinatorics.PartialHadamards.Affine

open FJ.Lattices.LongShadows Paired Classical

variable {m r ν : Nat} {e f : Parallel r ν} {S : List (Parallel r ν)}
variable {T : Parallel r ν → Fin r} {i j P : Fin ν}
variable {z : IntVec ν × IntVec ν}

/-- The number of selected lines through each point. -/
def coverage (S : List (Parallel r ν)) (T : Parallel r ν → Fin r) : IntVec ν :=
  fun i => sumListInt (S.map fun f => f.inc (T f) i)

def through (P : Fin ν) : Parallel r ν → Fin r := fun f => f.idx P

theorem coverage_cons (e : Parallel r ν) (S : List (Parallel r ν)) (T : Parallel r ν → Fin r)
    (i : Fin ν) : coverage (e :: S) T i = e.inc (T e) i + coverage S T i := rfl

theorem coverage_inf (S : List (Parallel r ν)) (T : Parallel r ν → Fin r)
    (hi : i.val = 0) : coverage S T i = 0 := by
  apply sumListInt_map_zero
  intro f _
  simp [Parallel.inc, hi]

theorem coverage_bounds (S : List (Parallel r ν)) (T : Parallel r ν → Fin r) (i : Fin ν) :
    0 ≤ coverage S T i ∧ coverage S T i ≤ S.length := by
  constructor
  · apply sum_nonneg
    intro f _; unfold Parallel.inc; split <;> omega
  · have h := sum_mono S (f := fun f => f.inc (T f) i) (g := fun _ => 1)
      (fun f _ => by unfold Parallel.inc; split <;> omega)
    rw [sum_const, Int.mul_one] at h
    exact h

theorem coverage_total_iff (S : List (Parallel r ν)) (T : Parallel r ν → Fin r) (i : Fin ν) :
    coverage S T i = S.length ↔ ∀ f ∈ S, i ∈ f.points (T f) := by
  constructor
  · intro h f hf
    have he : coverage S T i = sumListInt (S.map fun _ => 1) := by rw [h, sum_const, Int.mul_one]
    have h₁ := sum_equal_forces (l := S) (f := fun f => f.inc (T f) i) (g := fun _ => 1)
      (fun f _ => by unfold Parallel.inc; split <;> omega) he f hf
    apply Classical.byContradiction
    intro hn
    rw [f.inc_of_not_mem hn] at h₁
    contradiction
  · intro h
    rw [coverage, sumListInt_map_congr S (g := fun _ => 1) (fun f hf => f.inc_of_mem (h f hf)),
      sum_const, Int.mul_one]

theorem coverage_pos (hf : f ∈ S) (hi : i ∈ f.points (T f)) : 0 < coverage S T i := by
  have h := (coverage_bounds S T i).1
  apply Int.lt_of_not_ge
  intro hle
  have he : coverage S T i = 0 := by omega
  have h₀ := sum_zero_forces (l := S) (f := fun g => g.inc (T g) i)
    (fun g _ => by unfold Parallel.inc; split <;> omega) he f hf
  rw [f.inc_of_mem hi] at h₀
  contradiction

theorem coverage_line (h : Compatible (e :: S)) (T : Parallel r ν → Fin r) (t : Fin r) :
    e.lineSum t (coverage S T) = S.length := by
  unfold coverage
  rw [e.lineSum_dot, sum_list_dot S (fun f => f.inc (T f)) (e.inc t)]
  rw [sumListInt_map_congr S (g := fun _ => 1) (fun f hf => by
    rw [← e.lineSum_dot, (h.head_cross hf).lineSum]), sum_const, Int.mul_one]

theorem uncovered (h : Compatible (e :: S)) (hk : S.length < r)
    (T : Parallel r ν → Fin r) (t : Fin r) :
    ∃ i ∈ e.points t, coverage S T i = 0 := by
  apply Classical.byContradiction
  intro hn
  have hle : ∀ i ∈ e.points t, 1 ≤ coverage S T i := by
    intro i hi
    have := (coverage_bounds S T i).1
    have he : coverage S T i ≠ 0 := fun he => hn ⟨i, hi, he⟩
    omega
  have hsum := sum_mono (e.points t) (f := fun _ => 1) hle
  rw [sum_const, e.points_length, Int.mul_one] at hsum
  change (r : Int) ≤ e.lineSum t (coverage S T) at hsum
  rw [coverage_line h] at hsum
  omega

theorem coverage_at_center (S : List (Parallel r ν)) (hP : P.val ≠ 0) :
    coverage S (through P) P = S.length :=
  (coverage_total_iff _ _ _).mpr (fun f _ => f.mem_points.mpr ⟨hP, rfl⟩)

/-- Two distinct parallel classes cannot both join the same two different points. -/
theorem coverage_off_center (h : Compatible S) (hP : P.val ≠ 0) (hne : i ≠ P)
    (hf : f ∈ S) (hi : i ∈ f.points (f.idx P)) : coverage S (through P) i = 1 := by
  have he : ∀ g ∈ S, g.inc (g.idx P) i = if g = f then 1 else 0 := by
    intro g hg
    by_cases hgf : g = f
    · subst g; rw [f.inc_of_mem hi, if_pos rfl]
    rw [if_neg hgf]
    apply g.inc_of_not_mem
    intro hgi
    obtain ⟨x, _, _, hu⟩ := h.cross g hg f hf hgf (g.idx P) (f.idx P)
    have hpx := hu P (g.mem_points.mpr ⟨hP, rfl⟩) (f.mem_points.mpr ⟨hP, rfl⟩)
    exact hne ((hu i hgi hi).trans hpx.symm)
  unfold coverage through
  rw [sumListInt_map_congr S he, sumListInt_map_single S h.nodup f (fun _ => 1), if_pos hf]

theorem coverage_bit (h : Compatible S) (hP : P.val ≠ 0) (hne : i ≠ P) :
    coverage S (through P) i = 0 ∨ coverage S (through P) i = 1 := by
  by_cases hex : ∃ f ∈ S, i ∈ f.points (f.idx P)
  · obtain ⟨f, hf, hi⟩ := hex
    exact Or.inr (coverage_off_center h hP hne hf hi)
  · left
    apply sumListInt_map_zero
    intro f hf; exact f.inc_of_not_mem (fun hi => hex ⟨f, hf, hi⟩)

/-- The integer representative of `u/r` for a letter. -/
def scaled (r : Nat) (z : IntVec ν × IntVec ν) : IntVec ν := fun i => z.2 i - r * z.1 i

namespace LineTests

variable (H : LineTests m S e z)
include H

theorem nonempty (A : Params m r ν) : S ≠ [] := by
  intro hs
  have hline : ∀ t, (r : Int) ∣ e.lineSum t z.1 := by
    intro t
    obtain ⟨i, hi⟩ : ∃ i, i ∈ e.points t := by
      have hlen := e.points_length t
      have := A.hr
      exact List.length_pos_iff_exists_mem.mp (by omega)
    have he : ∀ j ∈ e.points t, z.1 j = z.1 i := by
      intro j hj
      obtain ⟨hi₀, hi'⟩ := e.mem_points.mp hi
      obtain ⟨hj₀, hj'⟩ := e.mem_points.mp hj
      have h := H.new j i hj₀ hi₀ (hj'.trans hi'.symm)
      rw [hs, List.map_nil, sumListInt_nil, Int.sub_zero] at h
      exact (A.root.letter_eq A.hm (H.letter j) (H.letter i) (A.root.cancel_r h)).1
    rw [e.lineSum_const t he]; exact Int.dvd_mul_right _ _
  have htot := H.totalA A e
  have hd : (r : Int) ∣ (-1 : Int) := htot ▸ sum_dvd (List.finRange r)
    (fun t => e.lineSum t z.1) (fun t _ => hline t)
  have := A.hr
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  contradiction

theorem scaled_diff (A : Params m r ν) (hk : S.length ≤ K r)
    (hT : ∀ f ∈ S, Distinguished f z (T f))
    (hi : i.val ≠ 0) (hj : j.val ≠ 0) (he : e.idx i = e.idx j) :
    scaled r z i - scaled r z j = 2 * (coverage S T i - coverage S T j) := by
  have hnew := H.new i j hi hj he
  have hex : sumListInt (S.map fun f =>
      f.lineSum (f.idx i) (u r z) - f.lineSum (f.idx j) (u r z)) =
      ((r : Int) * r - 1) * (coverage S T i - coverage S T j) := by
    rw [coverage, coverage, ← sumListInt_map_sub, ← sumListInt_map_mul_left]
    apply sumListInt_map_congr
    intro f hf
    rw [(hT f hf).sum_u hi, (hT f hf).sum_u hj]; grind
  rw [hex] at hnew
  have hsc := Int.dvd_sub (A.root.scaled_u z i) (A.root.scaled_u z j)
  change (m : Int) ∣ -(r : Int)*u r z i - scaled r z i - (-(r : Int)*u r z j - scaled r z j) at hsc
  have hd := Int.dvd_sub (Int.dvd_neg.mpr (Int.dvd_add hnew hsc))
    (Int.dvd_mul_of_dvd_left (c := coverage S T i - coverage S T j) A.root.sq)
  have bound : ∀ x, -(r : Int) ≤ scaled r z x ∧ scaled r z x ≤ r := by
    intro x; have := (H.letter x).scaled r; have := A.hr
    unfold scaled; omega
  apply A.small_scaled (bound j) (bound i)
  · have := coverage_bounds S T i; have := coverage_bounds S T j; omega
  · have := (H.letter i).scaled r
    have := (H.letter j).scaled r
    have := A.odd
    unfold scaled; omega
  · rwa [show scaled r z i - scaled r z j - 2 * (coverage S T i - coverage S T j) =
       -((r * (u r z i - u r z j) - ((r : Int)*r-1) * (coverage S T i - coverage S T j)) +
         (-(r : Int)*u r z i - scaled r z i - (-(r : Int)*u r z j - scaled r z j))) -
         ((r : Int)*r+1) * (coverage S T i - coverage S T j) by grind]

end LineTests
end FJ.Combinatorics.PartialHadamards.Affine
