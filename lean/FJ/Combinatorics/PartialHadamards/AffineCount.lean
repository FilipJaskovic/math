import FJ.Combinatorics.PartialHadamards.AffineWords

/-!
# Exact row counts and retention for arbitrary intermediate modules

A new geometric line contributes its `r` possible centers. Each center
yields two real sign lines. No sign from another center has the same
normalized word.
-/

namespace FJ.Combinatorics.PartialHadamards.Affine

open FJ.Lattices.LongShadows Paired Classical

variable {m r ν : Nat} {e : Parallel r ν} {S D : List (Parallel r ν)}
variable {U V W : ModCode m ν}

/-- The line indicators that have entered the half-code. -/
noncomputable def admitted (e : Parallel r ν) (U : ModCode m ν) : List (Fin r) :=
  (List.finRange r).filter fun t => decide (e.ell t ∈ U)

theorem mem_admitted {t : Fin r} : t ∈ admitted e U ↔ e.ell t ∈ U := by simp [admitted]

theorem admitted_nodup (e : Parallel r ν) (U : ModCode m ν) : (admitted e U).Nodup :=
  (List.nodup_finRange r).filter _

theorem admitted_all (h : e.code m ≤ U) : admitted e U = List.finRange r := by
  apply List.filter_eq_self.mpr
  intro t _
  exact decide_eq_true (h (e.ell_mem m t))

theorem mem_centers {I : List (Fin r)} {P : Fin ν} :
    P ∈ I.flatMap e.points ↔ P.val ≠ 0 ∧ e.idx P ∈ I := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨t, ht, hP⟩
    obtain ⟨h, rfl⟩ := e.mem_points.mp hP
    exact ⟨h, ht⟩
  · rintro ⟨h, ht⟩
    exact ⟨_, ht, e.mem_points.mpr ⟨h, rfl⟩⟩

theorem centers_nodup (e : Parallel r ν) {I : List (Fin r)} (hI : I.Nodup) :
    (I.flatMap e.points).Nodup := by
  induction I with
  | nil => simp
  | cons t I ih =>
    obtain ⟨hn, hI⟩ := List.nodup_cons.mp hI
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨e.points_nodup _, ih hI, ?_⟩
    rintro x hx y hy rfl
    have := (mem_centers.mp hy).2
    rw [(e.mem_points.mp hx).2] at this
    exact hn this

theorem centers_length (e : Parallel r ν) (I : List (Fin r)) :
    (I.flatMap e.points).length = r * I.length := by
  induction I with
  | nil => simp
  | cons t I ih =>
    rw [List.flatMap_cons, List.length_append, e.points_length, ih, List.length_cons, Nat.mul_succ]
    omega

noncomputable def normalizedWords (e : Parallel r ν) (S : List (Parallel r ν)) (U : ModCode m ν) :
    List (IntVec ν × IntVec ν) :=
  if S.length = K r then ((admitted e U).flatMap e.points).map (candidate (e :: S)) else []

theorem normalizedWords_nodup (e : Parallel r ν) (S : List (Parallel r ν)) (U : ModCode m ν) :
    (normalizedWords e S U).Nodup := by
  unfold normalizedWords
  split
  · exact nodup_map_on (centers_nodup _ (admitted_nodup e U))
      (fun _ _ _ _ he => candidate_inj _ he)
  · simp

theorem full_empty (m r ν : Nat) :
    full m ([] : List (Parallel r ν)) = ModCode.line m (ones ν) := by
  apply ModCode.le_antisymm
  · apply ModCode.span_le
    rintro _ (rfl | ⟨_, h, _⟩)
    · exact ModCode.mem_line m _
    · contradiction
  · exact ModCode.line_le (ones_mem_full _ _)

namespace Params

variable (A : Params m r ν)
include A

theorem mem_normalizedWords (h : Compatible (e :: S)) (hk : S.length ≤ K r)
    (h₁ : full m S ≤ U) (h₂ : U ≤ full m (e :: S)) (z : IntVec ν × IntVec ν) :
    z ∈ normalizedWords e S U ↔ Word r U z := by
  rw [A.word_iff h hk h₁ h₂, normalizedWords]
  split
  · rename_i he
    rw [List.mem_map, and_iff_right he]
    constructor
    · rintro ⟨P, hP, rfl⟩
      obtain ⟨h₀, ht⟩ := mem_centers.mp hP
      exact ⟨P, h₀, mem_admitted.mp ht, rfl⟩
    · rintro ⟨P, hP, ht, rfl⟩
      exact ⟨P, mem_centers.mpr ⟨hP, mem_admitted.mpr ht⟩, rfl⟩
  · rename_i he; simp [he]

theorem rows_mono (h : Compatible (e :: S)) (hk : S.length ≤ K r)
    (h₁ : full m S ≤ U) (huv : U ≤ V) (h₂ : V ≤ full m (e :: S)) :
    rows (E r U) ⊆ rows (E r V) := by
  have hu := h₁ (ones_mem_full _ _)
  have hv : ones ν ∈ V.perp := ModCode.perp_antitone h₂ (A.ones_perp_full _)
  exact A.root.rows_mono A.hm A.hν hu (ModCode.perp_antitone huv hv) (huv hu) hv
    (fun hz => A.words_mono h hk h₁ huv h₂ hz)

/-- The affine counting formula needs only the bounds on the intermediate half-code. -/
theorem t_eq (h : Compatible (e :: S)) (hk : S.length ≤ K r)
    (h₁ : full m S ≤ U) (h₂ : U ≤ full m (e :: S)) :
    (E r U).t = if S.length = K r then 2 + 2 * r * (admitted e U).length else 2 := by
  rw [A.root.t_eq A.hm A.hν (h₁ (ones_mem_full _ _))
    (ModCode.perp_antitone h₂ (A.ones_perp_full _)) _
    (normalizedWords_nodup e S U) (A.mem_normalizedWords h hk h₁ h₂)]
  unfold normalizedWords
  split
  · rw [List.length_map, centers_length, Nat.mul_assoc]
  · rfl

/-- Proposition on affine classes for any partial submodule, including nonfree ones. -/
theorem partial_t (h : Compatible (e :: S)) (hk : S.length ≤ K r) (hW : W ≤ e.code m) :
    (E r ((full m S).add W)).t =
      if S.length = K r then 2 + 2 * r * (admitted e W).length else 2 := by
  have ht : (full m S).add W ≤ full m (e :: S) := by
    rw [full_cons]; exact ModCode.add_le ((full m S).le_add_left _)
      (ModCode.le_trans hW ((full m S).le_add_right _))
  rw [A.t_eq h hk ((full m S).le_add_left _) ht]
  have he : (admitted e ((full m S).add W)).Perm (admitted e W) := by
    apply (List.perm_ext_iff_of_nodup (admitted_nodup _ _) (admitted_nodup _ _)).mpr
    intro t; rw [mem_admitted, mem_admitted, A.partial_mem_iff h hW (e.ell_mem m t)]
  rw [he.length_eq]

theorem full_code (D : List (Parallel r ν)) : (E r (full m D)).IsCode :=
  A.root.isCode (ones_mem_full _ _) (A.ones_perp_full _)

theorem full_two (h : Compatible D) (hk : D.length ≤ K r) : (E r (full m D)).t = 2 := by
  cases D with
  | nil =>
    rw [full_empty]
    exact A.root.initial_t A.hm A.pos (by rw [A.hν]; exact Nat.dvd_mul_left _ _)
  | cons e S =>
    rw [List.length_cons] at hk
    rw [A.t_eq h (by omega) (full_le_cons m e S) (ModCode.le_refl _), if_neg (by omega)]

theorem full_complete (h : Compatible D) (hk : D.length = K r + 1) :
    (E r (full m D)).t = ν + ν := by
  cases D with
  | nil => simp at hk
  | cons e S =>
    rw [List.length_cons] at hk
    rw [A.t_eq h (by omega) (full_le_cons m e S) (ModCode.le_refl _), if_pos (by omega),
      admitted_all (code_le_full m (S := e :: S) List.mem_cons_self), List.length_finRange, A.width]
    grind

theorem full_word (h : Compatible D) (hk : D.length = K r + 1) {P : Fin ν} (hP : P.val ≠ 0) :
    Word r (full m D) (candidate D P) := by
  cases D with
  | nil => simp at hk
  | cons e S =>
    rw [List.length_cons] at hk
    exact (A.word_iff h (by omega) (full_le_cons m e S) (ModCode.le_refl _)).mpr
      ⟨by omega, P, hP, ell_mem_full List.mem_cons_self _ _, rfl⟩

end Params
end FJ.Combinatorics.PartialHadamards.Affine
