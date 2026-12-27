import FJ.Combinatorics.PartialHadamards.LocalBasic
import FJ.Combinatorics.PartialHadamards.RecognizeLoss

/-!
# Projective points at width 28

A projective point of a quotient by a code is represented by its
inverse image, a subgroup of relative index seven. Six nonzero cosets
belong to each point. We use this count also in successive quotients.
-/
namespace FJ.Combinatorics.PartialHadamards.Local

open FJ.Lattices.LongShadows ModCode Classical

variable {C D : Code} {xs : List Row} {x y : Row}

theorem point_index (hx : x ∉ C) : (point C x).index C = 7 := by
  rw [point, C.index_add_line (by decide), order_prime_modulus prime hx]

theorem point_base (C : Code) (x : Row) : C ≤ point C x :=
  C.le_add_left _

theorem point_self (C : Code) (x : Row) : x ∈ point C x :=
  C.le_add_right _ (mem_line _ _)

theorem same_point (hx : x ∉ C) : point C x = point C y ↔ x ∈ point C y := by
  constructor
  · intro h
    rw [← h]
    exact point_self C x
  · exact add_line_eq_prime_modulus prime hx

theorem point_in (hc : C ≤ D) (hx : x ∈ D) : point C x ≤ D :=
  add_line_le hc hx

theorem point_factor (hc : C ≤ D) (hx : x ∈ D) (hne : x ∉ C) :
    D.index (point C x) * 7 = D.index C := by
  have h := index_mul_index (by decide) (point_in hc hx) (point_base _ _)
  rwa [point_index hne] at h

theorem point_eq (hc : C ≤ D) (hx : x ∈ D) (hne : x ∉ C) (hi : D.index C ≤ 7) :
    D = point C x := by
  have hh := point_factor hc hx hne
  have := D.index_pos (point C x) (by decide)
  exact ModCode.le_antisymm ((D.index_eq_one_iff _ (by decide)).mp (by omega)) (point_in hc hx)

/-- Two distinct points in a plane generate it. -/
theorem plane_eq (hc : C ≤ D) (hx : x ∈ D) (hne : x ∉ C) (hy : y ∈ D)
    (hyx : y ∉ point C x) (hi : D.index C ≤ 49) :
    D = point (point C x) y :=
  point_eq (point_in hc hx) hy hyx (by have := point_factor hc hx hne; omega)

private def multiples (x : Row) :=
  (List.range 6).map fun i : Nat => smulInt ((i : Int) + 1) x

private theorem multiples_length (x : Row) : (multiples x).length = 6 := by simp [multiples]

private theorem order_seven (hx : x ∉ C) : HasOrder C.carrier x 7 := by
  have h := C.order_spec (by decide) x
  rwa [order_prime_modulus prime hx] at h

private theorem multiple_outside (hx : x ∉ C) (hy : y ∈ multiples x) : y ∉ C := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
  rw [List.mem_range] at hi
  intro h
  have := ((order_seven hx).iff _).mp h
  omega

private theorem multiple_in {z : Row} (hx : x ∈ D) (hz : z ∈ multiples x) : z ∈ D := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
  exact D.smul_mem _ hx

private theorem multiples_separate (hx : x ∉ C) :
    (multiples x).Pairwise (fun u v => subInt u v ∉ C) := by
  apply List.pairwise_map.mpr
  apply List.nodup_range.imp_of_mem
  intro i j hi hj hne h
  rw [List.mem_range] at hi hj
  have := ((order_seven hx).congr _ _).mp h
  omega

/-- Distinct projective points use disjoint lists of six nonzero classes. -/
theorem point_count (hs : ∀ x ∈ xs, x ∈ D) (hn : ∀ x ∈ xs, x ∉ C)
    (hp : xs.Pairwise (fun x y => point C x ≠ point C y)) :
    6 * xs.length ≤ D.index C := by
  have hl : (xs.flatMap multiples).length = 6 * xs.length := by
    rw [List.length_flatMap]
    simp only [multiples_length]
    change (xs.map (Function.const Row 6)).sum = _
    rw [List.map_const, List.sum_replicate_nat, Nat.mul_comm]
  rw [← hl]
  apply ModCode.length_le_index (by decide)
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := List.mem_flatMap.mp hy
    exact multiple_in (hs x hx) hxy
  · apply List.pairwise_flatMap.mpr
    refine ⟨fun x hx => multiples_separate (hn x hx), hp.imp_of_mem ?_⟩
    intro x y hx _ hne u hu v hv he
    have hu' := multiple_outside (hn x hx) hu
    have hux : u ∈ point C x := multiple_in (point_self _ _) hu
    have hvy : v ∈ point C y := multiple_in (point_self _ _) hv
    have huy : u ∈ point C y := by
      have hh := (point C y).add_mem (point_base C y he) hvy
      rwa [show addInt (subInt u v) v = u by funext i; simp [addInt, subInt]] at hh
    exact hne (((same_point hu').mpr hux).symm.trans ((same_point hu').mpr huy))

/-- Nine distinct positions in a plane force a repeated projective point. -/
theorem repetition (hi : D.index C ≤ 49) (hs : ∀ x ∈ xs, x ∈ D) (hn : ∀ x ∈ xs, x ∉ C)
    (hnd : xs.Nodup) (hl : 8 < xs.length) :
    ∃ x ∈ xs, ∃ y ∈ xs, x ≠ y ∧ point C x = point C y := by
  apply Classical.byContradiction
  intro h
  have hh := point_count hs hn (hnd.imp_of_mem (by
    intro x y hx hy hne he
    exact h ⟨x, hx, y, hy, hne, he⟩))
  omega

/-- A candidate is a normalized sign perpendicular to every old row. -/
def Candidate (C : Code) (x : Row) : Prop :=
  IsSign x ∧ Normalized x ∧ ∀ y ∈ rows C, dotI x y = 0

/-- Count candidates throughout a subspace, without imposing mutual orthogonality. -/
noncomputable def pool (C D : Code) : List Row :=
  (intBox 28 1).filter fun x => decide (Candidate C x ∧ x ∈ D)

theorem pool_mem : x ∈ pool C D ↔ Candidate C x ∧ x ∈ D := by
  simp only [pool, List.mem_filter, decide_eq_true_eq]
  exact ⟨And.right, fun h => ⟨mem_intBox (fun i => by have := h.1.1 i; omega), h⟩⟩

theorem pool_nodup (C D : Code) : (pool C D).Nodup :=
  (intBox_nodup _ _).filter _

theorem pool_mono {E : Code} (h : D ≤ E) : pool C D ⊆ pool C E :=
  fun _ hx => pool_mem.mpr ⟨(pool_mem.mp hx).1, h (pool_mem.mp hx).2⟩

theorem Candidate.outside (hx : Candidate C x) (hC : C.IsCode) : x ∉ C :=
  Local.outside hC hx.1 hx.2.2

theorem Candidate.balanced (hx : Candidate C x) (hC : C.IsCode) : sumFinInt x = 0 :=
  Local.balanced hC hx.2.2

theorem Candidate.step (hx : Candidate C x) (hC : C.IsCode) :
    PositiveMove C (C.adjoin x) := Local.step hC hx.1 hx.2.2

theorem Candidate.new (hx : Candidate C x) (hC : C.IsCode) (hm : x ∈ D) :
    x ∈ rows D ∧ x ∉ rows C :=
  ⟨mem_rows.mpr ⟨⟨hm, hx.1, Or.inl (hx.balanced hC)⟩, hx.2.1⟩,
    fun h => hx.outside hC (mem_of_mem_rows h)⟩

theorem candidate_of_new (hD : D.IsCode) (hret : rows C ⊆ rows D)
    (hx : x ∈ rows D) (hn : x ∉ rows C) : Candidate C x := by
  obtain ⟨⟨_, hs, _⟩, h₀⟩ := mem_rows.mp hx
  exact ⟨hs, h₀, fun _ hy => hD.rows_orth rfl (by decide) rfl hx (hret hy)
    (fun he => hn (he.symm ▸ hy))⟩

theorem pool_perm (hC : C.IsCode) (hD : D.IsCode) (hret : rows C ⊆ rows D) :
    (rows D).Perm (rows C ++ pool C D) := by
  apply (List.perm_ext_iff_of_nodup (rows_nodup _) ?_).mpr
  · intro x
    rw [List.mem_append, pool_mem]
    constructor
    · intro hx
      by_cases hn : x ∈ rows C
      · exact Or.inl hn
      · exact Or.inr ⟨candidate_of_new hD hret hx hn, mem_of_mem_rows hx⟩
    · rintro (hc | ⟨hx, hm⟩)
      · exact hret hc
      · exact (hx.new hC hm).1
  · refine List.nodup_append.mpr ⟨rows_nodup _, pool_nodup _ _, ?_⟩
    rintro x hx y hy rfl
    exact (pool_mem.mp hy).1.outside hC (mem_of_mem_rows hx)

theorem gain_eq_pool (hC : C.IsCode) (hD : D.IsCode) (hret : rows C ⊆ rows D) :
    D.t = C.t + (pool C D).length := by
  simpa only [ModCode.t, List.length_append] using (pool_perm hC hD hret).length_eq

end FJ.Combinatorics.PartialHadamards.Local
