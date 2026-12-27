import FJ.Combinatorics.PartialHadamards.PathsRoutes

/-!
# Shortest paths are prime flags

The whole interval of shortest paths is parametrized by flags of submodules
between the common submodule and the target. Extension and intersection are
mutual inverses on the recorded sequences. This also gives exact tests for
which flags describe retaining or positive paths.
-/

namespace FJ.Combinatorics.PartialHadamards.ModCode

open FJ.Lattices.LongShadows

variable {m n i k : Nat} {C D E F : ModCode m n} {u c : Nat → ModCode m n}

/-- An increasing step with simple quotient. -/
def PrimeStep (C D : ModCode m n) : Prop := C ≤ D ∧ Prime (D.index C)

/-- A composition series of the image of F modulo E. -/
def Flag (E F : ModCode m n) (k : Nat) (c : Nat → ModCode m n) : Prop :=
  Route PrimeStep (E.inter F) F k c

theorem Path.primeStep_le (h : Path PrimeStep C D k) : C ≤ D := by
  induction h with
  | nil => exact le_refl _
  | cons h _ ih => exact le_trans h.1 ih

theorem Path.primeStep_length (h : Path PrimeStep C D k) (hm : 0 < m) :
    Ω (D.index C) = k := by
  induction h with
  | nil C => rw [C.index_self hm, omega_one]
  | @cons C A D k h ht ih =>
    rw [← index_mul_index hm ht.primeStep_le h.1, omega_mul (D.index_pos A hm) h.2.pos,
      ih, h.2.omega]

namespace Flag

theorem route (h : Flag E F k c) : Route PrimeStep (E.inter F) F k c := h

theorem bounds (h : Flag E F k c) (i : Nat) : E.inter F ≤ c i ∧ c i ≤ F := by
  by_cases hi : i ≤ k
  · exact ⟨(h.route.prefix_path hi).primeStep_le, (h.route.suffix hi).primeStep_le⟩
  · rw [h.route.tail i (by omega)]
    exact ⟨E.inter_le_right F, F.le_refl⟩

theorem isCode (h : Flag E F k c) (hm : 0 < m) (hE : E.IsCode) (hF : F.IsCode)
    (i : Nat) : (E.extend (c i)).IsCode :=
  extend_isCode hm hE.selfDual (IsIsotropic.of_le hF.isIsotropic (h.bounds i).2)
    ((h.bounds i).1 ⟨hE.ones_mem, hF.ones_mem⟩)

theorem step_index (h : Flag E F k c) (hm : 0 < m) (hE : E.IsSelfDual)
    (hF : F.IsSelfDual) (hi : i < k) :
    (E.extend (c i)).index (E.extend (c (i+1))) = (c (i+1)).index (c i) := by
  have hb : (c (i+1)).inter E ≤ c i := fun hx =>
    (h.bounds i).1 ⟨hx.2, (h.bounds (i+1)).2 hx.1⟩
  exact index_extensions_of_inter_le hm hE
    (IsIsotropic.of_le hF.isIsotropic (h.bounds _).2) hb (h.route.step _ hi).1

theorem geodesic (h : Flag E F k c) (hm : 0 < m) (hE : E.IsCode) (hF : F.IsCode) :
    Geodesic E F k (fun i => E.extend (c i)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [h.route.start]
    exact extend_of_le hE.isIsotropic (E.inter_le_left F)
  · intro i hi
    rw [h.route.tail i hi]
    exact extend_of_selfDual E hF.selfDual
  · intro i hi
    refine ⟨h.isCode hm hE hF i, h.isCode hm hE hF (i+1), ?_⟩
    rw [h.step_index hm hE.selfDual hF.selfDual hi]
    exact (h.route.step i hi).2
  · have hh := h.route.path.primeStep_length hm
    rwa [inter_comm, F.index_inter E hm, index_symm hm hF.selfDual hE.selfDual] at hh

theorem recover (h : Flag E F k c) : (fun i => (E.extend (c i)).inter F) = c :=
  funext fun i => extend_inter_target (h.bounds i).1 (h.bounds i).2

end Flag

namespace Geodesic

theorem recover (h : Geodesic E F k u) (hm : 0 < m) (hE : E.IsCode) (hF : F.IsCode) :
    (fun i => E.extend ((u i).inter F)) = u := by
  funext i
  exact ((triangle_eq_iff_extend hm hE.selfDual (h.toRoute.isCode hE i).selfDual hF.selfDual).mp
    (h.prefix_index hm i)).symm

theorem inter_mono (h : Geodesic E F k u) (hm : 0 < m) (hE : E.IsCode) (hF : F.IsCode)
    (hi : i < k) : (u i).inter F ≤ (u (i+1)).inter F :=
  (interval_step_iff hm hE.selfDual hF.selfDual (h.toRoute.isCode hE i).selfDual
    (h.toRoute.isCode hE (i+1)).selfDual (h.prefix_index hm i)
    (h.prefix_index hm (i+1))).mp (h.step_index hm hi)

theorem flag (h : Geodesic E F k u) (hm : 0 < m) (hE : E.IsCode) (hF : F.IsCode) :
    Flag E F k (fun i => (u i).inter F) := by
  refine ⟨by rw [h.start], ?_, ?_⟩
  · intro i hi
    rw [h.tail i hi]
    exact le_antisymm (F.inter_le_left _) (fun hx => ⟨hx, hx⟩)
  · intro i hi
    have hu : (u i).inter F ≤ (u (i+1)).inter F := h.inter_mono hm hE hF hi
    refine ⟨hu, ?_⟩
    have h₀ : E.inter F ≤ u i :=
      common_le_of_triangle_eq hm hE.selfDual (h.toRoute.isCode hE i).selfDual hF.selfDual
        (h.prefix_index hm i)
    have h₁ : ((u (i+1)).inter F).inter E ≤ (u i).inter F :=
      fun hx => ⟨h₀ ⟨hx.2, hx.1.2⟩, hx.1.2⟩
    have he := index_extensions_of_inter_le hm hE.selfDual
      (IsIsotropic.of_le hF.isIsotropic ((u (i+1)).inter_le_right F)) h₁ hu
    have hrec (j : Nat) : E.extend ((u j).inter F) = u j := congrFun (h.recover hm hE hF) j
    rw [hrec i, hrec (i+1)] at he
    rw [← he]
    exact (h.step i hi).prime

/-- A shortest route retains rows exactly if it has no temporary row absent
from the target. -/
theorem move_iff (h : Geodesic E F k u) (hm : 0 < m) (hE : E.IsCode) (hF : F.IsCode) :
    Route Move E F k u ↔ ∀ i, rows (u i) ⊆ rows F := by
  constructor
  · intro hr i
    by_cases hi : i ≤ k
    · exact (hr.suffix hi).retains
    · rw [hr.tail i (by omega)]
      exact fun _ hx => hx
  · intro hs
    refine ⟨h.start, h.tail, fun i hi => ⟨h.step i hi, ?_⟩⟩
    intro x hx
    have hx' : x ∈ (u i).inter F := ⟨mem_of_mem_rows hx, mem_of_mem_rows (hs i hx)⟩
    exact mem_rows_of_mem hx (h.inter_mono hm hE hF hi hx').1

/-- Positivity requires a new target sign in every successive flag quotient. -/
theorem positive_iff (h : Geodesic E F k u) (hm : 0 < m) (hE : E.IsCode) (hF : F.IsCode) :
    Route PositiveMove E F k u ↔
      (∀ i, rows (u i) ⊆ rows F) ∧
      ∀ i, i < k → ∃ x ∈ rows F, x ∈ (u (i+1)).inter F ∧ x ∉ (u i).inter F := by
  constructor
  · intro hr
    have hs := (h.move_iff hm hE hF).mp (hr.mono (fun hp => hp.toMove))
    refine ⟨hs, ?_⟩
    intro i hi
    obtain ⟨x, hx, hn⟩ := (hr.step i hi).exists_new
    exact ⟨x, hs _ hx, ⟨mem_of_mem_rows hx, mem_of_mem_rows (hs _ hx)⟩,
      fun he => not_mem_of_new hx hn he.1⟩
  · rintro ⟨hs, hg⟩
    have hr := (h.move_iff hm hE hF).mpr hs
    refine ⟨h.start, h.tail, ?_⟩
    intro i hi
    obtain ⟨x, hx, hy, hn⟩ := hg i hi
    exact ⟨hr.step i hi, (hr.step i hi).gain_iff.mpr
      ⟨x, mem_rows_of_mem hx hy.1, fun he => hn ⟨mem_of_mem_rows he, hy.2⟩⟩⟩

end Geodesic

/-- Extension of flags and intersection of shortest paths are inverse bijections. -/
theorem geodesic_flag_bijection (hm : 0 < m) (hE : E.IsCode) (hF : F.IsCode) (k : Nat) :
    (∀ u, Geodesic E F k u →
      Flag E F k (fun i => (u i).inter F) ∧ (fun i => E.extend ((u i).inter F)) = u) ∧
    (∀ c, Flag E F k c →
      Geodesic E F k (fun i => E.extend (c i)) ∧ (fun i => (E.extend (c i)).inter F) = c) :=
  ⟨fun _ h => ⟨h.flag hm hE hF, h.recover hm hE hF⟩,
   fun _ h => ⟨h.geodesic hm hE hF, h.recover⟩⟩

/-- A chain of prime extensions can be chosen in any prescribed factor order. -/
theorem ordered_chain (hm : 0 < m) (hcd : C ≤ D) (ps : List Nat)
    (hp : ∀ p ∈ ps, Prime p) (hprod : D.index C = ps.prod) :
    ∃ c, Route PrimeStep C D ps.length c ∧
      ∀ i (hi : i < ps.length), (c (i+1)).index (c i) = ps[i] := by
  induction ps generalizing C with
  | nil =>
    have he := le_antisymm hcd ((D.index_eq_one_iff C hm).mp hprod)
    subst C
    exact ⟨_, Route.nil D, by simp⟩
  | cons p ps ih =>
    obtain ⟨hpr, htail⟩ := List.forall_mem_cons.mp hp
    rw [List.prod_cons] at hprod
    obtain ⟨A, hca, had, he⟩ := exists_prime_step hm hcd hpr ⟨ps.prod, hprod⟩
    have hmul := index_mul_index hm had hca
    rw [he, hprod, Nat.mul_comm p] at hmul
    obtain ⟨c, hc, hindex⟩ := ih had htail (Nat.eq_of_mul_eq_mul_right hpr.pos hmul)
    have hstep : PrimeStep C A := ⟨hca, by rwa [he]⟩
    refine ⟨_, hc.cons hstep, ?_⟩
    intro i hi
    cases i with
    | zero => simp only [prepend, hc.start, List.getElem_cons_zero, he]
    | succ i =>
      rw [List.getElem_cons_succ]
      exact hindex i (by simpa using hi)

/-- All permutations of the endpoint prime factors occur on shortest paths. -/
theorem ordered_geodesic (hm : 0 < m) (hE : E.IsCode) (hF : F.IsCode) (ps : List Nat)
    (hp : ∀ p ∈ ps, Prime p) (hprod : E.index F = ps.prod) :
    ∃ u, Geodesic E F ps.length u ∧ edgeIndices u ps.length = ps := by
  have hi : F.index (E.inter F) = ps.prod := by
    rw [inter_comm, F.index_inter E hm, index_symm hm hF.selfDual hE.selfDual, hprod]
  obtain ⟨c, hc, he⟩ := ordered_chain hm (E.inter_le_right F) ps hp hi
  have hflag : Flag E F ps.length c := hc
  refine ⟨_, hflag.geodesic hm hE hF, List.ext_getElem (edgeIndices_length _ _) ?_⟩
  intro i _ h
  simp only [edgeIndices, List.getElem_map, List.getElem_range]
  rw [hflag.step_index hm hE.selfDual hF.selfDual h, he i h]

end FJ.Combinatorics.PartialHadamards.ModCode
