import FJ.Combinatorics.PartialHadamards.PathsDistance

/-!
# Paths with recorded vertices

A route records every vertex of a path. We extend its sequence by the terminal
vertex so equality of sequences is exactly equality at the visited stages.
-/

namespace FJ.Combinatorics.PartialHadamards.ModCode

open FJ.Lattices.LongShadows

variable {m n i j k l : Nat} {C D E F G : ModCode m n}
    {R S : ModCode m n → ModCode m n → Prop} {u : Nat → ModCode m n}

structure Route (R : ModCode m n → ModCode m n → Prop) (E F : ModCode m n)
    (k : Nat) (u : Nat → ModCode m n) : Prop where
  start : u 0 = E
  tail : ∀ i, k ≤ i → u i = F
  step : ∀ i, i < k → R (u i) (u (i+1))

def prepend (E : ModCode m n) (u : Nat → ModCode m n) : Nat → ModCode m n
  | 0 => E
  | i+1 => u i

namespace Route

theorem finish (h : Route R E F k u) : u k = F := h.tail k (Nat.le_refl k)

theorem nil (E : ModCode m n) : Route R E E 0 (fun _ => E) :=
  ⟨rfl, fun _ _ => rfl, fun i hi => False.elim (Nat.not_lt_zero i hi)⟩

theorem cons (he : R E F) (h : Route R F G k u) :
    Route R E G (k+1) (prepend E u) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro i hi
    cases i with
    | zero => omega
    | succ i => exact h.tail i (by omega)
  · intro i hi
    cases i with
    | zero => simpa only [prepend, h.start] using he
    | succ i => exact h.step i (by omega)

theorem segment (h : Route R E F k u) (hi : i + l ≤ k) :
    Path R (u i) (u (i+l)) l := by
  induction l with
  | zero => exact .nil _
  | succ l ih =>
    rw [Nat.add_succ]
    exact (ih (by omega)).snoc (h.step _ (by omega))

theorem prefix_path (h : Route R E F k u) (hi : i ≤ k) : Path R E (u i) i := by
  have ht := h.segment (i := 0) (l := i) (by omega)
  rwa [h.start, Nat.zero_add] at ht

theorem suffix (h : Route R E F k u) (hi : i ≤ k) : Path R (u i) F (k-i) := by
  have ht := h.segment (i := i) (l := k-i) (by omega)
  rwa [Nat.add_sub_of_le hi, h.finish] at ht

theorem path (h : Route R E F k u) : Path R E F k := h.finish ▸ h.prefix_path (Nat.le_refl k)

theorem mono (h : Route R E F k u) (hs : ∀ {A B}, R A B → S A B) : Route S E F k u :=
  ⟨h.start, h.tail, fun a ha => hs (h.step a ha)⟩

theorem isCode (h : Route Neighbor E F k u) (hE : E.IsCode) (i : Nat) : (u i).IsCode := by
  by_cases hi : i ≤ k
  · exact (h.prefix_path hi).target_code hE
  · rw [h.tail i (by omega)]
    exact h.path.target_code hE

end Route

theorem Path.route (h : Path R E F k) : ∃ u, Route R E F k u := by
  induction h with
  | nil E => exact ⟨_, Route.nil E⟩
  | cons h _ ih =>
    obtain ⟨_, hu⟩ := ih
    exact ⟨_, hu.cons h⟩

/-- Prime indices, in the order encountered on the route. -/
noncomputable def edgeIndices (u : Nat → ModCode m n) (k : Nat) : List Nat :=
  (List.range k).map fun i => (u i).index (u (i+1))

theorem edgeIndices_length (u : Nat → ModCode m n) (k : Nat) :
    (edgeIndices u k).length = k := by simp [edgeIndices]

theorem Route.edge_prime (h : Route Neighbor E F k u) :
    ∀ p ∈ edgeIndices u k, Prime p := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
  exact (h.step i (List.mem_range.mp hi)).prime

theorem Route.index_dvd_product (h : Route Neighbor E F k u) (hm : 0 < m) :
    E.index F ∣ (edgeIndices u k).prod := by
  suffices ∀ i, i ≤ k → E.index (u i) ∣ (edgeIndices u i).prod by
    simpa only [h.finish] using this k (Nat.le_refl k)
  intro i hi
  induction i with
  | zero => rw [h.start, E.index_self hm]; exact Nat.one_dvd _
  | succ i ih =>
    refine Nat.dvd_trans (index_triangle E (u i) (u (i+1)) hm) ?_
    have he : edgeIndices u (i+1) = edgeIndices u i ++ [(u i).index (u (i+1))] := by
      rw [edgeIndices, List.range_succ, List.map_append]
      rfl
    rw [he, List.prod_append, List.prod_singleton]
    exact Nat.mul_dvd_mul_right (ih (by omega)) _

/-- Among paths with the same endpoints, shortest routes are precisely the
ones on which all the index factors survive in the endpoint index. -/
structure Geodesic (E F : ModCode m n) (k : Nat) (u : Nat → ModCode m n) : Prop
    extends Route Neighbor E F k u where
  length_eq : Ω (E.index F) = k

theorem Route.geodesic_iff_product (h : Route Neighbor E F k u) (hm : 0 < m) :
    Geodesic E F k u ↔ E.index F = (edgeIndices u k).prod := by
  have he := (omega_prod_primes h.edge_prime).trans (edgeIndices_length _ _)
  constructor
  · intro hg
    have hp : ∀ ps : List Nat, (∀ p ∈ ps, Prime p) → 0 < ps.prod := by
      intro ps
      induction ps with
      | nil => exact fun _ => Nat.zero_lt_one
      | cons p ps ih =>
        intro hps
        obtain ⟨hpr, htail⟩ := List.forall_mem_cons.mp hps
        exact Nat.mul_pos hpr.pos (ih htail)
    exact eq_of_dvd_of_omega_eq (hp _ h.edge_prime) (h.index_dvd_product hm)
      (hg.length_eq.trans he.symm)
  · intro hh
    exact ⟨h, (congrArg Ω hh).trans he⟩

namespace Geodesic

theorem prefix_length (h : Geodesic E F k u) (hm : 0 < m) (hi : i ≤ k) :
    Ω (E.index (u i)) = i ∧ Ω ((u i).index F) = k-i := by
  have h₁ := (h.prefix_path hi).length_ge hm
  have h₂ := (h.suffix hi).length_ge hm
  have ht := omega_triangle E (u i) F hm
  rw [h.length_eq] at ht
  omega

theorem prefix_index (h : Geodesic E F k u) (hm : 0 < m) (i : Nat) :
    E.index F = E.index (u i) * (u i).index F := by
  by_cases hi : i ≤ k
  · obtain ⟨h₁, h₂⟩ := h.prefix_length hm hi
    rw [← omega_triangle_eq_iff _ _ _ hm, h.length_eq, h₁, h₂, Nat.add_sub_of_le hi]
  · rw [h.tail i (by omega), F.index_self hm, Nat.mul_one]

theorem step_index (h : Geodesic E F k u) (hm : 0 < m) (hi : i < k) :
    E.index (u (i+1)) = E.index (u i) * (u i).index (u (i+1)) := by
  rw [← omega_triangle_eq_iff _ _ _ hm, (h.prefix_length hm (Nat.le_of_lt hi)).1,
    (h.prefix_length hm hi).1, (h.step i hi).prime.omega]

end Geodesic

end FJ.Combinatorics.PartialHadamards.ModCode
