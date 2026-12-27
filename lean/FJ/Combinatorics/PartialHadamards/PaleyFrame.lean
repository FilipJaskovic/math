import FJ.Combinatorics.PartialHadamards.PaleyLattice
import FJ.Combinatorics.PartialHadamards.RecognizeInverse

/-!
# The five-line code and its Paley completion
-/

namespace FJ.Combinatorics.PartialHadamards.Paley

open FJ.Lattices.LongShadows

private theorem perp_eq {D : ModCode 7 28} (hD : D.IsCode)
    (V : Fin 28 → IntVec 28) (hs : D = rowSpan 7 ((List.finRange 28).map V)) :
    (ModCode.span 7 fun x => ∃ i, V i = x).perp = D := by
  have he : (fun x => ∃ i, V i = x) = (fun x => x ∈ (List.finRange 28).map V) := by
    funext x; simp [List.mem_finRange]
  rw [he]
  change (rowSpan 7 _).perp = D
  rw [← hs]
  exact hD.selfDual

theorem C_eq : C = frame.code 7 :=
  perp_eq (frame.isCode (m := 7) rfl (by decide) rfl) M frame_span

theorem H_eq : H = ordinary.code 7 :=
  perp_eq (ordinary.isCode (m := 7) rfl (by decide) rfl) H₀ ordinary_span

theorem code_C : C.IsCode := by rw [C_eq]; exact frame.isCode rfl (by decide) rfl
theorem code_H : H.IsCode := by rw [H_eq]; exact ordinary.isCode rfl (by decide) rfl

theorem C_span : C = rowSpan 7 ((List.finRange 28).map M) := C_eq.trans frame_span
theorem H_span : H = rowSpan 7 ((List.finRange 28).map H₀) := H_eq.trans ordinary_span

theorem A_mem (i : Fin 5) : A i ∈ rows C := by
  apply mem_rows.mpr
  refine ⟨?_, A_normalized i⟩
  rw [C_eq, ← frame_coordinates i, frame.row_iff rfl (by decide) rfl]
  exact axis_unit i

theorem H₀_mem (i : Fin 28) : H₀ i ∈ rows H := by
  apply mem_rows.mpr
  refine ⟨⟨?_, H₀_sign i, ?_⟩, H₀_normalized i⟩
  · rw [H_span]; exact mem_rowSpan _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
  · by_cases hi : i = 0
    · exact .inr (.inl (hi ▸ H₀_first_row))
    · left; rw [← dotI_ones_right, ← H₀_first_row, H₀_gram, if_neg hi]

theorem rows_C {x : IntVec 28} : x ∈ rows C ↔ ∃ i, A i = x := by
  constructor
  · intro hx
    apply Classical.byContradiction
    intro hn
    have hu := (mem_rows.mp hx).1
    rw [C_eq] at hu
    obtain ⟨v, hv, hunit⟩ := (frame.model (m := 7) rfl (by decide) rfl).exists_unit
      (by decide) hu
    change frame.coordinates v = x at hv
    have h := min_perp v fun i => by
      have e := code_C.rows_orth rfl (by decide) rfl (A_mem i) hx (fun h => hn ⟨i, h⟩)
      rw [← frame_coordinates i, ← hv, frame.coordinates_dot (by decide)] at e
      omega
    unfold IntLattice.IsUnit at hunit
    omega
  · rintro ⟨i, rfl⟩; exact A_mem i

private theorem nodup_gram {r : Nat} {V : Fin r → IntVec 28}
    (h : ∀ i j, dotI (V i) (V j) = if i = j then 28 else 0) :
    ((List.finRange r).map V).Nodup := by
  apply List.pairwise_map.mpr
  apply (List.nodup_finRange r).imp
  intro i j hij he
  have hf := h i j
  rw [if_neg hij, he, h, if_pos rfl] at hf
  contradiction

theorem t_C : C.t = 5 := by
  have h := (List.perm_ext_iff_of_nodup (rows_nodup C) (nodup_gram A_gram)).mpr
    (by intro x; simp [rows_C, List.mem_finRange])
  simpa only [ModCode.t, List.length_map, List.length_finRange] using h.length_eq

theorem t_H : H.t = 28 := by
  refine Nat.le_antisymm (code_H.t_le rfl (by decide) rfl) ?_
  have hsub : (List.finRange 28).map H₀ ⊆ rows H := by
    intro x h
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
    exact H₀_mem i
  simpa only [ModCode.t, List.length_map, List.length_finRange] using
    (nodup_gram H₀_gram).length_le_of_subset hsub

theorem rows_H {x : IntVec 28} : x ∈ rows H ↔ ∃ i, H₀ i = x := by
  constructor
  · intro hx
    apply Classical.byContradiction
    intro hn
    have nd : (x :: (List.finRange 28).map H₀).Nodup := by
      rw [List.nodup_cons]
      exact ⟨by simpa [List.mem_finRange] using hn, nodup_gram H₀_gram⟩
    have sub : x :: (List.finRange 28).map H₀ ⊆ rows H := by
      intro y h
      rcases List.mem_cons.mp h with rfl | h
      · exact hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
      exact H₀_mem i
    have h := nd.length_le_of_subset sub
    rw [List.length_cons, List.length_map, List.length_finRange, ← ModCode.t, t_H] at h
    omega
  · rintro ⟨i, rfl⟩; exact H₀_mem i

theorem rows_subset : rows C ⊆ rows H := by
  intro x hx
  obtain ⟨i, rfl⟩ := rows_C.mp hx
  exact H₀_mem ⟨i.val, by omega⟩

theorem mu_C : C.mu = 35 := by
  have h := frame.charMin_mul (m := 7) rfl (by decide) rfl
  rw [← C_eq, charMin_U] at h
  apply Rat.natCast_inj.mp
  grind

theorem d_C : C.d = 1 := by rw [ModCode.d, mu_C]

theorem loss_bound {D : ModCode 7 28} (hD : D.IsCode) : 2*D.t+1 ≤ 10 + C.index D := by
  have h := frame.loss_bound rfl (by decide) rfl no_roots hD
  rw [← C_eq, t_C] at h
  exact h

theorem rank_one {D : ModCode 7 28} (hD : D.IsCode) (_ : rows C ⊆ rows D)
    (h : C.index D ≤ 7) : D.t ≤ 8 := by
  have := loss_bound hD
  omega

end FJ.Combinatorics.PartialHadamards.Paley
