import FJ.Combinatorics.PartialHadamards.ProductBound

/-!
# Binary dependence of the balanced rows

Represent a sign by the indicator of its negative coordinates. Addition
of these binary words corresponds to multiplication of signs. In a
partial Hadamard matrix containing the all-ones vector, any nonempty
relation among the other rows must use every one of them.
-/

namespace FJ.Combinatorics.PartialHadamards
open FJ.Lattices.LongShadows

variable {m n : Nat} {F G : List (IntVec n)} {E : ModCode m n}

theorem rowProduct_perm (h : F.Perm G) : rowProduct F = rowProduct G := by
  funext i
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [rowProduct, List.map_cons, List.prod_cons] at *; rw [ih]
  | swap x y l => simp only [rowProduct, List.map_cons, List.prod_cons]; rw [Int.mul_left_comm]
  | trans _ _ ih ih' => exact ih.trans ih'

theorem rowProduct_cons_ones (F : List (IntVec n)) : rowProduct (ones n :: F) = rowProduct F := by
  funext i
  simp [rowProduct, ones]

theorem MaximalRows.subset_of (hG : MaximalRows G) (hF : IsPartialHadamard F) (hsub : G ⊆ F) :
    F ⊆ G := by
  intro x hx
  apply Classical.byContradiction
  intro he
  exact hG x (hF.sign x hx) fun y hy =>
    hF.orth_of_ne (hsub hy) hx (fun h => he (h ▸ hy))

theorem IsPartialHadamard.of_subset (hF : IsPartialHadamard F) (hsub : G ⊆ F)
    (hnd : G.Nodup) : IsPartialHadamard G :=
  ⟨fun _ hx => hF.sign _ (hsub hx),
    List.Pairwise.imp_of_mem (fun hx hy hne => hF.orth_of_ne (hsub hx) (hsub hy) hne) hnd⟩

/-- Adding the all-ones vector to a nonempty product relation gives
the entire matrix, up to order. The original matrix need not be maximal
as a hypothesis. -/
theorem IsPartialHadamard.unique_relation (hF : IsPartialHadamard F)
    (hn : n = 4*m) (hodd : m%2=1) (hone : ones n ∈ F) (hsub : G ⊆ F)
    (hnd : G.Nodup) (hne : G ≠ []) (hno : ones n ∉ G) (hp : ConstantProduct G) :
    F.Perm (ones n :: G) ∧ 4 ∣ F.length := by
  have hd : ¬2 ∣ G.length := by
    intro he
    have hmax := (hF.of_subset hsub hnd).maximal_of_product hn hodd hne he hp
    exact hno (hmax.subset_of hF hsub hone)
  have he : 2 ∣ (ones n :: G).length := by rw [List.length_cons]; omega
  have hs : ones n :: G ⊆ F := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hone
    · exact hsub hx
  have hd' := List.nodup_cons.mpr ⟨hno, hnd⟩
  have h := hF.of_subset hs hd'
  have hp' : ConstantProduct (ones n :: G) := by
    unfold ConstantProduct
    rw [rowProduct_cons_ones]
    exact hp
  have hmax := h.maximal_of_product hn hodd (by simp) he hp'
  have hperm := (List.perm_ext_iff_of_nodup (hF.nodup (by omega)) hd').mpr
    (fun _ => ⟨fun hx => hmax.subset_of hF hs hx, fun hx => hs hx⟩)
  exact ⟨hperm, hperm.length_eq.symm ▸ h.four_dvd_length_of_product hn hodd (by simp) he hp'⟩

/-- A nonempty collection of distinct balanced rows whose binary sum is zero. -/
def BalancedRelation (F G : List (IntVec n)) : Prop :=
  G ⊆ F ∧ G.Nodup ∧ G ≠ [] ∧ (∀ x ∈ G, sumFinInt x = 0) ∧ rowProduct G = ones n

theorem BalancedRelation.eq_all (h : BalancedRelation F G)
    (hF : IsPartialHadamard F) (hn : n = 4*m) (hodd : m%2=1) (hone : ones n ∈ F) :
    F.Perm (ones n :: G) ∧ 4 ∣ F.length := by
  obtain ⟨hsub, hnd, hne, hsum, hp⟩ := h
  refine hF.unique_relation hn hodd hone hsub hnd hne (fun he => ?_) ?_
  · have := hsum _ he
    rw [sum_ones] at this
    omega
  · intro i j
    rw [hp]
    rfl

namespace ModCode.IsCode

private theorem relation_of_constant (hE : E.IsCode) (hn : n = 4*m)
    (hm : 3 ≤ m) (hodd : m%2=1) (ht : 1 < E.t) (hp : ConstantProduct (rows E)) :
    ∃ G, BalancedRelation (rows E) G := by
  classical
  let G := (rows E).erase (ones n)
  have he : (rows E).Perm (ones n :: G) := List.perm_cons_erase hE.ones_mem_rows
  have hno : ones n ∉ G := (rows_nodup E).not_mem_erase
  refine ⟨G, List.erase_subset, (rows_nodup E).sublist List.erase_sublist, ?_, ?_, ?_⟩
  · apply List.length_pos_iff.mp
    have h := he.length_eq
    rw [List.length_cons] at h
    unfold ModCode.t at ht
    omega
  · intro x hx
    have hne : x ≠ ones n := fun h => hno (h ▸ hx)
    exact (dotI_ones_right _).symm.trans
      (hE.rows_orth hn hm hodd (List.erase_subset hx) hE.ones_mem_rows hne)
  · let i : Fin n := ⟨0, by omega⟩
    have hpos : rowProduct (rows E) i = 1 := by
      have hh : ∀ F : List (IntVec n), (∀ x ∈ F, Normalized x) → rowProduct F i = 1 := by
        intro F
        induction F with
        | nil => exact fun _ => rfl
        | cons x F ih =>
          intro hs
          change x i * rowProduct F i = 1
          rw [hs x (by simp) i rfl, Int.one_mul]
          exact ih fun y hy => hs y (by simp [hy])
      exact hh _ fun _ hx => (mem_rows.mp hx).2
    rw [← rowProduct_cons_ones G, ← rowProduct_perm he]
    exact funext fun j => (hp j i).trans hpos

/-- Binary dependence of the balanced rows is equivalent to equality
in the lower bound. -/
theorem lower_row_eq_iff_relation (hE : E.IsCode) (hn : n = 4*m)
    (hm : 3 ≤ m) (hodd : m%2=1) :
    E.r = 8*E.d ↔ ∃ G, BalancedRelation (rows E) G := by
  rw [hE.lower_row_eq_iff hn hm hodd]
  constructor
  · rintro ⟨hfour, hp⟩
    have ht : 0 < E.t := List.length_pos_iff.mpr (List.ne_nil_of_mem hE.ones_mem_rows)
    exact hE.relation_of_constant hn hm hodd (by omega) hp
  · rintro ⟨G, hG⟩
    obtain ⟨hperm, hfour⟩ := hG.eq_all (hE.partial_rows hn hm hodd) hn hodd hE.ones_mem_rows
    refine ⟨hfour, fun i j => ?_⟩
    rw [rowProduct_perm hperm, rowProduct_cons_ones, hG.2.2.2.2]
    rfl

/-- Except for a single all-ones line, divisibility by four need not be
tested separately. -/
theorem lower_row_eq_iff_product (hE : E.IsCode) (hn : n = 4*m)
    (hm : 3 ≤ m) (hodd : m%2=1) :
    E.r = 8*E.d ↔ 1 < E.t ∧ ConstantProduct (rows E) := by
  constructor
  · intro he
    obtain ⟨hfour, hp⟩ := (hE.lower_row_eq_iff hn hm hodd).mp he
    have ht : 0 < E.t := List.length_pos_iff.mpr (List.ne_nil_of_mem hE.ones_mem_rows)
    exact ⟨by omega, hp⟩
  · rintro ⟨ht, hp⟩
    exact (hE.lower_row_eq_iff_relation hn hm hodd).mpr (hE.relation_of_constant hn hm hodd ht hp)

end ModCode.IsCode
end FJ.Combinatorics.PartialHadamards
