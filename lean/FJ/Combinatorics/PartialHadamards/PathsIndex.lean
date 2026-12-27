import FJ.Combinatorics.PartialHadamards.PathsCyclic

/-!
# Index arithmetic for finite submodules

The cardinal quotient below is the size of the image of C modulo D.
Transversals prove integrality and identify it with the index of the full
integer preimages. Neither C nor D has to be free over the residue ring.
-/

namespace FJ.Combinatorics.PartialHadamards.ModCode

open FJ.Lattices.LongShadows

variable {m n i : Nat} {C D E F G : ModCode m n}

/-- Relative index [C : C ∩ D]. -/
noncomputable def index (C D : ModCode m n) : Nat := C.card / (C.inter D).card

private def multiples (m : Nat) (x : IntVec n) : Prop := ∃ z, x = smulInt m z

private theorem multiples_subgroup (m n : Nat) : IsIntSubgroup (multiples (n := n) m) where
  zero_mem := ⟨zeroInt n, by funext i; simp [zeroInt, smulInt]⟩
  add_mem := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨addInt x y, by funext i; simp [addInt, smulInt, Int.mul_add]⟩
  neg_mem := by
    rintro _ ⟨x, rfl⟩
    exact ⟨negInt x, by funext i; simp [negInt, smulInt, Int.mul_neg]⟩

private theorem indexEq_card (C : ModCode m n) (hm : 0 < m) :
    IndexEq C.carrier (multiples m) C.card := by
  refine ⟨C.words, rfl, fun _ hx => (C.mem_words.mp hx).1, ?_, ?_⟩
  · apply C.words_nodup.imp_of_mem
    rintro x y hx hy hne ⟨z, he⟩
    apply hne
    apply C.eq_of_words_mod (z := z) hx hy
    funext k
    have := congrFun he k
    simp only [addInt, subInt] at *
    omega
  · intro x hx
    obtain ⟨y, hy, z, rfl⟩ := C.exists_word hm hx
    exact ⟨y, hy, z, by funext k; simp only [addInt, subInt]; omega⟩

private theorem card_of_indexEq (hm : 0 < m) (h : IndexEq C.carrier D.carrier i) :
    C.card = i * (C.inter D).card := by
  refine IndexEq.unique (multiples_subgroup m n) (C.indexEq_card hm) ?_
  refine IndexEq.mul C.subgroup (C.inter D).subgroup (fun hx => hx.1) ?_
    (h.inter C.subgroup) ((C.inter D).indexEq_card hm)
  rintro _ ⟨z, rfl⟩
  exact (C.inter D).multiple_mem z

theorem indexEq_iff (C D : ModCode m n) (hm : 0 < m) :
    IndexEq C.carrier D.carrier i ↔ C.index D = i := by
  have he : ∃ j, IndexEq C.carrier D.carrier j := by
    apply IndexEq.of_cover D.subgroup C.words (fun _ hx => (C.mem_words.mp hx).1)
    intro x hx
    obtain ⟨y, hy, z, rfl⟩ := C.exists_word hm hx
    refine ⟨y, hy, ?_⟩
    rw [show subInt (addInt y (smulInt m z)) y = smulInt m z by
      funext k; simp only [addInt, subInt]; omega]
    exact D.multiple_mem z
  obtain ⟨j, hj⟩ := he
  rw [index, card_of_indexEq hm hj, Nat.mul_div_cancel _ ((C.inter D).card_pos hm)]
  exact ⟨fun h => IndexEq.unique D.subgroup hj h, fun h => h ▸ hj⟩

theorem indexEq (C D : ModCode m n) (hm : 0 < m) :
    IndexEq C.carrier D.carrier (C.index D) :=
  (C.indexEq_iff D hm).mpr rfl

theorem index_pos (C D : ModCode m n) (hm : 0 < m) : 0 < C.index D :=
  IndexEq.pos C.subgroup (C.indexEq D hm)

theorem index_eq_one_iff (C D : ModCode m n) (hm : 0 < m) : C.index D = 1 ↔ C ≤ D :=
  (C.indexEq_iff D hm).symm.trans (IndexEq.one_iff C.subgroup D.subgroup)

theorem index_self (C : ModCode m n) (hm : 0 < m) : C.index C = 1 :=
  (C.index_eq_one_iff C hm).mpr C.le_refl

theorem index_gt_one_iff (C D : ModCode m n) (hm : 0 < m) : 1 < C.index D ↔ ¬ C ≤ D := by
  rw [← C.index_eq_one_iff D hm]
  have := C.index_pos D hm
  omega

theorem index_mul_card (C D : ModCode m n) (hm : 0 < m) :
    C.index D * (C.inter D).card = C.card :=
  (card_of_indexEq hm (C.indexEq D hm)).symm

theorem index_mul_card_of_le (hm : 0 < m) (h : D ≤ C) :
    C.index D * D.card = C.card := by
  have he : C.inter D = D := le_antisymm (C.inter_le_right D) (fun hx => ⟨h hx, hx⟩)
  simpa only [he] using C.index_mul_card D hm

theorem index_mul_index (hm : 0 < m) (hd : D ≤ C) (he : E ≤ D) :
    C.index D * D.index E = C.index E := by
  apply Eq.symm
  apply (C.indexEq_iff E hm).mp
  exact IndexEq.mul C.subgroup D.subgroup hd he (C.indexEq D hm) (D.indexEq E hm)

theorem index_inter (C D : ModCode m n) (hm : 0 < m) : C.index (C.inter D) = C.index D :=
  (C.indexEq_iff _ hm).mp ((C.indexEq D hm).inter C.subgroup)

/-- The relative index depends only on the image modulo the second code. -/
theorem index_add (C D : ModCode m n) (hm : 0 < m) : (C.add D).index D = C.index D := by
  apply ((C.add D).indexEq_iff D hm).mp
  refine (C.indexEq D hm).transport D.subgroup id (C.le_add_left D)
    (fun _ _ => Iff.rfl) ?_
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact ⟨a, ha, by
    rw [show subInt (addInt a b) (id a) = b by funext k; simp only [id, addInt, subInt]; omega]
    exact hb⟩

theorem index_dvd_of_le_left (hm : 0 < m) (h : C ≤ D) (E : ModCode m n) :
    C.index E ∣ D.index E := by
  have hle : C.add E ≤ D.add E := add_le (le_trans h (D.le_add_left E)) (D.le_add_right E)
  rw [← C.index_add E hm, ← D.index_add E hm, ← index_mul_index hm hle (C.le_add_right E)]
  exact Nat.dvd_mul_left _ _

theorem index_dvd_of_le_right (hm : 0 < m) (h : C ≤ D) (E : ModCode m n) :
    E.index D ∣ E.index C := by
  have hle : E.inter C ≤ E.inter D := fun hx => ⟨hx.1, h hx.2⟩
  rw [← E.index_inter D hm, ← E.index_inter C hm,
    ← index_mul_index hm (E.inter_le_left D) hle]
  exact Nat.dvd_mul_right _ _

theorem index_eq_of_le_left (hm : 0 < m) (h : C ≤ D) (he : C.index E = D.index E) :
    C.add E = D.add E := by
  have hle : C.add E ≤ D.add E := add_le (le_trans h (D.le_add_left E)) (D.le_add_right E)
  have heq := index_mul_index hm hle (C.le_add_right E)
  rw [C.index_add E hm, D.index_add E hm, ← he] at heq
  have hi : (D.add E).index (C.add E) = 1 :=
    Nat.eq_of_mul_eq_mul_right (C.index_pos E hm) (heq.trans (Nat.one_mul _).symm)
  exact le_antisymm hle (((D.add E).index_eq_one_iff _ hm).mp hi)

theorem index_eq_of_le_right (hm : 0 < m) (h : C ≤ D) (he : E.index D = E.index C) :
    E.inter C = E.inter D := by
  have hle : E.inter C ≤ E.inter D := fun hx => ⟨hx.1, h hx.2⟩
  have heq := index_mul_index hm (E.inter_le_left D) hle
  rw [E.index_inter D hm, E.index_inter C hm, ← he] at heq
  have hi : (E.inter D).index (E.inter C) = 1 :=
    Nat.eq_of_mul_eq_mul_left (E.index_pos D hm) (heq.trans (Nat.mul_one _).symm)
  exact le_antisymm hle (((E.inter D).index_eq_one_iff _ hm).mp hi)

/-- Divisibility triangle inequality, valid even for nonsymmetric relative indices. -/
theorem index_triangle (E G F : ModCode m n) (hm : 0 < m) :
    E.index F ∣ E.index G * G.index F := by
  have h₁ := index_dvd_of_le_right hm ((E.inter G).inter_le_right F) E
  have h₂ := index_dvd_of_le_left hm (E.inter_le_right G) F
  have h₃ := index_mul_index hm (E.inter_le_left G) ((E.inter G).inter_le_left F)
  rw [E.index_inter G hm, (E.inter G).index_inter F hm] at h₃
  rw [← h₃] at h₁
  exact Nat.dvd_trans h₁ (Nat.mul_dvd_mul_left _ h₂)

end FJ.Combinatorics.PartialHadamards.ModCode
