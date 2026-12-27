import FJ.Combinatorics.PartialHadamards.PaleyFibers

/-!
# The cost of reaching a complete frame at width 28

At index 49 the 23 new row pairs leave only one antipodal pair
unoccupied in the quotient. A lost row would exceed the projection
bound. The full frame identity then excludes the missing pair.
-/

namespace FJ.Combinatorics.PartialHadamards.Paley

open FJ.Lattices.LongShadows RowClasses

variable {D : ModCode 7 28} {f z : IntVec 28} {ys : List (IntVec 28)}

private theorem cut (l : List (IntVec 28)) (h : 23 ≤ l.length) :
    ∃ ys, ys.length = 23 ∧ ys ⊆ l ∧ (signed ys).Sublist (signed l) := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases he : (a :: l).length = 23
    · exact ⟨_, he, List.Subset.refl _, List.Sublist.refl _⟩
    obtain ⟨ys, hys, hs, hp⟩ := ih (by simp only [List.length_cons] at *; omega)
    exact ⟨ys, hys, fun _ hx => List.mem_cons_of_mem _ (hs hx), (hp.cons _).cons _⟩

private theorem missing (hi : D.index C = 49) (hl : ys.length = 23)
    (hy : ys ⊆ rows D) (hp : (signed ys).Pairwise (fun x y => subInt x y ∉ C)) :
    ∃ z ∈ D, z ∉ C ∧ (signed (z :: ys)).Pairwise (fun x y => subInt x y ∉ C) := by
  obtain ⟨z, hz, h⟩ : ∃ z ∈ D, ¬ ∃ y ∈ signed ys, subInt z y ∈ C := by
    apply Classical.byContradiction
    intro hn
    have e : D.index C = (signed ys).length :=
      (D.indexEq_iff C (by decide)).mp ⟨_, rfl, signed_in_code hy, hp,
        fun z hz => Classical.byContradiction fun h => hn ⟨z, hz, h⟩⟩
    rw [hi, signed_length, hl] at e
    contradiction
  have hn : z ∉ C := by
    intro he
    apply h
    refine ⟨zeroInt 28, mem_signed.mpr (Or.inl rfl), ?_⟩
    rwa [show subInt z (zeroInt 28) = z by funext i; simp [subInt, zeroInt]]
  refine ⟨z, hz, hn, ?_⟩
  rw [signed, List.pairwise_cons, List.pairwise_cons]
  refine ⟨?_, ?_, hp⟩
  · intro y hy he
    rcases List.mem_cons.mp hy with rfl | hy
    · apply hn
      apply C.cancel_two rfl
      rwa [show smulInt 2 z = subInt z (negInt z) by
        funext i; simp only [subInt, smulInt, negInt]; omega]
    · exact h ⟨y, hy, he⟩
  · intro y hy he
    apply h
    refine ⟨negInt y, neg_mem_signed hy, ?_⟩
    rw [show subInt z (negInt y) = negInt (subInt (negInt z) y) by
      funext i; simp only [subInt, negInt]; omega]
    exact C.neg_mem he

private theorem distinct (hp : (signed ys).Pairwise (fun x y => subInt x y ∉ C)) :
    ys.Nodup ∧ ∀ x ∈ ys, x ∉ C := by
  induction ys with
  | nil => simp
  | cons a l ih =>
    rw [signed, List.pairwise_cons, List.pairwise_cons] at hp
    obtain ⟨nd, hn⟩ := ih hp.2.2
    have ha : a ∉ C := by
      intro h
      apply hp.1 (zeroInt _) (List.mem_cons_of_mem _ (mem_signed.mpr (Or.inl rfl)))
      rwa [show subInt a (zeroInt _) = a by funext i; simp [subInt, zeroInt]]
    exact ⟨List.nodup_cons.mpr ⟨fun h => hp.1 a (List.mem_cons_of_mem _
      (mem_signed.mpr (Or.inr ⟨a, h, Or.inl rfl⟩))) (by
        rw [show subInt a a = zeroInt 28 by funext i; simp [subInt, zeroInt]]
        exact C.zero_mem), nd⟩, by simpa using And.intro ha hn⟩

private theorem matrix (hD : D.IsCode) (hy : ys ⊆ rows D) (hn : ys.Nodup) :
    IsPartialHadamard ys :=
  ⟨fun _ h => (mem_rows.mp (hy h)).1.2.1, hn.imp_of_mem fun ha hb h =>
    hD.rows_orth rfl (by decide) rfl (hy ha) (hy hb) h⟩

private theorem signed_energy (l : List (IntVec 28)) (f : IntVec 28) :
    rowEnergy (signed l) f = 2 * rowEnergy l f := by
  induction l with
  | nil => simp [signed, rowEnergy, sumListInt, dotI_zero_left]
  | cons x l ih =>
    simp only [signed, rowEnergy, List.map_cons, sumListInt_cons, dotI_neg_left, Int.neg_mul_neg] at *
    omega

private def cost (r : Fin 7) : Int := if r.val = 0 ∨ r.val = 3 ∨ r.val = 4 then 0 else 64

private theorem cost_le (a : Int) (h : 4 ∣ a) : cost (mod7 a) ≤ a * a := by
  have ha : a = -4 ∨ a = 0 ∨ a = 4 ∨ a ≤ -8 ∨ 8 ≤ a := by omega
  rcases ha with rfl | rfl | rfl | ha
  · decide +kernel
  · decide +kernel
  · decide +kernel
  unfold cost
  split
  · exact int_sq_nonneg _
  · have h' := ha
    rcases h' with h' | h'
    · have := Int.mul_nonneg (show 0 ≤ -a-8 by omega) (show 0 ≤ -a+8 by omega)
      grind
    · have := Int.mul_nonneg (show 0 ≤ a-8 by omega) (show 0 ≤ a+8 by omega); grind

private theorem div_four {x : IntVec 28} (hx : IsRow D x) (hf : f ∈ rows C) :
    4 ∣ dotI x f := by
  obtain ⟨i, rfl⟩ := rows_C.mp hf
  obtain ⟨y, hy⟩ := (frame.combine_four_iff (m := 7) rfl (by decide) rfl x).mpr
    ⟨Int.dvd_trans (by decide : (4 : Int) ∣ 28) hx.mem_L.2.1, hx.mem_L.2.2⟩
  have he : U.dotI (axis i) (frame.combine x) = dotI x (frame.coordinates (axis i)) :=
    U.dotI_linComb_right _ _ _
  rw [frame_coordinates, hy, U.dotI_smul_right] at he
  exact ⟨_, he.symm⟩

private theorem retain (hD : D.IsCode) (hi : D.index C = 49) (hy : ys ⊆ rows D)
    (hm : IsPartialHadamard ys) (ht : ∀ x ∈ signed (z :: ys), x ∈ D)
    (hp : (signed (z :: ys)).Pairwise (fun x y => subInt x y ∉ C))
    (hl : (signed (z :: ys)).length = 49) : rows C ⊆ rows D := by
  intro f hf
  obtain ⟨⟨hc, hs⟩, hn⟩ := mem_rows.mp hf
  refine mem_rows.mpr ⟨⟨?_, hs⟩, hn⟩
  apply Classical.byContradiction
  intro h
  have he := uniform hD hi hc h ht hp hl cost
  have hsum : sumFinInt cost = 256 := by decide +kernel
  rw [hsum, signed, List.map_cons, List.map_cons, sumListInt_cons, sumListInt_cons] at he
  have hu (r : Fin 7) : cost r ≤ 64 := by unfold cost; split <;> decide
  have hb : sumListInt ((signed ys).map fun x => cost (mod7 (dotI x f))) ≤
      rowEnergy (signed ys) f := by
    apply Affine.sum_mono
    intro x hx
    apply cost_le
    rcases mem_signed.mp hx with rfl | ⟨y, hy', rfl | rfl⟩
    · rw [dotI_zero_left]; exact Int.dvd_zero _
    · exact div_four (mem_rows.mp (hy hy')).1 hf
    · exact div_four (mem_rows.mp (hy hy')).1.neg hf
  rw [signed_energy] at hb
  have hbe := hm.bessel (by decide) f
  rw [hs.1.dot_self] at hbe
  have h₁ := hu (mod7 (dotI z f))
  have h₂ := hu (mod7 (dotI (negInt z) f))
  omega

private theorem full_energy (hm : IsPartialHadamard ys) (hl : ys.length = 28)
    (f : IntVec 28) : rowEnergy ys f = 28 * dotI f f := by
  have col (i : Fin 28) : rowSum ys (fun x => dotI x (unitInt i)) = smulInt 28 (unitInt i) := by
    have hu : rowEnergy ys (unitInt i) = 28 := by
      unfold rowEnergy
      rw [sumListInt_map_congr ys (g := fun _ => 1) (fun x hx => by
        rw [dotI_unit_right]; exact RowProduct.sign_sq (hm.sign _ hx i)),
        Affine.sum_const, hl]; rfl
    have he := hm.projection_error (by decide) (unitInt i)
    dsimp only at he
    rw [hu, dotI_unit_left, show unitInt i i = 1 by simp [unitInt]] at he
    have hz := IntLattice.Model.ip_eq_zero (he.trans (by decide))
    funext j
    have := congrFun hz j
    simp only [subInt, zeroInt] at this
    exact (Int.sub_eq_zero.mp this).symm
  have hv : rowSum ys (fun x => dotI x f) = smulInt 28 f := by
    funext i
    have he := congrArg (fun x => dotI x f) (col i)
    rw [dotI_rowSum_left, dotI_smul_left, dotI_unit_left] at he
    unfold rowSum smulInt
    rw [← he]
    exact sumListInt_map_congr _ fun x _ => by rw [dotI_unit_right, Int.mul_comm]
  unfold rowEnergy
  rw [← dotI_rowSum_left ys (fun x => dotI x f) f, hv, dotI_smul_left]

private theorem total_energy (hD : D.IsCode) (hi : D.index C = 49) (hf : f ∈ C)
    (hne : f ∉ D) (ht : ∀ x ∈ ys, x ∈ D)
    (hp : ys.Pairwise (fun x y => subInt x y ∉ C)) (hl : ys.length = 49) :
    7 ∣ rowEnergy ys f := by
  let g : Fin 7 → Int := fun r => r.val * (r.val : Int)
  have he := uniform hD hi hf hne ht hp hl g
  have hd : (7 : Int) ∣ sumListInt (ys.map fun x =>
      dotI x f * dotI x f - g (mod7 (dotI x f))) := by
    apply Affine.sum_dvd
    intro x _
    unfold g
    rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero, mod7_val]
    exact Int.mul_emod _ _ _
  rw [sumListInt_map_sub, he] at hd
  unfold rowEnergy
  omega

private theorem exclude (hD : D.IsCode) (hi : D.index C = 49) (hl : ys.length = 23)
    (hy : ys ⊆ rows D) (hp : (signed ys).Pairwise (fun x y => subInt x y ∉ C)) :
    False := by
  obtain ⟨z, hz, hn, hp'⟩ := missing hi hl hy hp
  have ht : ∀ x ∈ signed (z :: ys), x ∈ D := by
    rw [signed]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hz
    rcases List.mem_cons.mp hx with rfl | hx
    · exact D.neg_mem hz
    exact signed_in_code hy x hx
  have hl' : (signed (z :: ys)).length = 49 := by rw [signed_length, List.length_cons, hl]
  obtain ⟨nd, hc⟩ := distinct hp
  have hs := retain hD hi hy (matrix hD hy nd) ht hp' hl'
  have hnd : (rows C ++ ys).Nodup := by
    refine List.nodup_append.mpr ⟨rows_nodup _, nd, ?_⟩
    intro x hx y hy he
    subst y
    exact hc x hy (mem_rows.mp hx).1.1
  obtain ⟨f, hf, he⟩ : ∃ f ∈ C, ¬ (7 : Int) ∣ dotI z f := by
    apply Classical.byContradiction
    intro h
    apply hn
    apply code_C.mem_iff.mpr
    intro f hf
    exact Classical.byContradiction fun e => h ⟨f, hf, e⟩
  have hne : f ∉ D := fun h => he (hD.orth hz h)
  have hpfull := matrix hD (List.append_subset.mpr ⟨hs, hy⟩) hnd
  have e := full_energy hpfull (by rw [List.length_append, ← ModCode.t, t_C, hl]) f
  have ec : (7 : Int) ∣ rowEnergy (rows C) f :=
    Affine.sum_dvd _ _ fun _ hx => Int.dvd_trans
      (code_C.orth (mem_rows.mp hx).1.1 hf) (Int.dvd_mul_right _ _)
  have ea := total_energy hD hi hf hne ht hp' hl'
  rw [signed_energy] at ea
  unfold rowEnergy at e ec ea
  rw [List.map_append, sumListInt_append] at e
  rw [List.map_cons, sumListInt_cons] at ea
  have hm : mod7 (2 * (dotI z f * dotI z f)) = 0 := by
    rw [mod7_zero]
    omega
  rw [mod7_mul, mod7_mul] at hm
  have hw : ∀ r : Fin 7, mod7 2 * (r * r) = 0 → r = 0 := by decide +kernel
  exact he (Int.dvd_iff_emod_eq_zero.mpr (mod7_zero.mp (hw _ hm)))

/-- Even allowing losses of old rows, a full code costs at least three indices of seven. -/
theorem completion_cost {D : ModCode 7 28} (hD : D.IsCode) (ht : D.t = 28) :
    7^3 ≤ C.index D := by
  have hb := loss_bound hD
  rw [ModCode.index_symm (by decide) code_C.selfDual hD.selfDual] at hb ⊢
  by_cases h : 3 ≤ FJ.Lattices.LongShadows.Ω (D.index C)
  · rw [ModCode.index_prime_pow D C Local.prime]
    exact Nat.pow_le_pow_right (by decide) h
  have hi : D.index C = 49 := by
    have e := ModCode.index_prime_pow D C Local.prime
    have h' : FJ.Lattices.LongShadows.Ω (D.index C) = 0 ∨
        FJ.Lattices.LongShadows.Ω (D.index C) = 1 ∨
        FJ.Lattices.LongShadows.Ω (D.index C) = 2 := by omega
    rcases h' with h' | h' | h' <;> rw [h'] at e
    · rw [Nat.pow_zero] at e; omega
    · rw [Nat.pow_one] at e; omega
    · exact e
  obtain ⟨l, hy, hp, hc⟩ := frame.loss_reps rfl (by decide) rfl no_roots hD
  rw [← C_eq] at hp hc
  rw [t_C, ht] at hc
  obtain ⟨ys, hl, hs, hs'⟩ := cut l (by omega)
  exact (exclude hD hi hl (hs.trans hy) (hp.sublist hs')).elim

end FJ.Combinatorics.PartialHadamards.Paley
