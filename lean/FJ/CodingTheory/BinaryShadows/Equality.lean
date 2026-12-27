import FJ.CodingTheory.BinaryShadows.Characters
import FJ.CodingTheory.BinaryShadows.Uniqueness

/-!
Equality classifications for Theorem A (sharp length bound) and Theorem B (covering radius)
via Section 3 (character-sum decomposition), Section 4 (disjoint 7-element blocks and Golay
uniqueness), and Section 5 (recognizing the farthest coset via triples).
-/
namespace FJ.BinaryShadows

open Classical
noncomputable section

variable {n : Nat}

/-! ### Part 1: Reduction of an arbitrary self-dual code (`reducedCode`) -/

/-- Coordinates not appearing in any weight-2 codeword. -/
def retainedIdx (C : Code n) : List (Fin n) :=
  indices (fun i => ∀ c, C c → weight c = 2 → c i = false)

theorem retainedIdx_length (C : Code n) : (retainedIdx C).length = reducedLength C := rfl

theorem mem_retainedIdx {C : Code n} {i : Fin n} :
    i ∈ retainedIdx C ↔ ∀ c, C c → weight c = 2 → c i = false :=
  mem_indices

/-- Embedding of retained coordinates into `Fin n`. -/
def retainedPos (C : Code n) (j : Fin (reducedLength C)) : Fin n :=
  (retainedIdx C)[j.val]'j.isLt

theorem retainedPos_mem (C : Code n) (j : Fin (reducedLength C)) :
    retainedPos C j ∈ retainedIdx C :=
  List.getElem_mem j.isLt

private theorem nodup_getElem_inj {α : Type _} {l : List α} (hnd : l.Nodup)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (heq : l[i]'hi = l[j]'hj) : i = j := by
  induction l generalizing i j with
  | nil => exact (Nat.not_lt_zero i hi).elim
  | cons a l ih =>
    obtain ⟨hanl, hlnd⟩ := List.nodup_cons.mp hnd
    cases i <;> cases j
    · rfl
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
      exact (hanl (heq ▸ List.getElem_mem _)).elim
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
      exact (hanl (heq.symm ▸ List.getElem_mem _)).elim
    · exact congrArg Nat.succ (ih hlnd _ _ heq)

theorem retainedPos_inj (C : Code n) {j₁ j₂ : Fin (reducedLength C)}
    (h : retainedPos C j₁ = retainedPos C j₂) : j₁ = j₂ :=
  Fin.ext (nodup_getElem_inj (nodup_indices _) j₁.isLt j₂.isLt h)

/-- Restrict a word of length `n` to the retained coordinates of `C`. -/
def restrictRetained (C : Code n) (x : Word n) : Word (reducedLength C) :=
  fun j => x (retainedPos C j)

/-- The reduced code `C_red` obtained by deleting all repetition pairs (weight-2 supports). -/
def reducedCode (C : Code n) : Code (reducedLength C) :=
  fun y => ∃ x, C x ∧ y = restrictRetained C x

private theorem weight_eq_two_exists {c : Word n} (hw : weight c = 2) :
    ∃ i j : Fin n, i ≠ j ∧ c = unit i ⊞ unit j := by
  have hne : c ≠ zero n := weight_pos_iff.mp (by omega)
  obtain ⟨i, hi⟩ := exists_true_of_ne_zero hne
  have hex_j : ∃ j : Fin n, j ≠ i ∧ c j = true := by
    apply Classical.byContradiction
    intro hno
    have h1 : weight c = 1 := by
      unfold weight
      rw [size_eq (q := fun a => a = i) (fun a =>
        ⟨fun ha => Classical.byContradiction fun hne' => hno ⟨a, hne', ha⟩,
         by rintro rfl; exact hi⟩), size_single]
    omega
  obtain ⟨j, hji, hj⟩ := hex_j
  refine ⟨i, j, Ne.symm hji, ?_⟩
  funext a
  by_cases hai : a = i
  · subst hai; simp [hi, unit, hji]
  · by_cases haj : a = j
    · subst haj; simp [hj, unit, Ne.symm hji]
    · have hca : c a = false := by
        apply Bool.eq_false_iff.mpr
        intro ha
        have h2 : size (fun b => b = i ∨ b = j) = 2 := by
          rw [size_split (p := fun b => b = i) (q := fun b => b = j) (fun _ => Iff.rfl)
            (by rintro _ rfl h; exact hji h.symm), size_single, size_single]
        have hle : size (fun b => b = i ∨ b = j) + size (fun b => b = a) ≤ weight c :=
          size_disjoint (by rintro _ (rfl | rfl) <;> assumption) (by rintro _ rfl; exact ha)
            (by rintro _ (rfl | rfl) h; exact hai h.symm; exact haj h.symm)
        rw [h2, size_single] at hle; omega
      simp [hca, unit, Ne.symm hai, Ne.symm haj]

private theorem weight_unit_pair {i j : Fin n} (hne : i ≠ j) :
    weight (unit i ⊞ unit j) = 2 := by
  unfold weight
  rw [size_eq (q := fun a => a = i ∨ a = j) (fun a => by
    simp only [plus_apply, unit]
    by_cases h1 : i = a <;> by_cases h2 : j = a
    · subst h1; exact (hne h2.symm).elim
    · subst h1; simp [h2]
    · subst h2; simp [h1]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]),
    size_split (p := fun a => a = i) (q := fun a => a = j) (fun _ => Iff.rfl)
      (by rintro _ rfl h; exact hne h),
    size_single, size_single]

private theorem deleted_unique_pair {C : Code n} (h : SelfDual C) {i : Fin n}
    (hdel : i ∉ retainedIdx C) :
    ∃ j : Fin n, j ≠ i ∧ C (unit i ⊞ unit j) ∧
      ∀ j' : Fin n, j' ≠ i → C (unit i ⊞ unit j') → j' = j := by
  have hex : ∃ c, C c ∧ weight c = 2 ∧ c i = true := by
    apply Classical.byContradiction
    intro hno
    apply hdel
    rw [mem_retainedIdx]
    intro c hc hw
    exact Bool.eq_false_iff.mpr fun hci => hno ⟨c, hc, hw, hci⟩
  obtain ⟨c, hc, hw, hci⟩ := hex
  obtain ⟨a, b, hab, rfl⟩ := weight_eq_two_exists hw
  have hiab : i = a ∨ i = b := by
    simp only [plus_apply, unit] at hci
    by_cases h1 : a = i
    · exact Or.inl h1.symm
    · by_cases h2 : b = i
      · exact Or.inr h2.symm
      · simp [h1, h2] at hci
  have hex_j : ∃ j : Fin n, j ≠ i ∧ C (unit i ⊞ unit j) := by
    rcases hiab with rfl | rfl
    · exact ⟨b, Ne.symm hab, hc⟩
    · exact ⟨a, hab, by rwa [plus_comm] at hc⟩
  obtain ⟨j, hji, hcij⟩ := hex_j
  refine ⟨j, hji, hcij, fun j' hj'i hcij' => ?_⟩
  apply Classical.byContradiction
  intro hne
  have horth := (h _).mp hcij _ hcij'
  rw [dot_add, dot_unit, dot_unit, plus_apply, plus_apply] at horth
  have h1 : unit i i = true := by simp [unit]
  have h2 : unit j' i = false := by simp [unit, hj'i]
  have h3 : unit i j = false := by simp [unit, Ne.symm hji]
  have h4 : unit j' j = false := by simp [unit, hne]
  rw [h1, h2, h3, h4] at horth
  exact Bool.noConfusion horth

/-- Partner of a deleted coordinate in its unique repetition pair (identity on retained coords). -/
private def pairOf {C : Code n} (h : SelfDual C) (i : Fin n) : Fin n :=
  if hd : i ∉ retainedIdx C then Classical.choose (deleted_unique_pair h hd) else i

private theorem pairOf_spec {C : Code n} (h : SelfDual C) {i : Fin n} (hd : i ∉ retainedIdx C) :
    pairOf h i ≠ i ∧ C (unit i ⊞ unit (pairOf h i)) ∧
    pairOf h i ∉ retainedIdx C ∧ pairOf h (pairOf h i) = i := by
  have h1 := Classical.choose_spec (deleted_unique_pair h hd)
  have hne : pairOf h i ≠ i := by unfold pairOf; rw [dif_pos hd]; exact h1.1
  have hmem : C (unit i ⊞ unit (pairOf h i)) := by unfold pairOf; rw [dif_pos hd]; exact h1.2.1
  have hdel2 : pairOf h i ∉ retainedIdx C := by
    intro hret
    have h0 := (mem_retainedIdx.mp hret) _ hmem (weight_unit_pair (Ne.symm hne))
    simp [plus_apply, unit, Ne.symm hne] at h0
  have h2 := Classical.choose_spec (deleted_unique_pair h hdel2)
  have hmem' : C (unit (pairOf h i) ⊞ unit i) := by rwa [plus_comm]
  have hinv : pairOf h (pairOf h i) = i := by
    have := h2.2.2 i (Ne.symm hne) hmem'
    change (if hd' : pairOf h i ∉ retainedIdx C then Classical.choose (deleted_unique_pair h hd') else pairOf h i) = i
    rw [dif_pos hdel2]; exact this.symm
  exact ⟨hne, hmem, hdel2, hinv⟩

private theorem pairOf_eq_of_mem {C : Code n} (h : SelfDual C) {c : Word n} (hc : C c)
    {i : Fin n} (hd : i ∉ retainedIdx C) : c i = c (pairOf h i) := by
  have hpair := (pairOf_spec h hd).2.1
  have horth := (h _).mp hpair c hc
  rw [dot_add, dot_unit, dot_unit] at horth
  cases h1 : c i <;> cases h2 : c (pairOf h i) <;> simp [h1, h2] at horth ⊢

/-- A predicate with a fixed-point-free involution has even size, split equally by `<`. -/
private theorem size_half_of_invol {p : Fin n → Prop} (f : Fin n → Fin n)
    (hf : ∀ i, p i → p (f i) ∧ f i ≠ i ∧ f (f i) = i) :
    size p = 2 * size (fun i => p i ∧ i.val < (f i).val) := by
  have hsplit : size p =
      size (fun i => p i ∧ i.val < (f i).val) + size (fun i => p i ∧ (f i).val < i.val) := by
    apply size_split
    · intro i
      constructor
      · intro hp
        have hne : f i ≠ i := (hf i hp).2.1
        have hv : (f i).val ≠ i.val := fun he => hne (Fin.ext he)
        by_cases hlt : i.val < (f i).val
        · exact Or.inl ⟨hp, hlt⟩
        · exact Or.inr ⟨hp, by omega⟩
      · rintro (h | h) <;> exact h.1
    · intro i ha hb; omega
  have hle1 : size (fun i => p i ∧ i.val < (f i).val) ≤ size (fun i => p i ∧ (f i).val < i.val) := by
    apply size_inject f
    · rintro i ⟨hp, hlt⟩
      exact ⟨(hf i hp).1, by rw [(hf i hp).2.2]; exact hlt⟩
    · intro i j hi hj heq
      have := congrArg f heq
      rwa [(hf i hi.1).2.2, (hf j hj.1).2.2] at this
  have hle2 : size (fun i => p i ∧ (f i).val < i.val) ≤ size (fun i => p i ∧ i.val < (f i).val) := by
    apply size_inject f
    · rintro i ⟨hp, hlt⟩
      exact ⟨(hf i hp).1, by rw [(hf i hp).2.2]; exact hlt⟩
    · intro i j hi hj heq
      have := congrArg f heq
      rwa [(hf i hi.1).2.2, (hf j hj.1).2.2] at this
  omega

/-- Size of a predicate restricted to retained coordinates equals its size via `retainedPos`. -/
private theorem size_retained_eq (C : Code n) (p : Fin n → Prop) :
    size (fun i => i ∈ retainedIdx C ∧ p i) =
    size (fun j : Fin (reducedLength C) => p (retainedPos C j)) := by
  have hperm : ((indices fun j : Fin (reducedLength C) => p (retainedPos C j)).map (retainedPos C)).Perm
      (indices fun i => i ∈ retainedIdx C ∧ p i) := by
    have hnd : ((indices fun j : Fin (reducedLength C) => p (retainedPos C j)).map (retainedPos C)).Nodup := by
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp_of_mem (fun _ _ hne he => hne (retainedPos_inj C he)) (nodup_indices _)
    apply (List.perm_ext_iff_of_nodup hnd (nodup_indices _)).mpr
    intro i
    rw [List.mem_map, mem_indices]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rw [mem_indices] at hj
      exact ⟨retainedPos_mem C j, hj⟩
    · rintro ⟨hret, hp⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hret
      exact ⟨⟨k, hk⟩, mem_indices.mpr hp, rfl⟩
  have := hperm.length_eq
  rw [List.length_map] at this
  exact this.symm

/-- For `u, v` invariant under `pairOf` on deleted coords, `dot u v` depends only on retained coords. -/
private theorem dot_restrictRetained_of_inv {C : Code n} (h : SelfDual C) {u v : Word n}
    (hu : ∀ i, i ∉ retainedIdx C → u i = u (pairOf h i))
    (hv : ∀ i, i ∉ retainedIdx C → v i = v (pairOf h i)) :
    dot u v = dot (restrictRetained C u) (restrictRetained C v) := by
  have hsplit : size (fun i => u i = true ∧ v i = true) =
      size (fun i => i ∈ retainedIdx C ∧ (u i = true ∧ v i = true)) +
      size (fun i => i ∉ retainedIdx C ∧ u i = true ∧ v i = true) := by
    apply size_split
    · intro i
      by_cases hret : i ∈ retainedIdx C <;> simp [hret]
    · intro i ha hb; exact hb.1 ha.1
  have heven : size (fun i => i ∉ retainedIdx C ∧ u i = true ∧ v i = true) =
      2 * size (fun i => (i ∉ retainedIdx C ∧ u i = true ∧ v i = true) ∧ i.val < (pairOf h i).val) := by
    apply size_half_of_invol (pairOf h)
    rintro i ⟨hd, hui, hvi⟩
    have hs := pairOf_spec h hd
    exact ⟨⟨hs.2.2.1, by rw [← hu i hd]; exact hui, by rw [← hv i hd]; exact hvi⟩, hs.1, hs.2.2.2⟩
  unfold dot
  rw [hsplit, size_retained_eq C (fun i => u i = true ∧ v i = true), heven]
  congr 2
  unfold restrictRetained
  omega

/-- Zeroing out deleted coordinates of any codeword stays inside a self-dual code. -/
private theorem zero_deleted_mem {C : Code n} (h : SelfDual C) {c : Word n} (hc : C c) :
    C (fun i => if i ∈ retainedIdx C then c i else false) := by
  let c' : Word n := fun i => if i ∈ retainedIdx C then c i else false
  apply (h c').mpr
  intro y hy
  have hc'_inv : ∀ i, i ∉ retainedIdx C → c' i = c' (pairOf h i) := fun i hd => by
    have hd2 := (pairOf_spec h hd).2.2.1
    simp [c', hd, hd2]
  have hy_inv : ∀ i, i ∉ retainedIdx C → y i = y (pairOf h i) := fun i hd => pairOf_eq_of_mem h hy hd
  have hc_inv : ∀ i, i ∉ retainedIdx C → c i = c (pairOf h i) := fun i hd => pairOf_eq_of_mem h hc hd
  rw [dot_restrictRetained_of_inv h hc'_inv hy_inv]
  have hres : restrictRetained C c' = restrictRetained C c := by
    funext j; simp [restrictRetained, c', retainedPos_mem C j]
  rw [hres, ← dot_restrictRetained_of_inv h hc_inv hy_inv]
  exact (h c).mp hc y hy

theorem reducedCode_selfDual {C : Code n} (h : SelfDual C) : SelfDual (reducedCode C) := by
  intro z
  constructor
  · rintro ⟨x, hx, rfl⟩ w ⟨y, hy, rfl⟩
    rw [← dot_restrictRetained_of_inv h (u := x) (v := y) (fun i hd => pairOf_eq_of_mem h hx hd)
      (fun i hd => pairOf_eq_of_mem h hy hd)]
    exact (h x).mp hx y hy
  · intro horth
    -- Extend `z` by `false` on deleted coordinates
    let x : Word n := fun i =>
      if hm : i ∈ retainedIdx C then
        z ⟨(retainedIdx C).idxOf i, List.idxOf_lt_length_of_mem hm⟩
      else false
    have hres : restrictRetained C x = z := by
      funext j
      unfold restrictRetained x
      rw [dif_pos (retainedPos_mem C j)]
      congr 1
      apply retainedPos_inj C
      unfold retainedPos
      exact List.getElem_idxOf (List.idxOf_lt_length_of_mem (retainedPos_mem C j))
    have hx_inv : ∀ i, i ∉ retainedIdx C → x i = x (pairOf h i) := fun i hd => by
      have hd2 := (pairOf_spec h hd).2.2.1
      simp [x, hd, hd2]
    have hxC : C x := by
      apply (h x).mpr
      intro y hy
      rw [dot_restrictRetained_of_inv h (u := x) (v := y) hx_inv (fun i hd => pairOf_eq_of_mem h hy hd), hres]
      exact horth (restrictRetained C y) ⟨y, hy, rfl⟩
    exact ⟨x, hxC, hres.symm⟩

theorem reducedCode_reduced {C : Code n} (h : SelfDual C) :
    ∀ y, reducedCode C y → weight y ≠ 2 := by
  rintro y ⟨c, hc, rfl⟩ hw2
  let c' : Word n := fun i => if i ∈ retainedIdx C then c i else false
  have hc' : C c' := zero_deleted_mem h hc
  have hwc' : weight c' = weight (restrictRetained C c) := by
    unfold weight
    rw [size_eq (q := fun i => i ∈ retainedIdx C ∧ c i = true) (fun i => by
      by_cases hm : i ∈ retainedIdx C <;> simp [c', hm])]
    exact size_retained_eq C (fun i => c i = true)
  rw [hw2] at hwc'
  have hne : restrictRetained C c ≠ zero (reducedLength C) := weight_pos_iff.mp (by omega)
  obtain ⟨j, hj⟩ := exists_true_of_ne_zero hne
  have hret := retainedPos_mem C j
  have h0 := (mem_retainedIdx.mp hret) c' hc' hwc'
  have h1 : c' (retainedPos C j) = true := by simp [c', hret]; exact hj
  rw [h0] at h1; exact Bool.noConfusion h1

/-- Reduction preserves the shadow minimum shift `n - 2 * s(C) = len(C_red) - 2 * s(C_red)`. -/
theorem reducedCode_shadow_iff {C : Code n} (h : SelfDual C) {k : Nat} :
    (∀ x, Shadow C x → n ≤ 2 * weight x + 8 * k) ↔
    (∀ z, Shadow (reducedCode C) z → reducedLength C ≤ 2 * weight z + 8 * k) := by
  have hdel_split : size (fun i => i ∉ retainedIdx C) + reducedLength C = n := by
    have h1 := size_compl (fun i : Fin n => i ∈ retainedIdx C)
    have h2 : size (fun i : Fin n => i ∈ retainedIdx C) = reducedLength C := by
      unfold reducedLength retainedIdx
      exact size_eq fun i => mem_indices
    omega
  constructor
  · intro hC z hz
    -- Lift `z` to a shadow word `x` of `C` with exactly one `true` on each deleted pair.
    let x : Word n := fun i =>
      if hm : i ∈ retainedIdx C then
        z ⟨(retainedIdx C).idxOf i, List.idxOf_lt_length_of_mem hm⟩
      else decide (i.val < (pairOf h i).val)
    have hres_x : restrictRetained C x = z := by
      funext j
      unfold restrictRetained x
      rw [dif_pos (retainedPos_mem C j)]
      congr 1
      apply retainedPos_inj C
      unfold retainedPos
      exact List.getElem_idxOf (List.idxOf_lt_length_of_mem (retainedPos_mem C j))
    have hx_wt : reducedLength C + 2 * weight x = n + 2 * weight z := by
      have hsplit : weight x =
          size (fun i => i ∈ retainedIdx C ∧ x i = true) +
          size (fun i => i ∉ retainedIdx C ∧ x i = true) := by
        apply size_split
        · intro i; by_cases hm : i ∈ retainedIdx C <;> simp [hm]
        · intro i ha hb; exact hb.1 ha.1
      have hret_wt : size (fun i => i ∈ retainedIdx C ∧ x i = true) = weight z := by
        rw [size_retained_eq C (fun i => x i = true)]
        change weight (restrictRetained C x) = weight z
        rw [hres_x]
      have hdel_wt : size (fun i => i ∉ retainedIdx C) =
          2 * size (fun i => i ∉ retainedIdx C ∧ x i = true) := by
        have hsub : size (fun i => i ∉ retainedIdx C ∧ x i = true) =
            size (fun i => i ∉ retainedIdx C ∧ i.val < (pairOf h i).val) :=
          size_eq fun i => by by_cases hm : i ∈ retainedIdx C <;> simp [x, hm]
        rw [hsub]
        exact size_half_of_invol (pairOf h) (fun i hd => by
          have hs := pairOf_spec h hd; exact ⟨hs.2.2.1, hs.1, hs.2.2.2⟩)
      omega
    have hx_shad : Shadow C x := by
      intro c hc
      let c_ret : Word n := fun i => if i ∈ retainedIdx C then c i else false
      let c_del : Word n := fun i => if i ∈ retainedIdx C then false else c i
      have hc_split : c = c_ret ⊞ c_del := by
        funext i; by_cases hm : i ∈ retainedIdx C <;> simp [c_ret, c_del, hm]
      have hc_ret_mem : C c_ret := zero_deleted_mem h hc
      have hret_wt : weight c_ret = weight (restrictRetained C c) := by
        unfold weight
        rw [size_eq (q := fun i => i ∈ retainedIdx C ∧ c i = true) (fun i => by
          by_cases hm : i ∈ retainedIdx C <;> simp [c_ret, hm])]
        exact size_retained_eq C (fun i => c i = true)
      have hdot_ret : dot x c_ret = dot z (restrictRetained C c) := by
        unfold dot
        congr 3
        rw [size_eq (q := fun i => i ∈ retainedIdx C ∧ (x i = true ∧ c i = true)) (fun i => by
          by_cases hm : i ∈ retainedIdx C <;> simp [c_ret, hm]),
          size_retained_eq C (fun i => x i = true ∧ c i = true)]
        exact size_eq fun j => by
          have hxj : x (retainedPos C j) = z j := congrFun hres_x j
          simp [restrictRetained, hxj]
      have hdel_even : weight c_del =
          2 * size (fun i => (i ∉ retainedIdx C ∧ c i = true) ∧ i.val < (pairOf h i).val) := by
        unfold weight
        rw [size_eq (q := fun i => i ∉ retainedIdx C ∧ c i = true) (fun i => by
          by_cases hm : i ∈ retainedIdx C <;> simp [c_del, hm])]
        exact size_half_of_invol (pairOf h) (fun i ⟨hd, hci⟩ => by
          have hs := pairOf_spec h hd
          exact ⟨⟨hs.2.2.1, by rw [← pairOf_eq_of_mem h hc hd]; exact hci⟩, hs.1, hs.2.2.2⟩)
      have hdot_del : dot x c_del = decide (weight c_del / 2 % 2 = 1) := by
        unfold dot
        rw [size_eq (q := fun i => (i ∉ retainedIdx C ∧ c i = true) ∧ i.val < (pairOf h i).val) (fun i => by
          by_cases hm : i ∈ retainedIdx C <;> simp [c_del, x, hm, and_comm])]
        rw [hdel_even]
        congr 2; omega
      have hwt_sum : weight c = weight c_ret + weight c_del := by
        unfold weight
        apply size_split
        · intro i; by_cases hm : i ∈ retainedIdx C <;> simp [c_ret, c_del, hm]
        · intro i ha hb; by_cases hm : i ∈ retainedIdx C <;> simp [c_ret, c_del, hm] at ha hb
      have hev1 : weight c_ret % 2 = 0 := h.even hc_ret_mem
      have hev2 : weight c_del % 2 = 0 := by omega
      rw [hc_split, dot_add_right, hdot_ret, hdot_del, hz _ ⟨c, hc, rfl⟩, ← hret_wt, ← hc_split, hwt_sum]
      generalize weight c_ret = a at hev1 ⊢
      generalize weight c_del = b at hev2 ⊢
      cases ha : decide (a / 2 % 2 = 1) <;> cases hb : decide (b / 2 % 2 = 1) <;>
        simp only [decide_eq_true_eq, decide_eq_false_iff_not] at ha hb <;>
        (first | exact (decide_eq_true (by omega)).symm | exact (decide_eq_false (by omega)).symm)
    have hbound := hC x hx_shad
    omega
  · intro hR x hx
    let z := restrictRetained C x
    have hz_shad : Shadow (reducedCode C) z := by
      rintro w ⟨c, hc, rfl⟩
      let c_ret : Word n := fun i => if i ∈ retainedIdx C then c i else false
      have hc_ret_mem : C c_ret := zero_deleted_mem h hc
      have hdot_eq : dot z (restrictRetained C c) = dot x c_ret := by
        unfold dot
        congr 3
        rw [size_eq (q := fun i => i ∈ retainedIdx C ∧ (x i = true ∧ c i = true)) (fun i => by
          by_cases hm : i ∈ retainedIdx C <;> simp [c_ret, hm]),
          size_retained_eq C (fun i => x i = true ∧ c i = true)]
        rfl
      have hwt_eq : weight (restrictRetained C c) = weight c_ret := by
        unfold weight
        rw [size_eq (q := fun i => i ∈ retainedIdx C ∧ c i = true) (fun i => by
          by_cases hm : i ∈ retainedIdx C <;> simp [c_ret, hm]),
          size_retained_eq C (fun i => c i = true)]
        rfl
      rw [hdot_eq, hwt_eq]
      exact hx c_ret hc_ret_mem
    have hx_wt : reducedLength C + 2 * weight x = n + 2 * weight z := by
      have hsplit : weight x =
          size (fun i => i ∈ retainedIdx C ∧ x i = true) +
          size (fun i => i ∉ retainedIdx C ∧ x i = true) := by
        apply size_split
        · intro i; by_cases hm : i ∈ retainedIdx C <;> simp [hm]
        · intro i ha hb; exact hb.1 ha.1
      have hret_wt : size (fun i => i ∈ retainedIdx C ∧ x i = true) = weight z :=
        size_retained_eq C (fun i => x i = true)
      have hx_flip : ∀ i, i ∉ retainedIdx C → x (pairOf h i) = !x i := by
        intro i hd
        have hs := pairOf_spec h hd
        have hsd := hx _ hs.2.1
        rw [weight_unit_pair (Ne.symm hs.1), dot_add_right, dot_comm x, dot_unit, dot_comm x, dot_unit] at hsd
        cases h1 : x i <;> cases h2 : x (pairOf h i) <;> simp [h1, h2] at hsd ⊢
      have hdel_split2 : size (fun i => i ∉ retainedIdx C) =
          size (fun i => i ∉ retainedIdx C ∧ x i = true) +
          size (fun i => i ∉ retainedIdx C ∧ x i = false) := by
        apply size_split
        · intro i; cases x i <;> simp
        · intro i ha hb; rw [ha.2] at hb; exact Bool.noConfusion hb.2
      have hle1 : size (fun i => i ∉ retainedIdx C ∧ x i = true) ≤
          size (fun i => i ∉ retainedIdx C ∧ x i = false) := by
        apply size_inject (pairOf h)
        · rintro i ⟨hd, hxi⟩
          exact ⟨(pairOf_spec h hd).2.2.1, by rw [hx_flip i hd, hxi]; rfl⟩
        · intro i j hi hj heq
          have := congrArg (pairOf h) heq
          rwa [(pairOf_spec h hi.1).2.2.2, (pairOf_spec h hj.1).2.2.2] at this
      have hle2 : size (fun i => i ∉ retainedIdx C ∧ x i = false) ≤
          size (fun i => i ∉ retainedIdx C ∧ x i = true) := by
        apply size_inject (pairOf h)
        · rintro i ⟨hd, hxi⟩
          exact ⟨(pairOf_spec h hd).2.2.1, by rw [hx_flip i hd, hxi]; rfl⟩
        · intro i j hi hj heq
          have := congrArg (pairOf h) heq
          rwa [(pairOf_spec h hi.1).2.2.2, (pairOf_spec h hj.1).2.2.2] at this
      omega
    have hbound := hR z hz_shad
    omega

/-! ### Part 2: Self-contained shadow minimizer existence -/

theorem exists_shadow_min {C : Code n} (h : SelfDual C) :
    ∃ x, Shadow C x ∧ ∀ y, Shadow C y → weight x ≤ weight y := by
  have hhalf_add : ∀ x y, C x → C y →
      decide (weight (x ⊞ y) / 2 % 2 = 1) =
      (decide (weight x / 2 % 2 = 1) ^^ decide (weight y / 2 % 2 = 1)) := by
    intro x y hx hy
    have h1 := weight_add_linear x y
    have h2 := (h x).mp hx y hy
    have h3 := h.even hx
    have h4 := h.even hy
    simp only [dot, decide_eq_false_iff_not] at h2
    generalize size (fun i => x i = true ∧ y i = true) = s at h1 h2
    generalize weight x = wx at h1 h3
    generalize weight y = wy at h1 h4
    generalize weight (x ⊞ y) = wxy at h1
    cases ha : decide (wx / 2 % 2 = 1) <;> cases hb : decide (wy / 2 % 2 = 1) <;>
      simp only [decide_eq_true_eq, decide_eq_false_iff_not] at ha hb <;>
      (first | exact decide_eq_true (by omega) | exact decide_eq_false (by omega))
  obtain ⟨x0, hx0⟩ := extend_functional h.linear (fun c => decide (weight c / 2 % 2 = 1)) hhalf_add
  have descend : ∀ (x : Word n), Shadow C x →
      ∃ z, Shadow C z ∧ ∀ y, Shadow C y → weight z ≤ weight y := by
    intro x hx
    induction e : weight x using Nat.strongRecOn generalizing x with
    | ind m ih =>
      by_cases good : ∀ y, Shadow C y → m ≤ weight y
      · exact ⟨x, hx, by rw [e]; exact good⟩
      have low : ∃ y, Shadow C y ∧ weight y < m :=
        Classical.byContradiction fun k => good fun y hy =>
          Nat.le_of_not_gt fun lt => k ⟨y, hy, lt⟩
      obtain ⟨y, hy, lt⟩ := low
      exact ih (weight y) lt y hy rfl
  exact descend x0 hx0

/-! ### Part 3: Helper lemmas for subspace direct sums and coordinate spaces -/

private theorem dim_coord_space (p : Fin n → Prop) :
    dim (fun v : Word n => ∀ i, ¬p i → v i = false) = size p := by
  let S : Code n := fun v => ∀ i, ¬p i → v i = false
  have hS : Linear S := ⟨fun _ _ => rfl, fun hx hy i hnp => by
    rw [plus_apply, hx i hnp, hy i hnp]; rfl⟩
  let idx := indices p
  have hbij : card S = card (fun _ : Word (size p) => True) := by
    apply card_biject
      (fun v => fun j : Fin (size p) => v (idx[j.val]'j.isLt))
      (fun w => fun i : Fin n =>
        if hm : i ∈ idx then w ⟨idx.idxOf i, List.idxOf_lt_length_of_mem hm⟩ else false)
    · intro _ _; trivial
    · intro w _ i hnp
      have hnm : i ∉ idx := fun hm => hnp (mem_indices.mp hm)
      simp [hnm]
    · intro v hv
      funext i
      by_cases hm : i ∈ idx
      · simp only [dif_pos hm]
        congr 1
        exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hm)
      · simp only [dif_neg hm]
        exact (hv i fun hp => hm (mem_indices.mpr hp)).symm
    · intro w _
      funext j
      have hmem : idx[j.val]'j.isLt ∈ idx := List.getElem_mem j.isLt
      simp only [dif_pos hmem]
      congr 1
      apply Fin.ext
      exact nodup_getElem_inj (nodup_indices p) _ j.isLt
        (List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem))
  apply dim_unique hS
  rw [hbij, card_all]

/-- Extract `dim U = 4` basis map `Word 4 → Word r` for a 4-dimensional subspace `U`. -/
private theorem exists_iso4 {r : Nat} {U : Code r} (hU : Linear U) (hd : dim U = 4) :
    ∃ (f : Word 4 → Word r),
      (∀ x y, f (x ⊞ y) = f x ⊞ f y) ∧
      (∀ x, U (f x)) ∧
      (∀ u, U u → ∃ x, f x = u) ∧
      (∀ x, f x = zero r → x = zero 4) := by
  obtain ⟨p, b, _, hplen, hkill, hbU, hdiag⟩ := exists_pivot_basis hU
  have hplen4 : p.length = 4 := by omega
  let b4 : Fin 4 → Word r := fun t => b ⟨t.val, by omega⟩
  have hb4U : ∀ t : Fin 4, U (b4 t) := fun t => hbU ⟨t.val, by omega⟩
  have hdiag4 : ∀ t s : Fin 4, b4 t (p[s.val]'(by omega)) = decide (t = s) := by
    intro t s
    have h1 := hdiag ⟨t.val, by omega⟩ ⟨s.val, by omega⟩
    have hiff : (⟨t.val, by omega⟩ : Fin p.length) = ⟨s.val, by omega⟩ ↔ t = s := by
      constructor
      · intro h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro h; exact Fin.ext (by simpa using congrArg Fin.val h)
    simpa [b4, hiff] using h1
  let f (x : Word 4) : Word r :=
    (if x 0 then b4 0 else zero r) ⊞
    (if x 1 then b4 1 else zero r) ⊞
    (if x 2 then b4 2 else zero r) ⊞
    (if x 3 then b4 3 else zero r)
  have hf_add : ∀ x y, f (x ⊞ y) = f x ⊞ f y := by
    intro x y
    have hterm : ∀ (a b : Bool) (v : Word r),
        (if (a ^^ b) = true then v else zero r) =
        (if a = true then v else zero r) ⊞ (if b = true then v else zero r) := by
      intro a b v; cases a <;> cases b <;> simp [plus_self, zero_plus, plus_zero]
    have hx : ∀ a0 b0 a1 b1 a2 b2 a3 b3 : Bool,
        ((a0 ^^ b0) ^^ (a1 ^^ b1) ^^ (a2 ^^ b2) ^^ (a3 ^^ b3)) =
        ((a0 ^^ a1 ^^ a2 ^^ a3) ^^ (b0 ^^ b1 ^^ b2 ^^ b3)) := by decide
    change ((if (x 0 ^^ y 0) = true then b4 0 else zero r) ⊞
      (if (x 1 ^^ y 1) = true then b4 1 else zero r) ⊞
      (if (x 2 ^^ y 2) = true then b4 2 else zero r) ⊞
      (if (x 3 ^^ y 3) = true then b4 3 else zero r)) =
      (((if x 0 = true then b4 0 else zero r) ⊞
        (if x 1 = true then b4 1 else zero r) ⊞
        (if x 2 = true then b4 2 else zero r) ⊞
        (if x 3 = true then b4 3 else zero r)) ⊞
       ((if y 0 = true then b4 0 else zero r) ⊞
        (if y 1 = true then b4 1 else zero r) ⊞
        (if y 2 = true then b4 2 else zero r) ⊞
        (if y 3 = true then b4 3 else zero r)))
    rw [hterm, hterm, hterm, hterm]
    funext i; simp only [plus_apply]
    exact hx _ _ _ _ _ _ _ _
  have hf_mem : ∀ x, U (f x) := by
    intro x
    have m0 : U (if x 0 then b4 0 else zero r) := by cases x 0 <;> simp [hU.zero_mem, hb4U 0]
    have m1 : U (if x 1 then b4 1 else zero r) := by cases x 1 <;> simp [hU.zero_mem, hb4U 1]
    have m2 : U (if x 2 then b4 2 else zero r) := by cases x 2 <;> simp [hU.zero_mem, hb4U 2]
    have m3 : U (if x 3 then b4 3 else zero r) := by cases x 3 <;> simp [hU.zero_mem, hb4U 3]
    exact hU.add_mem (hU.add_mem (hU.add_mem m0 m1) m2) m3
  have hf_piv : ∀ (x : Word 4) (s : Fin 4), f x (p[s.val]'(by omega)) = x s := by
    intro x s
    have e0 : (if x 0 then b4 0 else zero r) (p[s.val]'(by omega)) =
        if s = 0 then x 0 else false := by
      cases x 0
      · simp [zero]
      · simp only [↓reduceIte, hdiag4 0 s]; by_cases h : s = 0 <;> simp [h, Ne.symm]
    have e1 : (if x 1 then b4 1 else zero r) (p[s.val]'(by omega)) =
        if s = 1 then x 1 else false := by
      cases x 1
      · simp [zero]
      · simp only [↓reduceIte, hdiag4 1 s]; by_cases h : s = 1 <;> simp [h, Ne.symm]
    have e2 : (if x 2 then b4 2 else zero r) (p[s.val]'(by omega)) =
        if s = 2 then x 2 else false := by
      cases x 2
      · simp [zero]
      · simp only [↓reduceIte, hdiag4 2 s]; by_cases h : s = 2 <;> simp [h, Ne.symm]
    have e3 : (if x 3 then b4 3 else zero r) (p[s.val]'(by omega)) =
        if s = 3 then x 3 else false := by
      cases x 3
      · simp [zero]
      · simp only [↓reduceIte, hdiag4 3 s]; by_cases h : s = 3 <;> simp [h, Ne.symm]
    change ((((if x 0 then b4 0 else zero r) (p[s.val]'(by omega)) ^^
      (if x 1 then b4 1 else zero r) (p[s.val]'(by omega))) ^^
      (if x 2 then b4 2 else zero r) (p[s.val]'(by omega))) ^^
      (if x 3 then b4 3 else zero r) (p[s.val]'(by omega))) = x s
    rw [e0, e1, e2, e3]
    rcases s with ⟨sv, hsv⟩
    match sv with
    | 0 => simp | 1 => simp | 2 => simp | 3 => simp
  have hf_inj : ∀ x, f x = zero r → x = zero 4 := by
    intro x hx
    funext s
    have := congrFun hx (p[s.val]'(by omega))
    rwa [hf_piv x s] at this
  have hf_surj : ∀ u, U u → ∃ x, f x = u := by
    intro u hu
    let x : Word 4 := fun s => u (p[s.val]'(by omega))
    refine ⟨x, ?_⟩
    have hcut : cut U p (f x ⊞ u) := by
      refine ⟨hU.add_mem (hf_mem x) hu, ?_⟩
      intro a ha
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ha
      have hidx4 : idx < 4 := by omega
      rw [plus_apply, hf_piv x ⟨idx, hidx4⟩]
      exact Bool.xor_self _
    have h0 := hkill _ hcut
    have := congrArg (· ⊞ u) h0
    rwa [plus_assoc, plus_self, plus_zero, zero_plus] at this
  exact ⟨f, hf_add, hf_mem, hf_surj, hf_inj⟩

/-- Given `Us` in direct sum (`dim (sumSubList Us) = (Us.map dim).sum`), we can assemble a single
linear functional on `sumSubList Us` from arbitrary linear functionals on each `U ∈ Us`. -/
private theorem sumSubList_glue_functional {r : Nat} :
    ∀ (Us : List (Code r)),
      (∀ U ∈ Us, Linear U) →
      dim (sumSubList Us) = (Us.map dim).sum →
      ∀ (fs : Fin Us.length → Word r → Bool),
      (∀ b : Fin Us.length, ∀ u v, Us[b.val] u → Us[b.val] v → fs b (u ⊞ v) = (fs b u ^^ fs b v)) →
      ∃ g : Word r → Bool,
        (∀ u v, sumSubList Us u → sumSubList Us v → g (u ⊞ v) = (g u ^^ g v)) ∧
        (∀ b : Fin Us.length, ∀ u, Us[b.val] u → g u = fs b u) := by
  intro Us
  induction Us with
  | nil =>
    intro _ _ _ _
    exact ⟨fun _ => false, fun _ _ _ _ => rfl, fun b => (Nat.not_lt_zero b.val b.isLt).elim⟩
  | cons U Us ih =>
    intro hL hdim fs hfs
    have hU := hL U List.mem_cons_self
    have hUs : ∀ W ∈ Us, Linear W := fun W hW => hL W (List.mem_cons_of_mem U hW)
    have hSUs := linear_sumSubList hUs
    obtain ⟨hdisj, hdim_tail⟩ := sumSubList_direct_head U Us hU hUs (by simpa using hdim)
    let fs_tail : Fin Us.length → Word r → Bool := fun b => fs ⟨b.val + 1, Nat.succ_lt_succ b.isLt⟩
    have hfs_tail : ∀ b : Fin Us.length, ∀ u v, Us[b.val] u → Us[b.val] v →
        fs_tail b (u ⊞ v) = (fs_tail b u ^^ fs_tail b v) := fun b u v hu hv =>
      hfs ⟨b.val + 1, Nat.succ_lt_succ b.isLt⟩ u v hu hv
    obtain ⟨gtail, hgtail_lin, hgtail_eq⟩ := ih hUs hdim_tail fs_tail hfs_tail
    obtain ⟨x, hx⟩ := extend_functional hU (fs ⟨0, Nat.zero_lt_succ _⟩)
      (hfs ⟨0, Nat.zero_lt_succ _⟩)
    obtain ⟨y, hy⟩ := extend_functional hSUs gtail hgtail_lin
    obtain ⟨z, hzU, hzUs⟩ := glue_characters hU hSUs hdisj x y
    refine ⟨dot z, fun u v _ _ => dot_add_right _ u v, ?_⟩
    rintro ⟨b, hb⟩ u hu
    cases b with
    | zero => exact (hzU u hu).trans (hx u hu)
    | succ i =>
      have hi := Nat.lt_of_succ_lt_succ hb
      have hsum : sumSubList Us u := mem_sumSubList hUs (List.getElem_mem hi) hu
      exact (hzUs u hsum).trans ((hy u hsum).trans (hgtail_eq ⟨i, hi⟩ u hu))

/-- Pairwise disjointness of subspaces in a direct sum list. -/
private theorem sumSubList_pairwise_disjoint {r : Nat} :
    ∀ (Us : List (Code r)),
      (∀ U ∈ Us, Linear U) →
      dim (sumSubList Us) = (Us.map dim).sum →
      ∀ (b₁ b₂ : Fin Us.length), b₁ ≠ b₂ → ∀ u, Us[b₁.val] u → Us[b₂.val] u → u = zero r := by
  intro Us
  induction Us with
  | nil => intro _ _ b₁; exact (Nat.not_lt_zero b₁.val b₁.isLt).elim
  | cons U Us ih =>
    intro hL hdim b₁ b₂ hne u hu₁ hu₂
    have hU := hL U List.mem_cons_self
    have hUs : ∀ W ∈ Us, Linear W := fun W hW => hL W (List.mem_cons_of_mem U hW)
    obtain ⟨hdisj, hdim_tail⟩ := sumSubList_direct_head U Us hU hUs (by simpa using hdim)
    have mem_tail : ∀ (idx : Fin Us.length), Us[idx.val] u → sumSubList Us u := by
      exact fun idx hu => mem_sumSubList hUs (List.getElem_mem idx.isLt) hu
    rcases b₁ with ⟨i₁, hi₁⟩
    rcases b₂ with ⟨i₂, hi₂⟩
    cases i₁ with
    | zero =>
      cases i₂ with
      | zero => exact (hne rfl).elim
      | succ j₂ => exact hdisj u hu₁ (mem_tail ⟨j₂, Nat.lt_of_succ_lt_succ hi₂⟩ hu₂)
    | succ j₁ =>
      cases i₂ with
      | zero => exact hdisj u hu₂ (mem_tail ⟨j₁, Nat.lt_of_succ_lt_succ hi₁⟩ hu₁)
      | succ j₂ =>
        have hne' : (⟨j₁, Nat.lt_of_succ_lt_succ hi₁⟩ : Fin Us.length) ≠ ⟨j₂, Nat.lt_of_succ_lt_succ hi₂⟩ :=
          fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this ⊢; omega))
        exact ih hUs hdim_tail ⟨j₁, Nat.lt_of_succ_lt_succ hi₁⟩ ⟨j₂, Nat.lt_of_succ_lt_succ hi₂⟩ hne' u hu₁ hu₂

/-! ### Part 4: Simplex block decomposition at equality (`22 * weight x = 7 * n`) -/

private theorem simplex_block_decomposition {C : Code n} (h : SelfDual C)
    (red : ∀ c, C c → weight c ≠ 2) {x : Word n}
    (least : ∀ c, C c → weight x ≤ weight (x ⊞ c))
    (heq : 22 * weight x = 7 * n) :
    ∃ (k : Nat) (_ : n = 22 * k) (blockP : Fin k → Fin 15 → Fin n),
      weight x = 7 * k ∧
      (∀ b j, x (blockP b j) = false) ∧
      (∀ b₁ j₁ b₂ j₂, blockP b₁ j₁ = blockP b₂ j₂ → b₁ = b₂ ∧ j₁ = j₂) ∧
      (∀ i, x i = false → ∃ b j, blockP b j = i) ∧
      (∀ v : Word n, cut C (indices fun i => x i = true) v ↔
        (∀ i, x i = true → v i = false) ∧
        (∀ b : Fin k, Simplex4 (fun j => v (blockP b j)))) := by
  let k := n / 22
  have hn : n = 22 * k := by omega
  have hwx : weight x = 7 * k := by omega
  let W := indices (fun i => x i = true)
  let P := indices (fun i => x i = false)
  let D := cut C W
  have hDlin : Linear D := h.linear.cut W
  have hWlen : W.length = 7 * k := hwx
  have hPlen : P.length = 15 * k := by
    have hcompl := size_compl (fun i : Fin n => x i = true)
    have hPeq : size (fun i : Fin n => x i = false) = size (fun i : Fin n => ¬x i = true) :=
      size_eq fun i => by cases x i <;> simp
    change weight x + size (fun i : Fin n => ¬x i = true) = n at hcompl
    change size (fun i : Fin n => x i = false) = 15 * k
    omega
  -- `cut C P = {zero n}` by leader property
  have hcutP : ∀ c, cut C P c → c = zero n := by
    intro c ⟨hc, hcP⟩
    have hle := least c hc
    have hadd := weight_add_linear x c
    have hov : size (fun i => x i = true ∧ c i = true) = weight c := by
      unfold weight
      apply size_eq; intro i
      constructor
      · exact And.right
      · intro hci
        refine ⟨?_, hci⟩
        cases hxi : x i
        · have := hcP i (mem_indices.mpr hxi); rw [this] at hci; exact Bool.noConfusion hci
        · rfl
    rw [hov] at hadd
    have hw0 : weight c = 0 := by omega
    exact Classical.byContradiction fun hne => by
      have := weight_pos_iff.mpr hne; omega
  -- Compute `dim D = 4 * k` via Grassmann on `C` and `S_W = {v | ∀ i, x i = false → v i = false}`
  let S_W : Code n := fun v => ∀ i, x i = false → v i = false
  have hSWlin : Linear S_W := ⟨fun _ _ => rfl, fun hu hv i hi => by
    rw [plus_apply, hu i hi, hv i hi]; rfl⟩
  have hdimSW : dim S_W = 7 * k := by
    have h1 := dim_coord_space (fun i : Fin n => x i = true)
    have heqSW : S_W = (fun v : Word n => ∀ i, ¬(x i = true) → v i = false) := by
      funext v; apply propext; constructor
      · intro hv i hi; exact hv i (Bool.eq_false_iff.mpr hi)
      · intro hv i hi; exact hv i (by simp [hi])
    rw [heqSW, h1]; exact hwx
  have hdimC : dim C = 11 * k := by
    have h2 := h.two_mul_dim; omega
  have hinter0 : dim (interSub C S_W) = 0 := by
    apply (dim_eq_zero_iff (h.linear.interSub hSWlin)).mpr
    intro c ⟨hcC, hcSW⟩
    exact hcutP c ⟨hcC, fun i hi => hcSW i (mem_indices.mp hi)⟩
  have hdim_add : dim (addSub C S_W) = 18 * k := by
    have hg := dim_addSub_add_dim_interSub h.linear hSWlin
    omega
  have hD_perp : ∀ v, D v ↔ perp (addSub C S_W) v := by
    intro v
    constructor
    · rintro ⟨hvC, hvW⟩ z ⟨c, w, hcC, hwSW, rfl⟩
      rw [dot_add_right, (h v).mp hvC c hcC, Bool.false_xor]
      unfold dot
      rw [size_empty (fun i ⟨hvi, hwi⟩ => by
        cases hxi : x i
        · rw [hwSW i hxi] at hwi; exact Bool.noConfusion hwi
        · rw [hvW i (mem_indices.mpr hxi)] at hvi; exact Bool.noConfusion hvi)]
      rfl
    · intro hp
      refine ⟨(h v).mpr fun c hc => hp c ⟨c, zero n, hc, hSWlin.zero_mem, by simp⟩, fun i hi => ?_⟩
      have hxi : x i = true := mem_indices.mp hi
      have hui : S_W (unit i) := fun j hj => by
        have hne : i ≠ j := fun he => by subst he; rw [hxi] at hj; exact Bool.noConfusion hj
        simp [unit, hne]
      have hd := hp (unit i) ⟨zero n, unit i, h.linear.zero_mem, hui, by simp⟩
      rwa [dot_comm, dot_unit] at hd
  have hdimD : dim D = 4 * k := by
    have hp := dim_add_dim_perp (h.linear.addSub hSWlin)
    have hDeq : dim D = dim (perp (addSub C S_W)) :=
      dim_unique hDlin (by rw [card_eq hD_perp, card_eq_pow_dim (Linear.perp _)])
    omega
  -- Every `i` with `x i = false` is active in `D` (otherwise `h.extend` produces a weight-2 word!)
  have hactD : ∀ i, activeW D i ↔ x i = false := by
    intro i
    constructor
    · rintro ⟨c, hcD, hci⟩
      cases hxi : x i
      · rfl
      · have := hcD.2 i (mem_indices.mpr hxi); rw [this] at hci; exact Bool.noConfusion hci
    · intro hxi
      apply Classical.byContradiction
      intro hna
      obtain ⟨c, hcC, hce⟩ := h.extend W (unit i) (fun y hy => by
        rw [dot_unit]
        exact Bool.eq_false_iff.mpr fun hyi => hna ⟨y, hy, hyi⟩)
      have heq_f : ∀ a, x a = false → c a = decide (i = a) := fun a ha =>
        hce a (fun hm => by have := mem_indices.mp hm; rw [ha] at this; exact Bool.noConfusion this)
      have hci : c i = true := by simp [heq_f i hxi]
      have hwt_c : weight c = size (fun a => x a = true ∧ c a = true) + 1 := by
        rw [← size_single i]
        apply size_split
        · intro a
          cases ha : x a
          · simp [heq_f a ha]; exact eq_comm
          · simp only [true_and]
            constructor
            · intro hca; exact Or.inl hca
            · rintro (hca | rfl)
              · exact hca
              · rw [hxi] at ha; exact Bool.noConfusion ha
        · intro a ha hb; subst hb; rw [hxi] at ha; exact Bool.noConfusion ha.1
      have hle := least c hcC
      have hadd := weight_add_linear x c
      have hev := h.even hcC
      have hw2 : weight c = 2 := by omega
      exact red c hcC hw2
  -- Every codeword of `D` has weight `≤ 8 * k`
  have hmaxD : ∀ v, D v → weight v ≤ 8 * k := by
    intro v hvD
    have hlow := least _ (h.linear.add_mem hvD.1 h.one)
    have hrw : x ⊞ (v ⊞ one n) = (x ⊞ v) ⊞ one n := by funext i; simp [plus_apply]
    rw [hrw] at hlow
    have hcomp : weight ((x ⊞ v) ⊞ one n) + weight (x ⊞ v) = n := by
      have ha := weight_add_linear (x ⊞ v) (one n)
      have h1 : weight (one n) = n := by simpa [weight, one] using (size_all (n := n))
      rw [h1, size_eq (q := fun i => (x ⊞ v) i = true) (fun _ => by simp [one])] at ha
      unfold weight at *; omega
    have hadd := weight_add_linear x v
    rw [size_empty (fun i ⟨hxi, hvi⟩ => by
      have := hvD.2 i (mem_indices.mpr hxi); rw [this] at hvi; exact Bool.noConfusion hvi)] at hadd
    omega
  -- Column representation of `D` (`dim D = 4 * k`)
  obtain ⟨col, hcol_mem, hcol_surj, hcol_inj⟩ := column_representation hDlin
  have hcol_zero : ∀ i, x i = true → col i = zero (dim D) := by
    intro i hxi
    funext j
    have hv := hcol_mem (unit j)
    have h0 := hv.2 i (mem_indices.mpr hxi)
    dsimp only at h0
    rwa [dot_unit] at h0
  have hcol_ne_zero : ∀ i, x i = false → col i ≠ zero (dim D) := by
    intro i hxi h0
    obtain ⟨v, hvD, hvi⟩ := (hactD i).mpr hxi
    obtain ⟨lam, rfl⟩ := hcol_surj v hvD
    dsimp only at hvi
    rw [h0, dot_zero_right] at hvi
    exact Bool.noConfusion hvi
  -- Multiplicity function `a : Word (dim D) → Int`
  let a : Word (dim D) → Int := fun u =>
    if u = zero (dim D) then 0 else (size (fun i : Fin n => x i = false ∧ col i = u) : Int)
  have ha0 : a (zero (dim D)) = 0 := by simp [a]
  have ha_nonneg : ∀ u, 0 ≤ a u := fun u => by
    unfold a; split
    · exact Int.le_refl 0
    · exact Int.natCast_nonneg _
  have ha_ne_iff : ∀ u, a u ≠ 0 ↔ ∃ i : Fin n, x i = false ∧ col i = u := by
    intro u
    unfold a
    by_cases hu0 : u = zero (dim D)
    · subst hu0; simp only [↓reduceIte, ne_eq, not_true_eq_false, false_iff]
      rintro ⟨i, hxi, hci⟩; exact hcol_ne_zero i hxi hci
    · simp only [hu0, ↓reduceIte, ne_eq, Int.natCast_eq_zero]
      constructor
      · intro hpos; exact size_pos.mp (by omega)
      · intro hex; have := size_pos.mpr hex; omega
  -- `span (a ≠ 0) = Top`
  have hVtop : Linear (fun _ : Word (dim D) => True) := ⟨trivial, fun _ _ => trivial⟩
  have hspan_top : ∀ u : Word (dim D), True ↔ span (fun z => a z ≠ 0) u := by
    have hperp0 : ∀ lam : Word (dim D), perp (span (fun z => a z ≠ 0)) lam → lam = zero (dim D) := by
      intro lam hlam
      apply hcol_inj lam
      intro i
      cases hxi : x i
      · exact hlam (col i) (span.mem ((ha_ne_iff (col i)).mpr ⟨i, hxi, rfl⟩))
      · rw [hcol_zero i hxi, dot_zero_right]
    have hdim_p : dim (perp (span (fun z => a z ≠ 0))) = 0 :=
      (dim_eq_zero_iff (Linear.perp _)).mpr hperp0
    have hdim_sp : dim (span (fun z => a z ≠ 0)) = dim D := by
      have hp := dim_add_dim_perp (linear_span (fun z => a z ≠ 0))
      omega
    have heq := eq_of_sub_dim_eq (linear_span (fun z => a z ≠ 0)) hVtop (fun _ _ => trivial)
      (by rw [hdim_sp, dim_top])
    intro u; exact (heq u).symm
  -- Double-counting helper: `sumInt (fun u => a u * g u) = listSumInt (P.map (fun i => g (col i)))`
  have hsum_col : ∀ g : Word (dim D) → Int,
      sumInt (fun u => a u * g u) = listSumInt (P.map (fun i => g (col i))) := by
    intro g
    have go : ∀ (l : List (Fin n)),
        sumInt (fun u => (if u = zero (dim D) then 0 else ((l.filter fun i => decide (col i = u)).length : Int)) * g u) =
        listSumInt (l.map fun i => if col i = zero (dim D) then 0 else g (col i)) := by
      intro l
      induction l with
      | nil =>
        simp only [List.filter_nil, List.length_nil, Int.ofNat_zero, ite_self, Int.zero_mul,
          List.map_nil, listSumInt_nil]
        exact sumInt_of_eq_zero fun _ => rfl
      | cons i l ih =>
        simp only [List.filter_cons, List.map_cons, listSumInt_cons, ← ih]
        have hstep : ∀ u : Word (dim D),
            (if u = zero (dim D) then 0 else (((if decide (col i = u) = true then i :: List.filter (fun j => decide (col j = u)) l else List.filter (fun j => decide (col j = u)) l).length) : Int)) * g u =
            (if u = zero (dim D) then 0 else ((l.filter fun j => decide (col j = u)).length : Int)) * g u +
            (if u = col i then (if col i = zero (dim D) then 0 else g (col i)) else 0) := by
          intro u
          by_cases hiu : col i = u
          · subst hiu
            by_cases h0 : col i = zero (dim D)
            · simp [h0]
            · simp only [h0, ↓reduceIte, decide_true, List.length_cons, Int.natCast_add,
                Int.ofNat_one, Int.add_mul, Int.one_mul]
          · have hne : u ≠ col i := Ne.symm hiu
            simp [hiu, hne]
        rw [sumInt_congr hstep, sumInt_add, sumInt_single, Int.add_comm]
    have h1 := go P
    have h2 : sumInt (fun u => a u * g u) =
        sumInt (fun u => (if u = zero (dim D) then 0 else ((P.filter fun i => decide (col i = u)).length : Int)) * g u) := by
      apply sumInt_congr
      intro u
      by_cases hu0 : u = zero (dim D)
      · simp [a, hu0]
      · simp only [a, hu0, ↓reduceIte]
        congr 2
        unfold size P indices
        rw [List.filter_filter]
        apply congrArg List.length
        apply List.filter_congr
        intro i _
        by_cases h1' : x i = false <;> by_cases h2' : col i = u <;> simp [h1', h2']
    rw [h2, h1]
    congr 1
    apply List.map_congr_left
    intro i hi
    have hxi : x i = false := mem_indices.mp hi
    simp [hcol_ne_zero i hxi]
  -- Evaluate `sumInt a = 15 * k` and `charSum a lam = 15 * k - 2 * weight (fun i => dot lam (col i))`
  have hsum_a : sumInt a = (15 * k : Int) := by
    have h1 := hsum_col (fun _ => (1 : Int))
    simp only [Int.mul_one] at h1
    rw [h1]
    have hones : ∀ l : List (Fin n), listSumInt (l.map fun _ => (1 : Int)) = (l.length : Int) := by
      intro l; induction l with
      | nil => rfl
      | cons _ l ih => simp only [List.map_cons, listSumInt_cons, List.length_cons, ih]; omega
    rw [hones P, hPlen]; omega
  have hchar_ge : ∀ lam : Word (dim D), -(k : Int) ≤ charSum a lam := by
    intro lam
    unfold charSum
    rw [hsum_col (fun u => bsign (dot lam u))]
    have hbs : ∀ l : List (Fin n),
        listSumInt (l.map fun i => bsign (dot lam (col i))) =
        (l.length : Int) - 2 * ((l.filter fun i => dot lam (col i)).length : Int) := by
      intro l
      induction l with
      | nil => rfl
      | cons i l ih =>
        simp only [List.map_cons, listSumInt_cons, List.length_cons, List.filter_cons, ih]
        cases dot lam (col i) <;> simp [bsign] <;> omega
    rw [hbs P, hPlen]
    have hfilt : (P.filter fun i => dot lam (col i)).length = weight (fun i => dot lam (col i)) := by
      unfold weight size P indices
      rw [List.filter_filter]
      apply congrArg List.length
      apply List.filter_congr
      intro i _
      cases hxi : x i
      · simp [hxi]
      · simp [hxi, hcol_zero i hxi, dot_zero_right]
    rw [hfilt]
    have hle := hmaxD _ (hcol_mem lam)
    omega
  -- Apply `excess_bound` to get `card (a ≠ 0) ≥ 15 * k`, forcing `card = 15 * k` and `a = 1` on `a ≠ 0`.
  have hge15k : 15 * k ≤ card (fun u => a u ≠ 0) := by
    have hb := excess_bound hVtop a ha0 (fun _ _ => trivial) hspan_top hchar_ge
    rw [dim_top] at hb
    omega
  have hind_a : (card (fun u => a u ≠ 0) : Int) = sumInt (fun u => if a u ≠ 0 then (1 : Int) else 0) := by
    rw [← sumInt_indicator (fun u => a u ≠ 0)]
    exact sumInt_congr fun u => by by_cases h' : a u ≠ 0 <;> simp [h']
  have hle15k : (card (fun u => a u ≠ 0) : Int) ≤ sumInt a := by
    rw [hind_a]
    have hle_sum : ∀ l : List (Word (dim D)),
        listSumInt (l.map fun u => if a u ≠ 0 then (1 : Int) else 0) ≤ listSumInt (l.map a) := by
      intro l
      induction l with
      | nil => exact Int.le_refl 0
      | cons u l ih =>
        simp only [List.map_cons, listSumInt_cons]
        have h0 := ha_nonneg u
        split <;> omega
    exact hle_sum (allWords (dim D))
  have hcardA : card (fun u => a u ≠ 0) = 15 * k := by omega
  have ha1 : ∀ u, a u ≠ 0 → a u = 1 := by
    intro u hu
    apply Classical.byContradiction
    intro hne1
    have hge2 : 2 ≤ a u := by have := ha_nonneg u; omega
    have hdiff_ge1 : (1 : Int) ≤ sumInt (fun z => a z - if a z ≠ 0 then 1 else 0) := by
      have hterm : ∀ z, 0 ≤ a z - (if a z ≠ 0 then (1 : Int) else 0) := fun z => by
        have := ha_nonneg z; split <;> omega
      have hge_single : ∀ (l : List (Word (dim D))), u ∈ l →
          (a u - (if a u ≠ 0 then (1 : Int) else 0)) ≤
          listSumInt (l.map fun z => a z - if a z ≠ 0 then 1 else 0) := by
        intro l
        induction l with
        | nil => intro h; exact (List.not_mem_nil h).elim
        | cons z l ih =>
          intro hmem
          simp only [List.map_cons, listSumInt_cons]
          have hnn_l : 0 ≤ listSumInt (l.map fun w => a w - if a w ≠ 0 then 1 else 0) := by
            clear ih hmem
            induction l with
            | nil => exact Int.le_refl 0
            | cons w l ihw =>
              simp only [List.map_cons, listSumInt_cons]
              have := hterm w; omega
          rcases List.mem_cons.mp hmem with rfl | hml
          · omega
          · have := hterm z; have := ih hml; omega
      have h1 := hge_single (allWords (dim D)) (mem_allWords u)
      rw [if_pos hu] at h1
      change (1 : Int) ≤ listSumInt ((allWords (dim D)).map fun z => a z - if a z ≠ 0 then 1 else 0)
      omega
    have hdiff_eq : sumInt (fun z => a z - if a z ≠ 0 then 1 else 0) =
        sumInt a - (card (fun z => a z ≠ 0) : Int) := by
      rw [hind_a]
      have go : ∀ l : List (Word (dim D)),
          listSumInt (l.map fun z => a z - if a z ≠ 0 then (1 : Int) else 0) =
          listSumInt (l.map a) - listSumInt (l.map fun z => if a z ≠ 0 then (1 : Int) else 0) := by
        intro l; induction l with
        | nil => rfl
        | cons z l ih => simp only [List.map_cons, listSumInt_cons, ih]; omega
      exact go (allWords (dim D))
    rw [hdiff_eq, hsum_a, hcardA] at hdiff_ge1
    omega
  -- Apply `excess_equality` to decompose `Word (dim D)` into `k` 4-dim subspaces `Us`.
  obtain ⟨Us, hUs_len, hUs_prop, hUs_A, hUs_sum, hUs_dim⟩ :=
    excess_equality k hVtop a ha0 (fun _ _ => trivial) hspan_top ha1
      (by rw [dim_top, hdimD]) hcardA hchar_ge
  have hUs_lin : ∀ U ∈ Us, Linear U := fun U hU => (hUs_prop U hU).1
  have hUs_map_dim : (Us.map dim).sum = 4 * k := by
    have go : ∀ (L : List (Code (dim D))), (∀ U ∈ L, dim U = 4) → (L.map dim).sum = 4 * L.length := by
      intro L
      induction L with
      | nil => intro _; rfl
      | cons U L ih =>
        intro h4
        simp only [List.map_cons, List.sum_cons, List.length_cons, h4 U List.mem_cons_self,
          ih fun W hW => h4 W (List.mem_cons_of_mem U hW)]
        omega
    rw [go Us (fun U hU => (hUs_prop U hU).2.1), hUs_len]
  have hUs_direct : dim (sumSubList Us) = (Us.map dim).sum := by rw [hUs_dim, hUs_map_dim]
  -- Pick a 4-dim isomorphism `iso b : Word 4 → Word (dim D)` for each `b : Fin k`
  have hex_iso : ∀ b : Fin k, ∃ (f : Word 4 → Word (dim D)),
      (∀ x y, f (x ⊞ y) = f x ⊞ f y) ∧
      (∀ x, (Us[b.val]'(by omega)) (f x)) ∧
      (∀ u, (Us[b.val]'(by omega)) u → ∃ x, f x = u) ∧
      (∀ x, f x = zero (dim D) → x = zero 4) := fun b =>
    exists_iso4 (hUs_prop _ (List.getElem_mem (by omega))).1
      (hUs_prop _ (List.getElem_mem (by omega))).2.1
  let iso : Fin k → Word 4 → Word (dim D) := fun b => Classical.choose (hex_iso b)
  have hiso_add : ∀ b x y, iso b (x ⊞ y) = iso b x ⊞ iso b y := fun b => (Classical.choose_spec (hex_iso b)).1
  have hiso_mem : ∀ (b : Fin k) x, (Us[b.val]'(by omega)) (iso b x) := fun b => (Classical.choose_spec (hex_iso b)).2.1
  have hiso_surj : ∀ (b : Fin k) u, (Us[b.val]'(by omega)) u → ∃ x, iso b x = u := fun b => (Classical.choose_spec (hex_iso b)).2.2.1
  have hiso_inj0 : ∀ b x, iso b x = zero (dim D) → x = zero 4 := fun b => (Classical.choose_spec (hex_iso b)).2.2.2
  have hiso_inj : ∀ b x y, iso b x = iso b y → x = y := by
    intro b x y he
    have h0 := hiso_inj0 b (x ⊞ y) (by rw [hiso_add, he, plus_self])
    have := congrArg (· ⊞ y) h0; rwa [plus_assoc, plus_self, plus_zero, zero_plus] at this
  -- `col` is injective on `P = {i | x i = false}` because `a = 1` on `a ≠ 0`.
  have hcol_inj_P : ∀ i₁ i₂, x i₁ = false → x i₂ = false → col i₁ = col i₂ → i₁ = i₂ := by
    intro i₁ i₂ hx₁ hx₂ hceq
    have ha_ne : a (col i₁) ≠ 0 := (ha_ne_iff (col i₁)).mpr ⟨i₁, hx₁, rfl⟩
    have ha_eq1 := ha1 (col i₁) ha_ne
    have hne0 := hcol_ne_zero i₁ hx₁
    simp only [a, hne0, ↓reduceIte] at ha_eq1
    have hsz1 : size (fun i : Fin n => x i = false ∧ col i = col i₁) = 1 := by omega
    apply Classical.byContradiction
    intro hne
    have hle := size_disjoint (p := fun i => i = i₁) (q := fun i => i = i₂)
      (r := fun i => x i = false ∧ col i = col i₁)
      (by rintro _ rfl; exact ⟨hx₁, rfl⟩)
      (by rintro _ rfl; exact ⟨hx₂, hceq.symm⟩)
      (by rintro _ rfl h; exact hne h)
    rw [size_single, size_single, hsz1] at hle; omega
  -- Define `blockP b j` as the unique `i` with `x i = false ∧ col i = iso b (label j)`.
  have hex_blockP : ∀ (b : Fin k) (j : Fin 15), ∃ i : Fin n, x i = false ∧ col i = iso b (label j) := by
    intro b j
    have hne0 : iso b (label j) ≠ zero (dim D) := fun h0 =>
      label_ne_zero j (hiso_inj0 b (label j) h0)
    have ha_ne : a (iso b (label j)) ≠ 0 :=
      (hUs_A _).mpr ⟨Us[b.val]'(by omega), List.getElem_mem (by omega), hiso_mem b (label j), hne0⟩
    exact (ha_ne_iff _).mp ha_ne
  let blockP : Fin k → Fin 15 → Fin n := fun b j => Classical.choose (hex_blockP b j)
  have hblockP_x : ∀ b j, x (blockP b j) = false := fun b j => (Classical.choose_spec (hex_blockP b j)).1
  have hblockP_col : ∀ b j, col (blockP b j) = iso b (label j) := fun b j => (Classical.choose_spec (hex_blockP b j)).2
  have hblockP_inj : ∀ b₁ j₁ b₂ j₂, blockP b₁ j₁ = blockP b₂ j₂ → b₁ = b₂ ∧ j₁ = j₂ := by
    intro b₁ j₁ b₂ j₂ he
    have hceq : iso b₁ (label j₁) = iso b₂ (label j₂) := by
      rw [← hblockP_col b₁ j₁, ← hblockP_col b₂ j₂, he]
    have hb : b₁ = b₂ := by
      apply Classical.byContradiction
      intro hneb
      have hne' : (⟨b₁.val, by omega⟩ : Fin Us.length) ≠ ⟨b₂.val, by omega⟩ :=
        fun h => hneb (Fin.ext (by simpa using congrArg Fin.val h))
      have h0 := sumSubList_pairwise_disjoint Us hUs_lin hUs_direct
        ⟨b₁.val, by omega⟩ ⟨b₂.val, by omega⟩ hne' (iso b₁ (label j₁))
        (hiso_mem b₁ (label j₁)) (hceq ▸ hiso_mem b₂ (label j₂))
      exact label_ne_zero j₁ (hiso_inj0 b₁ (label j₁) h0)
    subst hb
    exact ⟨rfl, label_inj (hiso_inj b₁ _ _ hceq)⟩
  have hblockP_surj : ∀ i, x i = false → ∃ b j, blockP b j = i := by
    intro i hxi
    have ha_ne : a (col i) ≠ 0 := (ha_ne_iff (col i)).mpr ⟨i, hxi, rfl⟩
    obtain ⟨U, hUm, huU, hu0⟩ := (hUs_A (col i)).mp ha_ne
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hUm
    have hidxk : idx < k := by omega
    obtain ⟨w, hw⟩ := hiso_surj ⟨idx, hidxk⟩ (col i) huU
    have hw0 : w ≠ zero 4 := fun h => hu0 (by rw [← hw, h, show iso ⟨idx, hidxk⟩ (zero 4) = zero (dim D) from by
      have := hiso_add ⟨idx, hidxk⟩ (zero 4) (zero 4); simpa using this])
    obtain ⟨j, rfl⟩ := label_surj hw0
    exact ⟨⟨idx, hidxk⟩, j, hcol_inj_P _ _ (hblockP_x ⟨idx, hidxk⟩ j) hxi ((hblockP_col _ _).trans hw)⟩
  -- Characterize `D` as `Simplex4` on every block `b : Fin k` and `0` on `W`.
  have hD_char : ∀ v : Word n, D v ↔
      (∀ i, x i = true → v i = false) ∧ (∀ b : Fin k, Simplex4 (fun j => v (blockP b j))) := by
    intro v
    constructor
    · intro hvD
      refine ⟨fun i hi => hvD.2 i (mem_indices.mpr hi), fun b => ?_⟩
      obtain ⟨lam, rfl⟩ := hcol_surj v hvD
      let c : Word 4 := fun t => dot lam (iso b (unit t))
      refine ⟨c, fun j => ?_⟩
      dsimp only
      rw [hblockP_col b j]
      have hlab : label j =
          (if label j 0 then unit 0 else zero 4) ⊞ (if label j 1 then unit 1 else zero 4) ⊞
          (if label j 2 then unit 2 else zero 4) ⊞ (if label j 3 then unit 3 else zero 4) := by
        funext t; rcases t with ⟨tv, htv⟩
        cases h0 : label j 0 <;> cases h1 : label j 1 <;> cases h2 : label j 2 <;> cases h3 : label j 3 <;>
          (match tv with | 0 => simp [unit, zero, h0] | 1 => simp [unit, zero, h1]
                         | 2 => simp [unit, zero, h2] | 3 => simp [unit, zero, h3])
      have hiso0 : iso b (zero 4) = zero (dim D) := by
        have := hiso_add b (zero 4) (zero 4); simpa using this
      have e0 : dot lam (iso b (if label j 0 then unit 0 else zero 4)) = (c 0 && label j 0) := by
        cases label j 0 <;> simp [c, hiso0]
      have e1 : dot lam (iso b (if label j 1 then unit 1 else zero 4)) = (c 1 && label j 1) := by
        cases label j 1 <;> simp [c, hiso0]
      have e2 : dot lam (iso b (if label j 2 then unit 2 else zero 4)) = (c 2 && label j 2) := by
        cases label j 2 <;> simp [c, hiso0]
      have e3 : dot lam (iso b (if label j 3 then unit 3 else zero 4)) = (c 3 && label j 3) := by
        cases label j 3 <;> simp [c, hiso0]
      calc dot lam (iso b (label j))
          = dot lam (iso b ((if label j 0 then unit 0 else zero 4) ⊞
              (if label j 1 then unit 1 else zero 4) ⊞
              (if label j 2 then unit 2 else zero 4) ⊞
              (if label j 3 then unit 3 else zero 4))) := congrArg (fun z => dot lam (iso b z)) hlab
        _ = (dot lam (iso b (if label j 0 then unit 0 else zero 4)) ^^
             dot lam (iso b (if label j 1 then unit 1 else zero 4)) ^^
             dot lam (iso b (if label j 2 then unit 2 else zero 4)) ^^
             dot lam (iso b (if label j 3 then unit 3 else zero 4))) := by
              repeat rw [hiso_add]
              repeat rw [dot_add_right]
        _ = ((c 0 && label j 0) ^^ (c 1 && label j 1) ^^ (c 2 && label j 2) ^^ (c 3 && label j 3)) := by
              rw [e0, e1, e2, e3]
        _ = dot c (label j) := (dot_word4 c (label j)).symm
    · rintro ⟨hvW, hvS⟩
      -- Glue linear functionals `b ↦ dot a_b ∘ (iso b)⁻¹` across `Us`, then extend to `lam : Word (dim D)`.
      let a_b : Fin k → Word 4 := fun b => Classical.choose (hvS b)
      have ha_b : ∀ b j, v (blockP b j) = dot (a_b b) (label j) :=
        fun b => Classical.choose_spec (hvS b)
      let invIso (b : Fin k) (u : Word (dim D)) : Word 4 :=
        if hu : (Us[b.val]'(by omega)) u then Classical.choose (hiso_surj b u hu) else zero 4
      have hinv_spec : ∀ b u, (Us[b.val]'(by omega)) u → iso b (invIso b u) = u := by
        intro b u hu; dsimp only [invIso]; rw [dif_pos hu]; exact Classical.choose_spec (hiso_surj b u hu)
      have hinv_left : ∀ b w, invIso b (iso b w) = w := fun b w =>
        hiso_inj b _ _ (hinv_spec b (iso b w) (hiso_mem b w))
      let fs : Fin Us.length → Word (dim D) → Bool := fun b u =>
        dot (a_b ⟨b.val, by omega⟩) (invIso ⟨b.val, by omega⟩ u)
      have hfs_lin : ∀ b : Fin Us.length, ∀ u₁ u₂, Us[b.val] u₁ → Us[b.val] u₂ →
          fs b (u₁ ⊞ u₂) = (fs b u₁ ^^ fs b u₂) := by
        intro b u₁ u₂ hu₁ hu₂
        let b' : Fin k := ⟨b.val, by omega⟩
        obtain ⟨w₁, rfl⟩ := hiso_surj b' u₁ hu₁
        obtain ⟨w₂, rfl⟩ := hiso_surj b' u₂ hu₂
        dsimp only [fs]
        rw [← hiso_add b' w₁ w₂, hinv_left b', hinv_left b', hinv_left b', dot_add_right]
      obtain ⟨g, hg_lin, hg_eq⟩ := sumSubList_glue_functional Us hUs_lin hUs_direct fs hfs_lin
      have hg_top : ∀ u₁ u₂ : Word (dim D), g (u₁ ⊞ u₂) = (g u₁ ^^ g u₂) :=
        fun u₁ u₂ => hg_lin u₁ u₂ ((hUs_sum u₁).mpr trivial) ((hUs_sum u₂).mpr trivial)
      obtain ⟨lam, hlam⟩ := extend_functional hVtop g (fun u₁ u₂ _ _ => hg_top u₁ u₂)
      have hv_eq : v = fun i => dot lam (col i) := by
        funext i
        cases hxi : x i
        · obtain ⟨b, j, rfl⟩ := hblockP_surj i hxi
          rw [hblockP_col b j, hlam _ trivial, hg_eq ⟨b.val, by omega⟩ _ (hiso_mem b (label j))]
          dsimp only [fs]
          rw [hinv_left b (label j), ha_b b j]
        · rw [hvW i hxi, hcol_zero i hxi, dot_zero_right]
      rw [hv_eq]
      exact hcol_mem lam
  exact ⟨k, hn, blockP, hwx, hblockP_x, hblockP_inj, hblockP_surj, hD_char⟩

/-! ### Part 5: Graph representation, incidence counting, Section 5 (`q = 0`), and Theorem B / A equality -/

/-- Main equality classification for a reduced self-dual code with a coset leader achieving
`22 * weight x = 7 * n`: `C` is equivalent to `GolaySum k` (with `n = 22 * k`) AND `Shadow C x`. -/
theorem leader_equality {C : Code n} (h : SelfDual C)
    (red : ∀ c, C c → weight c ≠ 2) {x : Word n}
    (least : ∀ c, C c → weight x ≤ weight (x ⊞ c))
    (heq : 22 * weight x = 7 * n) :
    (∃ k, n = 22 * k ∧ Equivalent C (GolaySum k)) ∧ Shadow C x := by
  obtain ⟨k, hn, blockP, hwx, hblockP_x, hblockP_inj, hblockP_surj, hD_char⟩ :=
    simplex_block_decomposition h red least heq
  let W := indices (fun i => x i = true)
  let P := indices (fun i => x i = false)
  let D := cut C W
  -- Helper: `cut C P = {zero n}`
  have hcutP : ∀ c, cut C P c → c = zero n := by
    intro c ⟨hc, hcP⟩
    have hle := least c hc
    have hadd := weight_add_linear x c
    have hov : size (fun i => x i = true ∧ c i = true) = weight c := by
      unfold weight; apply size_eq; intro i; constructor
      · exact And.right
      · intro hci; refine ⟨?_, hci⟩
        cases hxi : x i
        · have := hcP i (mem_indices.mpr hxi); rw [this] at hci; exact Bool.noConfusion hci
        · rfl
    rw [hov] at hadd
    have hw0 : weight c = 0 := by omega
    exact Classical.byContradiction fun hne => by have := weight_pos_iff.mpr hne; omega
  -- Helper: embed a `Word 15` onto block `b` of `P`
  let embedP (b : Fin k) (v : Word 15) : Word n := fun i =>
    if hex : ∃ j : Fin 15, blockP b j = i then v (Classical.choose hex) else false
  have hembedP_at : ∀ b v b' j', embedP b v (blockP b' j') = if b' = b then v j' else false := by
    intro b v b' j'
    unfold embedP
    by_cases hbb : b' = b
    · subst hbb
      have hex : ∃ j : Fin 15, blockP b' j = blockP b' j' := ⟨j', rfl⟩
      rw [dif_pos hex, if_pos rfl]
      congr 1
      exact (hblockP_inj _ _ _ _ (Classical.choose_spec hex)).2
    · have hnex : ¬∃ j : Fin 15, blockP b j = blockP b' j' := by
        rintro ⟨j, hj⟩; exact hbb (hblockP_inj _ _ _ _ hj).1.symm
      rw [dif_neg hnex, if_neg hbb]
  have hembedP_W : ∀ b v i, x i = true → embedP b v i = false := by
    intro b v i hxi
    unfold embedP
    rw [dif_neg]
    rintro ⟨j, rfl⟩
    rw [hblockP_x b j] at hxi; exact Bool.noConfusion hxi
  have hembedP_add : ∀ b u v, embedP b (u ⊞ v) = embedP b u ⊞ embedP b v := by
    intro b u v; funext i; cases hxi : x i
    · obtain ⟨b', j', rfl⟩ := hblockP_surj i hxi
      simp only [plus_apply, hembedP_at]; by_cases hbb : b' = b <;> simp [hbb]
    · simp only [plus_apply, hembedP_W b _ i hxi, Bool.false_xor]
  have hembedP_zero : ∀ b, embedP b (zero 15) = zero n := by
    intro b; funext i; cases hxi : x i
    · obtain ⟨b', j', rfl⟩ := hblockP_surj i hxi
      simp only [hembedP_at, zero]; split <;> rfl
    · exact hembedP_W b _ i hxi
  have hembedP_wt : ∀ b v, weight (embedP b v) = weight v := by
    intro b v
    have hperm : ((indices fun j : Fin 15 => v j = true).map (blockP b)).Perm
        (indices fun i : Fin n => embedP b v i = true) := by
      have hnd : ((indices fun j : Fin 15 => v j = true).map (blockP b)).Nodup := by
        apply List.pairwise_map.mpr
        exact List.Pairwise.imp_of_mem (fun _ _ hne he => hne (hblockP_inj _ _ _ _ he).2) (nodup_indices _)
      apply (List.perm_ext_iff_of_nodup hnd (nodup_indices _)).mpr
      intro i
      rw [List.mem_map, mem_indices]
      constructor
      · rintro ⟨j, hj, rfl⟩; rw [hembedP_at, if_pos rfl]; exact mem_indices.mp hj
      · intro hi
        cases hxi : x i
        · obtain ⟨b', j', rfl⟩ := hblockP_surj i hxi
          rw [hembedP_at] at hi
          by_cases hbb : b' = b
          · subst hbb; simp only [↓reduceIte] at hi
            exact ⟨j', mem_indices.mpr hi, rfl⟩
          · simp [hbb] at hi
        · rw [hembedP_W b v i hxi] at hi; exact Bool.noConfusion hi
    have := hperm.length_eq
    rw [List.length_map] at this
    exact this.symm
  have hembedP_dot : ∀ b u v, dot (embedP b u) (embedP b v) = dot u v := by
    intro b u v
    have hw := hembedP_wt b (fun j => u j && v j)
    unfold dot
    have h1 : size (fun i => embedP b u i = true ∧ embedP b v i = true) =
        weight (embedP b (fun j => u j && v j)) := by
      unfold weight; apply size_eq; intro i
      cases hxi : x i
      · obtain ⟨b', j', rfl⟩ := hblockP_surj i hxi
        by_cases hbb : b' = b <;> simp [hembedP_at, hbb]
      · simp [hembedP_W b _ i hxi]
    have h2 : size (fun j => u j = true ∧ v j = true) = weight (fun j => u j && v j) :=
      size_eq fun j => by simp
    rw [h1, h2, hw]
  have hembedP_simplex : ∀ b v, Simplex4 v → D (embedP b v) := by
    intro b v hv
    apply (hD_char _).mpr
    refine ⟨hembedP_W b v, fun b' => ?_⟩
    by_cases hbb : b' = b
    · subst hbb
      have : (fun j => embedP b' v (blockP b' j)) = v := funext fun j => by rw [hembedP_at, if_pos rfl]
      rw [this]; exact hv
    · have : (fun j => embedP b v (blockP b' j)) = zero 15 := funext fun j => by rw [hembedP_at, if_neg hbb]; rfl
      rw [this]; exact linear_simplex4.zero_mem
  -- Define `DP`: words supported on `P` that belong to `Hamming15` on each block `b : Fin k`
  let DP : Code n := fun v => (∀ i, x i = true → v i = false) ∧ ∀ b : Fin k, Hamming15 (fun j => v (blockP b j))
  have hDP_lin : Linear DP := ⟨⟨fun _ _ => rfl, fun _ => linear_hamming15.zero_mem⟩,
    fun hu hv => ⟨fun i hi => by rw [plus_apply, hu.1 i hi, hv.1 i hi]; rfl,
      fun b => linear_hamming15.add_mem (hu.2 b) (hv.2 b)⟩⟩
  have hDP_perp_iff : ∀ v : Word n, (∀ i, x i = true → v i = false) → (DP v ↔ perp D v) := by
    intro v hvW
    constructor
    · intro hvDP u huD
      obtain ⟨huW, huS⟩ := (hD_char u).mp huD
      -- Sum dot products over `b : Fin k`
      have hsplit : ∀ (l : List (Fin k)), l.Nodup →
          size (fun i : Fin n => (∃ b ∈ l, ∃ j, blockP b j = i) ∧ v i = true ∧ u i = true) =
          (l.map fun b => size (fun j : Fin 15 => v (blockP b j) = true ∧ u (blockP b j) = true)).sum := by
        intro l
        induction l with
        | nil => intro _; simp [size_empty]
        | cons a l ih =>
          intro hnd
          obtain ⟨hanl, hlnd⟩ := List.nodup_cons.mp hnd
          rw [List.map_cons, List.sum_cons, ← ih hlnd]
          rw [size_split
            (p := fun i => (∃ j, blockP a j = i) ∧ v i = true ∧ u i = true)
            (q := fun i => (∃ b ∈ l, ∃ j, blockP b j = i) ∧ v i = true ∧ u i = true)
            (fun i => by
              constructor
              · rintro ⟨⟨b, hb, j, rfl⟩, hvu⟩
                rcases List.mem_cons.mp hb with rfl | hbl
                · exact Or.inl ⟨⟨j, rfl⟩, hvu⟩
                · exact Or.inr ⟨⟨b, hbl, j, rfl⟩, hvu⟩
              · rintro (⟨⟨j, rfl⟩, hvu⟩ | ⟨⟨b, hbl, j, rfl⟩, hvu⟩)
                · exact ⟨⟨a, List.mem_cons_self, j, rfl⟩, hvu⟩
                · exact ⟨⟨b, List.mem_cons_of_mem a hbl, j, rfl⟩, hvu⟩)
            (fun i ⟨⟨j₁, hj₁⟩, _⟩ ⟨⟨b, hbl, j₂, hj₂⟩, _⟩ =>
              hanl (by have := (hblockP_inj _ _ _ _ (hj₁.trans hj₂.symm)).1; exact this ▸ hbl))]
          congr 1
          have hperm : ((indices fun j : Fin 15 => v (blockP a j) = true ∧ u (blockP a j) = true).map (blockP a)).Perm
              (indices fun i => (∃ j, blockP a j = i) ∧ v i = true ∧ u i = true) := by
            have hnd' : ((indices fun j : Fin 15 => v (blockP a j) = true ∧ u (blockP a j) = true).map (blockP a)).Nodup := by
              apply List.pairwise_map.mpr
              exact List.Pairwise.imp_of_mem (fun _ _ hne he => hne (hblockP_inj _ _ _ _ he).2) (nodup_indices _)
            apply (List.perm_ext_iff_of_nodup hnd' (nodup_indices _)).mpr
            intro i; rw [List.mem_map, mem_indices]; constructor
            · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, rfl⟩, mem_indices.mp hj⟩
            · rintro ⟨⟨j, rfl⟩, hvu⟩; exact ⟨j, mem_indices.mpr hvu, rfl⟩
          have := hperm.length_eq; rw [List.length_map] at this; exact this.symm
      have htot := hsplit (List.finRange k) (List.nodup_finRange k)
      have hfull : size (fun i => v i = true ∧ u i = true) =
          size (fun i => (∃ b ∈ List.finRange k, ∃ j, blockP b j = i) ∧ v i = true ∧ u i = true) := by
        apply size_eq; intro i; constructor
        · intro ⟨hvi, hui⟩
          cases hxi : x i
          · obtain ⟨b, j, rfl⟩ := hblockP_surj i hxi
            exact ⟨⟨b, List.mem_finRange b, j, rfl⟩, hvi, hui⟩
          · rw [hvW i hxi] at hvi; exact Bool.noConfusion hvi
        · exact And.right
      have heven_all : ∀ b : Fin k, size (fun j : Fin 15 => v (blockP b j) = true ∧ u (blockP b j) = true) % 2 = 0 := by
        intro b
        have hd := hvDP.2 b _ (huS b)
        simp only [dot, decide_eq_false_iff_not] at hd
        omega
      have hsum_even : ∀ l : List (Fin k),
          (l.map fun b => size (fun j : Fin 15 => v (blockP b j) = true ∧ u (blockP b j) = true)).sum % 2 = 0 := by
        intro l; induction l with
        | nil => rfl
        | cons a l ih => simp only [List.map_cons, List.sum_cons]; have := heven_all a; omega
      unfold dot
      rw [hfull, htot]
      exact decide_eq_false (by have := hsum_even (List.finRange k); omega)
    · intro hp
      refine ⟨hvW, fun b u huS => ?_⟩
      have hd := hp (embedP b u) (hembedP_simplex b u huS)
      have hdot_eq : dot v (embedP b u) = dot (fun j => v (blockP b j)) u := by
        unfold dot; congr 3
        have hperm : ((indices fun j : Fin 15 => v (blockP b j) = true ∧ u j = true).map (blockP b)).Perm
            (indices fun i => v i = true ∧ embedP b u i = true) := by
          have hnd' : ((indices fun j : Fin 15 => v (blockP b j) = true ∧ u j = true).map (blockP b)).Nodup := by
            apply List.pairwise_map.mpr
            exact List.Pairwise.imp_of_mem (fun _ _ hne he => hne (hblockP_inj _ _ _ _ he).2) (nodup_indices _)
          apply (List.perm_ext_iff_of_nodup hnd' (nodup_indices _)).mpr
          intro i; rw [List.mem_map, mem_indices]; constructor
          · rintro ⟨j, hj, rfl⟩; rw [hembedP_at, if_pos rfl]; exact mem_indices.mp hj
          · rintro ⟨hvi, hui⟩
            cases hxi : x i
            · obtain ⟨b', j', rfl⟩ := hblockP_surj i hxi
              rw [hembedP_at] at hui
              by_cases hbb : b' = b
              · subst hbb; simp only [↓reduceIte] at hui
                exact ⟨j', mem_indices.mpr ⟨hvi, hui⟩, rfl⟩
              · simp [hbb] at hui
            · rw [hembedP_W b u i hxi] at hui; exact Bool.noConfusion hui
        have := hperm.length_eq; rw [List.length_map] at this; exact this.symm
      rwa [← hdot_eq]
  have hembedP_DP : ∀ b v, Hamming15 v → DP (embedP b v) := by
    intro b v hv
    refine ⟨hembedP_W b v, fun b' => ?_⟩
    by_cases hbb : b' = b
    · subst hbb
      have : (fun j => embedP b' v (blockP b' j)) = v := funext fun j => by rw [hembedP_at, if_pos rfl]
      rw [this]; exact hv
    · have : (fun j => embedP b v (blockP b' j)) = zero 15 := funext fun j => by rw [hembedP_at, if_neg hbb]; rfl
      rw [this]; exact linear_hamming15.zero_mem
  -- Define graph map `pi : Word n → Word n` for `v ∈ DP` via `h.extend W v`
  have hex_pi : ∀ v : Word n, DP v → ∃ w : Word n, (∀ i, x i = false → w i = false) ∧ C (v ⊞ w) := by
    intro v hvDP
    have hp : ∀ u, D u → dot v u = false := (hDP_perp_iff v hvDP.1).mp hvDP
    obtain ⟨c, hcC, hce⟩ := h.extend W v hp
    refine ⟨c ⊞ v, fun i hxi => ?_, by simpa [plus_assoc, plus_comm v] using hcC⟩
    have hnotW : i ∉ W := fun hm => by have := mem_indices.mp hm; rw [hxi] at this; exact Bool.noConfusion this
    rw [plus_apply, hce i hnotW, Bool.xor_self]
  let pi (v : Word n) : Word n :=
    if hv : DP v then Classical.choose (hex_pi v hv) else zero n
  have hpi_supp : ∀ {v}, DP v → ∀ i, x i = false → pi v i = false := fun {v} hv => by
    dsimp only [pi]; rw [dif_pos hv]; exact (Classical.choose_spec (hex_pi v hv)).1
  have hpi_mem : ∀ {v}, DP v → C (v ⊞ pi v) := fun {v} hv => by
    dsimp only [pi]; rw [dif_pos hv]; exact (Classical.choose_spec (hex_pi v hv)).2
  have hpi_uniq : ∀ {v w}, DP v → (∀ i, x i = false → w i = false) → C (v ⊞ w) → w = pi v := by
    intro v w hv hw hc
    have hdiff : cut C P ((v ⊞ w) ⊞ (v ⊞ pi v)) := by
      refine ⟨h.linear.add_mem hc (hpi_mem hv), fun i hi => ?_⟩
      have hxi : x i = false := mem_indices.mp hi
      simp only [plus_apply, hw i hxi, hpi_supp hv i hxi, Bool.xor_false, Bool.xor_self]
    have h0 := hcutP _ hdiff
    funext i
    have hi := congrFun h0 i
    simp only [plus_apply, zero] at hi
    cases h1 : v i <;> cases h2 : w i <;> cases h3 : pi v i <;> simp [h1, h2, h3] at hi ⊢
  have hpi_add : ∀ {u v}, DP u → DP v → pi (u ⊞ v) = pi u ⊞ pi v := by
    intro u v hu hv
    symm
    apply hpi_uniq (hDP_lin.add_mem hu hv)
    · intro i hxi; rw [plus_apply, hpi_supp hu i hxi, hpi_supp hv i hxi]; rfl
    · have heq' : (u ⊞ v) ⊞ (pi u ⊞ pi v) = (u ⊞ pi u) ⊞ (v ⊞ pi v) := by
        funext i; simp only [plus_apply]
        cases u i <;> cases v i <;> cases pi u i <;> cases pi v i <;> rfl
      rw [heq']; exact h.linear.add_mem (hpi_mem hu) (hpi_mem hv)
  have hpi_ker : ∀ {v}, DP v → (pi v = zero n ↔ D v) := by
    intro v hv
    constructor
    · intro h0
      have hc := hpi_mem hv; rw [h0, plus_zero] at hc
      exact ⟨hc, fun i hi => hv.1 i (mem_indices.mp hi)⟩
    · intro hvD
      symm
      exact hpi_uniq hv (fun _ _ => rfl) (by rw [plus_zero]; exact hvD.1)
  have hpi_dot : ∀ {u v}, DP u → DP v → dot (pi u) (pi v) = dot u v := by
    intro u v hu hv
    have horth := (h _).mp (hpi_mem hu) _ (hpi_mem hv)
    rw [dot_add, dot_add_right, dot_add_right] at horth
    have h1 : dot u (pi v) = false := by
      unfold dot; rw [size_empty fun i ⟨h1, h2⟩ => by
        cases hxi : x i
        · rw [hpi_supp hv i hxi] at h2; exact Bool.noConfusion h2
        · rw [hu.1 i hxi] at h1; exact Bool.noConfusion h1]; rfl
    have h2 : dot (pi u) v = false := by
      unfold dot; rw [size_empty fun i ⟨h1, h2⟩ => by
        cases hxi : x i
        · rw [hpi_supp hu i hxi] at h1; exact Bool.noConfusion h1
        · rw [hv.1 i hxi] at h2; exact Bool.noConfusion h2]; rfl
    rw [h1, h2, Bool.xor_false, Bool.false_xor] at horth
    cases a : dot u v <;> cases b : dot (pi u) (pi v) <;> simp [a, b] at horth ⊢
  have hpi_wt_disj : ∀ {v}, DP v → weight (v ⊞ pi v) = weight v + weight (pi v) := by
    intro v hv
    have hadd := weight_add_linear v (pi v)
    rw [size_empty (fun i ⟨h1, h2⟩ => by
      cases hxi : x i
      · rw [hpi_supp hv i hxi] at h2; exact Bool.noConfusion h2
      · rw [hv.1 i hxi] at h1; exact Bool.noConfusion h1)] at hadd
    omega
  have hpi_wt_mod2 : ∀ {v}, DP v → weight (pi v) % 2 = weight v % 2 := by
    intro v hv
    have hev := h.even (hpi_mem hv)
    have hsum := hpi_wt_disj hv
    omega
  have hpi_wt_le : ∀ {v}, DP v → weight (pi v) ≤ weight v := by
    intro v hv
    have hle := least _ (hpi_mem hv)
    have hadd := weight_add_linear x (v ⊞ pi v)
    have hov : size (fun i => x i = true ∧ (v ⊞ pi v) i = true) = weight (pi v) := by
      unfold weight; apply size_eq; intro i
      cases hxi : x i
      · simp [hpi_supp hv i hxi]
      · simp [hv.1 i hxi]
    rw [hov, hpi_wt_disj hv] at hadd
    omega
  -- Lemma 4.2: incidence counting on each block `b : Fin k`
  let J (b : Fin k) (j : Fin n) : Prop :=
    x j = true ∧ ∃ v : Word 15, Hamming15 v ∧ pi (embedP b v) j = true
  let ImPi (b : Fin k) : Code n := fun y => ∃ v : Word 15, Hamming15 v ∧ y = pi (embedP b v)
  have hImPi_lin : ∀ b, Linear (ImPi b) := fun b =>
    ⟨⟨zero 15, linear_hamming15.zero_mem,
      ((hpi_ker (hembedP_DP b _ linear_hamming15.zero_mem)).mpr
        (hembedP_simplex b _ linear_simplex4.zero_mem)).symm⟩,
     by
      rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
      exact ⟨u ⊞ v, linear_hamming15.add_mem hu hv, by
        rw [hembedP_add, hpi_add (hembedP_DP b u hu) (hembedP_DP b v hv)]⟩⟩
  have hpi_psi0_inj : ∀ b (z₁ z₂ : Word 7),
      pi (embedP b (psi0 z₁)) = pi (embedP b (psi0 z₂)) → z₁ = z₂ := by
    intro b z₁ z₂ he
    have h0 : pi (embedP b (psi0 (z₁ ⊞ z₂))) = zero n := by
      rw [psi0_add, hembedP_add, hpi_add (hembedP_DP b _ (psi0_mem_hamming z₁))
        (hembedP_DP b _ (psi0_mem_hamming z₂)), he, plus_self]
    have hD0 := (hpi_ker (hembedP_DP b _ (psi0_mem_hamming (z₁ ⊞ z₂)))).mp h0
    have hS0 : Simplex4 (psi0 (z₁ ⊞ z₂)) := by
      have h1 := ((hD_char _).mp hD0).2 b
      have h2 : (fun j => embedP b (psi0 (z₁ ⊞ z₂)) (blockP b j)) = psi0 (z₁ ⊞ z₂) :=
        funext fun j => by rw [hembedP_at, if_pos rfl]
      rwa [h2] at h1
    have hp0 := (phi0_ker_iff (psi0_mem_hamming (z₁ ⊞ z₂))).mpr hS0
    rw [phi0_psi0] at hp0
    have := congrArg (· ⊞ z₂) hp0; rwa [plus_assoc, plus_self, plus_zero, zero_plus] at this
  have hpi_via_phi0 : ∀ b {v : Word 15}, Hamming15 v → pi (embedP b v) = pi (embedP b (psi0 (phi0 v))) := by
    intro b v hv
    have hS : Simplex4 (v ⊞ psi0 (phi0 v)) :=
      (phi0_ker_iff (linear_hamming15.add_mem hv (psi0_mem_hamming _))).mp
        (by rw [phi0_add, phi0_psi0, plus_self])
    have h0 := (hpi_ker (hembedP_DP b _ (linear_hamming15.add_mem hv (psi0_mem_hamming _)))).mpr
      (hembedP_simplex b _ hS)
    rw [hembedP_add, hpi_add (hembedP_DP b v hv) (hembedP_DP b _ (psi0_mem_hamming _))] at h0
    have := congrArg (· ⊞ pi (embedP b (psi0 (phi0 v)))) h0
    rwa [plus_assoc, plus_self, plus_zero, zero_plus] at this
  have hdim_ImPi : ∀ b, dim (ImPi b) = 7 := by
    intro b
    apply dim_unique (hImPi_lin b)
    have hbij : card (ImPi b) = card (fun _ : Word 7 => True) := by
      apply card_biject
        (fun y => if hy : ImPi b y then phi0 (Classical.choose hy) else zero 7)
        (fun z => pi (embedP b (psi0 z)))
      · intro _ _; trivial
      · intro z _; exact ⟨psi0 z, psi0_mem_hamming z, rfl⟩
      · intro y hy
        rw [dif_pos hy]
        have hs := Classical.choose_spec hy
        rw [← hpi_via_phi0 b hs.1, ← hs.2]
      · intro z _
        have hy : ImPi b (pi (embedP b (psi0 z))) := ⟨psi0 z, psi0_mem_hamming z, rfl⟩
        rw [dif_pos hy]
        have hs := Classical.choose_spec hy
        have h1 : pi (embedP b (psi0 z)) = pi (embedP b (psi0 (phi0 (Classical.choose hy)))) :=
          hs.2.trans (hpi_via_phi0 b hs.1)
        exact (hpi_psi0_inj b z _ h1).symm
    rw [hbij, card_all]
  -- Prove `size (J b) = 7`, every triple maps to weight 3, and `ImPi b` is full coord space on `J b`.
  have hblock_J : ∀ b : Fin k,
      size (J b) = 7 ∧
      (∀ v : Word 15, Hamming15 v → weight v = 3 → weight (pi (embedP b v)) = 3) ∧
      (∀ y : Word n, ImPi b y ↔ ∀ j, ¬J b j → y j = false) := by
    intro b
    have hsub_J : ∀ y, ImPi b y → ∀ j, ¬J b j → y j = false := by
      rintro y ⟨v, hv, rfl⟩ j hnj
      apply Bool.eq_false_iff.mpr
      intro hj
      apply hnj
      cases hxj : x j
      · rw [hpi_supp (hembedP_DP b v hv) j hxj] at hj; exact Bool.noConfusion hj
      · exact ⟨hxj, v, hv, hj⟩
    have hge7 : 7 ≤ size (J b) := by
      have hL : Linear (fun y : Word n => ∀ j, ¬J b j → y j = false) :=
        ⟨fun _ _ => rfl, fun hu hv j hnj => by rw [plus_apply, hu j hnj, hv j hnj]; rfl⟩
      have hm := dim_mono (hImPi_lin b) hL hsub_J
      rw [hdim_ImPi b, dim_coord_space (J b)] at hm
      exact hm
    -- Incidence count: for each `j` with `J b j`, at least 15 triples of `Hamming15` hit `j`.
    have hinc : ∀ j, J b j →
        15 ≤ card (fun v : Word 15 => Hamming15 v ∧ weight v = 3 ∧ pi (embedP b v) j = true) := by
      intro j ⟨_, v0, hv0, hv0j⟩
      let u : Word 7 := fun t => pi (embedP b (psi0 (unit t))) j
      have hu_dot : ∀ z : Word 7, pi (embedP b (psi0 z)) j = dot u z := by
        intro z
        have hlin : ∀ z₁ z₂ : Word 7,
            pi (embedP b (psi0 (z₁ ⊞ z₂))) j =
            (pi (embedP b (psi0 z₁)) j ^^ pi (embedP b (psi0 z₂)) j) := by
          intro z₁ z₂
          rw [psi0_add, hembedP_add, hpi_add (hembedP_DP b _ (psi0_mem_hamming z₁))
            (hembedP_DP b _ (psi0_mem_hamming z₂)), plus_apply]
        have h0 : pi (embedP b (psi0 (zero 7))) j = false := by
          have := hlin (zero 7) (zero 7); rw [plus_self] at this
          cases h' : pi (embedP b (psi0 (zero 7))) j <;> simp [h'] at this ⊢
        have hz_repr : z = (List.finRange 7).foldr (fun t acc => if z t then unit t ⊞ acc else acc) (zero 7) := by
          funext s
          have go : ∀ l : List (Fin 7), l.Nodup →
              (l.foldr (fun t acc => if z t then unit t ⊞ acc else acc) (zero 7)) s =
              if s ∈ l then z s else false := by
            intro l; induction l with
            | nil => intro _; simp [zero]
            | cons a l ihl =>
              intro hnd; obtain ⟨hanl, hlnd⟩ := List.nodup_cons.mp hnd
              simp only [List.foldr_cons]
              by_cases hsa : s = a
              · subst hsa; simp only [List.mem_cons_self, ↓reduceIte]
                cases z s <;> simp [unit, ihl hlnd, hanl]
              · have hne : a ≠ s := Ne.symm hsa
                simp only [List.mem_cons, hsa, false_or]
                cases z a <;> simp [unit, hne, ihl hlnd]
          simpa [List.mem_finRange] using (go (List.finRange 7) (List.nodup_finRange 7)).symm
        have go2 : ∀ l : List (Fin 7),
            pi (embedP b (psi0 (l.foldr (fun t acc => if z t then unit t ⊞ acc else acc) (zero 7)))) j =
            dot u (l.foldr (fun t acc => if z t then unit t ⊞ acc else acc) (zero 7)) := by
          intro l; induction l with
          | nil => rw [List.foldr_nil, h0, dot_zero_right]
          | cons a l ihl =>
            simp only [List.foldr_cons]
            cases hza : z a
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact ihl
            · simp only [↓reduceIte]
              rw [hlin, dot_add_right, dot_comm u (unit a), dot_unit, ihl]
        rw [hz_repr]; exact go2 (List.finRange 7)
      have hu_ne : u ≠ zero 7 := by
        intro hu0
        rw [hpi_via_phi0 b hv0, hu_dot (phi0 v0), hu0, dot_zero_left] at hv0j
        exact Bool.noConfusion hv0j
      have hge15 := incidence_word7_ge_15 hu_ne
      obtain ⟨_, _, hwt3, hinj3, hsurj3⟩ := phi0_triples_bijection
      have hcard_eq : card (fun v : Word 15 => Hamming15 v ∧ weight v = 3 ∧ pi (embedP b v) j = true) =
          card (fun z : Word 7 => weight z = 3 ∧ dot u z = true) := by
        apply card_biject phi0
          (fun z => if hz : weight z = 3 then Classical.choose (hsurj3 z hz) else zero 15)
        · rintro v ⟨hvH, hvw, hvj⟩
          refine ⟨hwt3 v hvH hvw, ?_⟩
          rwa [hpi_via_phi0 b hvH, hu_dot (phi0 v)] at hvj
        · rintro z ⟨hzw, hzu⟩
          rw [dif_pos hzw]
          have hs := Classical.choose_spec (hsurj3 z hzw)
          refine ⟨hs.1, hs.2.1, ?_⟩
          rw [hpi_via_phi0 b hs.1, hs.2.2, hu_dot z]; exact hzu
        · rintro v ⟨hvH, hvw, _⟩
          have hwz := hwt3 v hvH hvw
          rw [dif_pos hwz]
          have hs := Classical.choose_spec (hsurj3 (phi0 v) hwz)
          exact hinj3 _ _ hs.1 hs.2.1 hvH hvw hs.2.2
        · rintro z ⟨hzw, _⟩
          rw [dif_pos hzw]
          exact (Classical.choose_spec (hsurj3 z hzw)).2.2
      omega
    -- Double count `∑_{v ∈ triples15} weight (pi (embedP b v))`.
    let T15 := wlist (fun v : Word 15 => Hamming15 v ∧ weight v = 3)
    have hT15_len : T15.length = 35 := phi0_triples_bijection.1
    have hwt_le3 : ∀ v ∈ T15, weight (pi (embedP b v)) ≤ 3 := by
      intro v hv
      obtain ⟨hvH, hvw⟩ := mem_wlist.mp hv
      have hle := hpi_wt_le (hembedP_DP b v hvH)
      rw [hembedP_wt b v, hvw] at hle
      exact hle
    have hsum_le : (T15.map fun v => weight (pi (embedP b v))).sum ≤ 105 := by
      have go : ∀ l : List (Word 15), (∀ v ∈ l, weight (pi (embedP b v)) ≤ 3) →
          (l.map fun v => weight (pi (embedP b v))).sum ≤ 3 * l.length := by
        intro l; induction l with
        | nil => intro _; simp
        | cons a l ih =>
          intro hle
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have h1 := hle a List.mem_cons_self
          have h2 := ih fun w hw => hle w (List.mem_cons_of_mem a hw)
          omega
      have := go T15 hwt_le3; omega
    have hswap : (T15.map fun v => weight (pi (embedP b v))).sum =
        ((indices (J b)).map fun j =>
          card (fun v : Word 15 => Hamming15 v ∧ weight v = 3 ∧ pi (embedP b v) j = true)).sum := by
      have hwt_J : ∀ v ∈ T15, weight (pi (embedP b v)) =
          ((indices (J b)).filter fun j => pi (embedP b v) j).length := by
        intro v hv
        obtain ⟨hvH, _⟩ := mem_wlist.mp hv
        unfold weight size indices
        rw [List.filter_filter]
        apply congrArg List.length
        apply List.filter_congr
        intro j _
        cases h1 : pi (embedP b v) j
        · simp [h1]
        · have hxj : x j = true := by
            cases hx' : x j
            · rw [hpi_supp (hembedP_DP b v hvH) j hx'] at h1; exact Bool.noConfusion h1
            · rfl
          have hJj : J b j := ⟨hxj, v, hvH, h1⟩
          simp [h1, hJj]
      have hcard_T : ∀ j : Fin n,
          card (fun v : Word 15 => Hamming15 v ∧ weight v = 3 ∧ pi (embedP b v) j = true) =
          (T15.filter fun v => pi (embedP b v) j).length := by
        intro j
        unfold card T15 wlist
        rw [List.filter_filter]
        apply congrArg List.length
        apply List.filter_congr
        intro v _
        by_cases h1 : Hamming15 v ∧ weight v = 3 <;> cases h2 : pi (embedP b v) j <;> simp [h1, h2]
      have hswap_gen : ∀ (l₁ : List (Word 15)) (l₂ : List (Fin n)),
          (l₁.map fun v => (l₂.filter fun j => pi (embedP b v) j).length).sum =
          (l₂.map fun j => (l₁.filter fun v => pi (embedP b v) j).length).sum := by
        intro l₁ l₂
        induction l₁ with
        | nil =>
          simp only [List.map_nil, List.sum_nil, List.filter_nil, List.length_nil]
          induction l₂ with | nil => rfl | cons _ l ih => simpa using ih
        | cons v l₁ ih =>
          simp only [List.map_cons, List.sum_cons, ih]
          clear ih
          induction l₂ with
          | nil => rfl
          | cons j l₂ ih2 =>
            simp only [List.map_cons, List.sum_cons]
            cases hbv : pi (embedP b v) j
            · rw [List.filter_cons_of_neg (by simp [hbv]), List.filter_cons_of_neg (by simp [hbv])]
              omega
            · rw [List.filter_cons_of_pos (by simp [hbv]), List.filter_cons_of_pos (by simp [hbv]),
                List.length_cons, List.length_cons]
              omega
      rw [List.map_congr_left hwt_J, hswap_gen T15 (indices (J b))]
      exact congrArg List.sum (List.map_congr_left fun j _ => (hcard_T j).symm)
    have hsum_ge : 15 * size (J b) ≤ (T15.map fun v => weight (pi (embedP b v))).sum := by
      rw [hswap]
      have go : ∀ l : List (Fin n),
          (∀ j ∈ l, 15 ≤ card (fun v : Word 15 => Hamming15 v ∧ weight v = 3 ∧ pi (embedP b v) j = true)) →
          15 * l.length ≤ (l.map fun j => card (fun v : Word 15 => Hamming15 v ∧ weight v = 3 ∧ pi (embedP b v) j = true)).sum := by
        intro l; induction l with
        | nil => intro _; simp
        | cons a l ih =>
          intro h15
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have h1 := h15 a List.mem_cons_self
          have h2 := ih fun j hj => h15 j (List.mem_cons_of_mem a hj)
          omega
      exact go (indices (J b)) (fun j hj => hinc j (mem_indices.mp hj))
    have hsz7 : size (J b) = 7 := by omega
    have hsum_eq105 : (T15.map fun v => weight (pi (embedP b v))).sum = 105 := by omega
    have hwt3_all : ∀ v : Word 15, Hamming15 v → weight v = 3 → weight (pi (embedP b v)) = 3 := by
      intro v hvH hvw
      have hmem : v ∈ T15 := mem_wlist.mpr ⟨hvH, hvw⟩
      have hle_sum : ∀ l : List (Word 15), v ∈ l → (∀ w ∈ l, weight (pi (embedP b w)) ≤ 3) →
          (l.map fun w => weight (pi (embedP b w))).sum + (3 - weight (pi (embedP b v))) ≤ 3 * l.length := by
        intro l; induction l with
        | nil => intro hm; exact (List.not_mem_nil hm).elim
        | cons a l ih =>
          intro hm hle
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have ha := hle a List.mem_cons_self
          have hrest : (l.map fun w => weight (pi (embedP b w))).sum ≤ 3 * l.length := by
            clear ih hm ha
            induction l with
            | nil => simp
            | cons z l ihl =>
              simp only [List.map_cons, List.sum_cons, List.length_cons]
              have hz := hle z (List.mem_cons_of_mem a List.mem_cons_self)
              have hr := ihl fun w hw => hle w (by
                rcases List.mem_cons.mp hw with rfl | hw
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem a (List.mem_cons_of_mem z hw))
              omega
          rcases List.mem_cons.mp hm with rfl | hml
          · omega
          · have := ih hml (fun w hw => hle w (List.mem_cons_of_mem a hw)); omega
      have h1 := hle_sum T15 hmem hwt_le3
      have h2 := hwt_le3 v hmem
      omega
    have hfull_J : ∀ y : Word n, ImPi b y ↔ ∀ j, ¬J b j → y j = false := by
      have hL : Linear (fun y : Word n => ∀ j, ¬J b j → y j = false) :=
        ⟨fun _ _ => rfl, fun hu hv j hnj => by rw [plus_apply, hu j hnj, hv j hnj]; rfl⟩
      exact eq_of_sub_dim_eq (hImPi_lin b) hL hsub_J (by rw [hdim_ImPi b, dim_coord_space (J b), hsz7])
    exact ⟨hsz7, hwt3_all, hfull_J⟩
  -- Pairwise disjointness of `J b₁` and `J b₂` for `b₁ ≠ b₂`
  have hJ_disj : ∀ b₁ b₂ : Fin k, b₁ ≠ b₂ → ∀ j, J b₁ j → ¬J b₂ j := by
    intro b₁ b₂ hne j h1 h2
    have hu1 : ImPi b₁ (unit j) := ((hblock_J b₁).2.2 (unit j)).mpr fun a hna => by
      have hja : j ≠ a := fun he => hna (he ▸ h1)
      simp [unit, hja]
    have hu2 : ImPi b₂ (unit j) := ((hblock_J b₂).2.2 (unit j)).mpr fun a hna => by
      have hja : j ≠ a := fun he => hna (he ▸ h2)
      simp [unit, hja]
    obtain ⟨v₁, hv₁, hpi₁⟩ := hu1
    obtain ⟨v₂, hv₂, hpi₂⟩ := hu2
    have h0 : pi (embedP b₁ v₁ ⊞ embedP b₂ v₂) = zero n := by
      rw [hpi_add (hembedP_DP b₁ v₁ hv₁) (hembedP_DP b₂ v₂ hv₂), ← hpi₁, ← hpi₂, plus_self]
    have hD0 := (hpi_ker (hDP_lin.add_mem (hembedP_DP b₁ v₁ hv₁) (hembedP_DP b₂ v₂ hv₂))).mp h0
    have hS1 : Simplex4 v₁ := by
      have hS := ((hD_char _).mp hD0).2 b₁
      have heq1 : (fun t => (embedP b₁ v₁ ⊞ embedP b₂ v₂) (blockP b₁ t)) = v₁ := by
        funext t; rw [plus_apply, hembedP_at, if_pos rfl, hembedP_at, if_neg hne, Bool.xor_false]
      rwa [heq1] at hS
    have hpz := (hpi_ker (hembedP_DP b₁ v₁ hv₁)).mpr (hembedP_simplex b₁ v₁ hS1)
    rw [← hpi₁] at hpz
    have := congrFun hpz j; simp [unit, zero] at this
  -- Since `J b` are `k` disjoint 7-element subsets of `W` (size `7 * k`), they partition `W`.
  let blockW (b : Fin k) (t : Fin 7) : Fin n :=
    (indices (J b))[t.val]'(by have := (hblock_J b).1; unfold size at this; omega)
  have hblockW_J : ∀ b t, J b (blockW b t) := fun b t =>
    mem_indices.mp (List.getElem_mem _)
  have hblockW_x : ∀ b t, x (blockW b t) = true := fun b t => (hblockW_J b t).1
  have hblockW_inj : ∀ b₁ t₁ b₂ t₂, blockW b₁ t₁ = blockW b₂ t₂ → b₁ = b₂ ∧ t₁ = t₂ := by
    intro b₁ t₁ b₂ t₂ he
    have hb : b₁ = b₂ := Classical.byContradiction fun hne =>
      hJ_disj b₁ b₂ hne (blockW b₁ t₁) (hblockW_J b₁ t₁) (he ▸ hblockW_J b₂ t₂)
    subst hb
    refine ⟨rfl, Fin.ext (nodup_getElem_inj (nodup_indices _) _ _ he)⟩
  have hblockW_surj : ∀ j : Fin n, x j = true → ∃ b t, blockW b t = j := by
    -- Total size of `⋃_b J b` is `7 * k = weight x`, so it equals `{j | x j = true}`.
    have hcov_sz : ∀ (l : List (Fin k)), l.Nodup →
        size (fun j : Fin n => ∃ b ∈ l, J b j) = 7 * l.length := by
      intro l; induction l with
      | nil => intro _; simp [size_empty]
      | cons a l ih =>
        intro hnd; obtain ⟨hanl, hlnd⟩ := List.nodup_cons.mp hnd
        rw [List.length_cons, size_split (p := J a) (q := fun j => ∃ b ∈ l, J b j)
          (fun j => by simp [List.mem_cons])
          (fun j ha ⟨b, hbl, hb⟩ => hJ_disj a b (fun he => hanl (he ▸ hbl)) j ha hb),
          (hblock_J a).1, ih hlnd]
        omega
    have htot := hcov_sz (List.finRange k) (List.nodup_finRange k)
    rw [List.length_finRange] at htot
    intro j hxj
    have hJex : ∃ b ∈ List.finRange k, J b j := by
      apply Classical.byContradiction
      intro hno
      have hle : size (fun a => ∃ b ∈ List.finRange k, J b a) + size (fun a => a = j) ≤ weight x :=
        size_disjoint (fun a ⟨b, _, hb⟩ => hb.1) (by rintro _ rfl; exact hxj)
          (by rintro _ h1 rfl; exact hno h1)
      rw [htot, size_single, hwx] at hle; omega
    obtain ⟨b, _, hJb⟩ := hJex
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (mem_indices.mpr hJb)
    have hidx7 : idx < 7 := by have := (hblock_J b).1; unfold size at this; omega
    exact ⟨b, ⟨idx, hidx7⟩, rfl⟩
  -- Section 5: `q(v) = decide (weight v % 4 ≠ weight (pi v) % 4)` is linear on `DP` and vanishes on all triples.
  let q (v : Word n) : Bool := decide (weight v % 4 ≠ weight (pi v) % 4)
  have hq_add : ∀ {u v}, DP u → DP v → q (u ⊞ v) = (q u ^^ q v) := by
    intro u v hu hv
    have hm1 := weight_add_mod4 u v
    have hm2 := weight_add_mod4 (pi u) (pi v)
    rw [← hpi_add hu hv, hpi_dot hu hv] at hm2
    have hp1 := hpi_wt_mod2 hu
    have hp2 := hpi_wt_mod2 hv
    unfold q
    cases hd : dot u v <;> rw [hd] at hm1 hm2 <;>
      simp only [Bool.false_eq_true, ↓reduceIte] at hm1 hm2 <;>
      (generalize weight u = wu at hm1 hp1 ⊢
       generalize weight v = wv at hm1 hp2 ⊢
       generalize weight (u ⊞ v) = wuv at hm1 ⊢
       generalize weight (pi u) = pu at hm2 hp1 ⊢
       generalize weight (pi v) = pv at hm2 hp2 ⊢
       generalize weight (pi (u ⊞ v)) = puv at hm2 ⊢
       cases h1 : decide (wu % 4 ≠ pu % 4) <;> cases h2 : decide (wv % 4 ≠ pv % 4) <;>
         simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h1 h2 <;>
         (first | exact decide_eq_true (by omega) | exact decide_eq_false (by omega)))
  have hq_block_zero : ∀ (b : Fin k) (v : Word 15), Hamming15 v → q (embedP b v) = false := by
    intro b
    let S : Code 15 := fun v => Hamming15 v ∧ q (embedP b v) = false
    have hSlin : Linear S := by
      refine ⟨⟨linear_hamming15.zero_mem, ?_⟩, fun hu hv => ⟨linear_hamming15.add_mem hu.1 hv.1, ?_⟩⟩
      · have h0 : pi (embedP b (zero 15)) = zero n :=
          (hpi_ker (hembedP_DP b _ linear_hamming15.zero_mem)).mpr
            (hembedP_simplex b _ linear_simplex4.zero_mem)
        dsimp only [q]
        rw [h0, hembedP_zero b, weight_zero]; rfl
      · rw [hembedP_add, hq_add (hembedP_DP b _ hu.1) (hembedP_DP b _ hv.1), hu.2, hv.2]; rfl
    have htriples : ∀ t : Word 15, Hamming15 t ∧ weight t = 3 → S t := by
      rintro t ⟨htH, htw⟩
      refine ⟨htH, ?_⟩
      have hpt := (hblock_J b).2.1 t htH htw
      simp [q, hembedP_wt b t, htw, hpt]
    intro v hv
    have hsp := (hamming15_triples_span v).mp hv
    exact (span_le hSlin htriples v hsp).2
  have hq_DP_zero : ∀ v, DP v → q v = false := by
    intro v hv
    -- Decompose `v` as the sum over `b : Fin k` of `embedP b (fun j => v (blockP b j))`.
    let comp (b : Fin k) : Word n := embedP b (fun j => v (blockP b j))
    have hcomp_DP : ∀ b, DP (comp b) := fun b => hembedP_DP b _ (hv.2 b)
    have hcomp_q : ∀ b, q (comp b) = false := fun b => hq_block_zero b _ (hv.2 b)
    have hfold : ∀ l : List (Fin k),
        DP (l.foldr (fun b acc => comp b ⊞ acc) (zero n)) ∧
        q (l.foldr (fun b acc => comp b ⊞ acc) (zero n)) = false := by
      intro l; induction l with
      | nil =>
        refine ⟨hDP_lin.zero_mem, ?_⟩
        have h0 : pi (zero n) = zero n := (hpi_ker hDP_lin.zero_mem).mpr (h.linear.cut W).zero_mem
        simp [q, h0, weight_zero]
      | cons a l ih =>
        simp only [List.foldr_cons]
        exact ⟨hDP_lin.add_mem (hcomp_DP a) ih.1, by
          rw [hq_add (hcomp_DP a) ih.1, hcomp_q a, ih.2]; rfl⟩
    have hcomp_at : ∀ b b' j', comp b (blockP b' j') = if b' = b then v (blockP b' j') else false := by
      intro b b' j'
      dsimp only [comp]
      rw [hembedP_at b (fun j => v (blockP b j)) b' j']
      by_cases hbb : b' = b <;> simp [hbb]
    have hcomp_W : ∀ b i, x i = true → comp b i = false := by
      intro b i hi
      exact hembedP_W b (fun j => v (blockP b j)) i hi
    have hv_eq : v = (List.finRange k).foldr (fun b acc => comp b ⊞ acc) (zero n) := by
      funext i
      have go : ∀ l : List (Fin k), l.Nodup →
          (l.foldr (fun b acc => comp b ⊞ acc) (zero n)) i =
          if ∃ b ∈ l, ∃ j, blockP b j = i then v i else false := by
        intro l; induction l with
        | nil => intro _; simp [zero]
        | cons a l ihl =>
          intro hnd; obtain ⟨hanl, hlnd⟩ := List.nodup_cons.mp hnd
          simp only [List.foldr_cons, plus_apply, ihl hlnd]
          cases hxi : x i
          · obtain ⟨b', j', rfl⟩ := hblockP_surj i hxi
            rw [hcomp_at a b' j']
            by_cases hbb : b' = a
            · subst hbb
              have hnl : ¬∃ b ∈ l, ∃ j, blockP b j = blockP b' j' := by
                rintro ⟨b, hbl, j, hj⟩
                have := (hblockP_inj _ _ _ _ hj).1; exact hanl (this ▸ hbl)
              have hex : ∃ b ∈ b' :: l, ∃ j, blockP b j = blockP b' j' :=
                ⟨b', List.mem_cons_self, j', rfl⟩
              rw [if_pos rfl, if_neg hnl, if_pos hex, Bool.xor_false]
            · have hiff : (∃ b ∈ a :: l, ∃ j, blockP b j = blockP b' j') ↔
                  (∃ b ∈ l, ∃ j, blockP b j = blockP b' j') := by
                constructor
                · rintro ⟨b, hb, j, hj⟩
                  rcases List.mem_cons.mp hb with rfl | hbl
                  · exact (hbb (hblockP_inj _ _ _ _ hj).1.symm).elim
                  · exact ⟨b, hbl, j, hj⟩
                · rintro ⟨b, hbl, j, hj⟩; exact ⟨b, List.mem_cons_of_mem a hbl, j, hj⟩
              rw [if_neg hbb, Bool.false_xor]
              by_cases h1 : ∃ b ∈ l, ∃ j, blockP b j = blockP b' j'
              · rw [if_pos h1, if_pos (hiff.mpr h1)]
              · rw [if_neg h1, if_neg (fun h2 => h1 (hiff.mp h2))]
          · rw [hcomp_W a i hxi, Bool.false_xor]
            have h1 : ¬∃ b ∈ l, ∃ j, blockP b j = i := by
              rintro ⟨b, _, j, rfl⟩; rw [hblockP_x b j] at hxi; exact Bool.noConfusion hxi
            have h2 : ¬∃ b ∈ a :: l, ∃ j, blockP b j = i := by
              rintro ⟨b, _, j, rfl⟩; rw [hblockP_x b j] at hxi; exact Bool.noConfusion hxi
            rw [if_neg h1, if_neg h2]
      rw [go (List.finRange k) (List.nodup_finRange k)]
      cases hxi : x i
      · obtain ⟨b, j, rfl⟩ := hblockP_surj i hxi
        have hex : ∃ b' ∈ List.finRange k, ∃ j', blockP b' j' = blockP b j :=
          ⟨b, List.mem_finRange b, j, rfl⟩
        rw [if_pos hex]
      · have hno : ¬∃ b' ∈ List.finRange k, ∃ j', blockP b' j' = i := by
          rintro ⟨b, _, j, rfl⟩; rw [hblockP_x b j] at hxi; exact Bool.noConfusion hxi
        rw [if_neg hno, hv.1 i hxi]
    rw [hv_eq]; exact (hfold (List.finRange k)).2
  have hpi_wt_mod4 : ∀ {v}, DP v → weight (pi v) % 4 = weight v % 4 := by
    intro v hv
    have hq0 := hq_DP_zero v hv
    simp only [q, decide_eq_false_iff_not, not_not] at hq0
    exact hq0.symm
  -- Deduce `Shadow C x`.
  have hx_shadow : Shadow C x := by
    intro c hc
    let v : Word n := fun i => if x i then false else c i
    have hvW : ∀ i, x i = true → v i = false := fun i hi => by simp [v, hi]
    have hvDP : DP v := by
      apply (hDP_perp_iff v hvW).mpr
      intro u huD
      have horth := (h c).mp hc u huD.1
      have hdot_eq : dot v u = dot c u := by
        unfold dot; congr 3; apply size_eq; intro i
        cases hxi : x i
        · simp [v, hxi]
        · have hu0 := huD.2 i (mem_indices.mpr hxi); simp [v, hxi, hu0]
      rwa [hdot_eq]
    let w : Word n := fun i => if x i then c i else false
    have hw_supp : ∀ i, x i = false → w i = false := fun i hi => by simp [w, hi]
    have hc_split : c = v ⊞ w := by funext i; cases hxi : x i <;> simp [v, w, hxi]
    have hw_eq : w = pi v := hpi_uniq hvDP hw_supp (hc_split ▸ hc)
    rw [hw_eq] at hc_split
    have hdot_xc : dot x c = decide (weight (pi v) % 2 = 1) := by
      unfold dot weight; congr 3; apply size_eq; intro i
      rw [hc_split]
      cases hxi : x i
      · simp [hpi_supp hvDP i hxi]
      · simp [hvW i hxi]
    have hwt_c : weight c = weight v + weight (pi v) := by
      rw [hc_split]; exact hpi_wt_disj hvDP
    have hmod4 := hpi_wt_mod4 hvDP
    rw [hdot_xc, hwt_c]
    generalize weight v = a at hmod4 ⊢
    generalize weight (pi v) = b at hmod4 ⊢
    cases hb : decide (b % 2 = 1) <;> simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hb
    · exact (decide_eq_false (by omega)).symm
    · exact (decide_eq_true (by omega)).symm
  -- Apply `graph_equiv_golay22` on each block `b : Fin k` and stitch into `Equivalent C (GolaySum k)`.
  have hex_block_equiv : ∀ b : Fin k,
      ∃ (σ σ_inv : Fin 15 → Fin 15) (τ τ_inv : Fin 7 → Fin 7),
        (∀ i, σ_inv (σ i) = i) ∧ (∀ i, σ (σ_inv i) = i) ∧
        (∀ j, τ_inv (τ j) = j) ∧ (∀ j, τ (τ_inv j) = j) ∧
        (∀ v : Word 15, Hamming15 v ↔ Hamming15 (fun i => v (σ_inv i))) ∧
        (∀ v : Word 15, Hamming15 v →
          (fun j => pi (embedP b v) (blockW b (τ_inv j))) = phi0 (fun i => v (σ_inv i))) := by
    intro b
    let φ : Word 15 → Word 7 := fun v j => pi (embedP b v) (blockW b j)
    have hφ_wt : ∀ v, Hamming15 v → weight (φ v) = weight (pi (embedP b v)) := by
      intro v hv
      have hperm : ((indices fun j : Fin 7 => φ v j = true).map (blockW b)).Perm
          (indices fun i : Fin n => pi (embedP b v) i = true) := by
        have hnd : ((indices fun j : Fin 7 => φ v j = true).map (blockW b)).Nodup := by
          apply List.pairwise_map.mpr
          exact List.Pairwise.imp_of_mem (fun _ _ hne he => hne (hblockW_inj _ _ _ _ he).2) (nodup_indices _)
        apply (List.perm_ext_iff_of_nodup hnd (nodup_indices _)).mpr
        intro i; rw [List.mem_map, mem_indices]; constructor
        · rintro ⟨j, hj, rfl⟩; exact mem_indices.mp hj
        · intro hi
          have hJi : J b i := by
            have hxj : x i = true := by
              cases hx' : x i
              · rw [hpi_supp (hembedP_DP b v hv) i hx'] at hi; exact Bool.noConfusion hi
              · rfl
            exact ⟨hxj, v, hv, hi⟩
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (mem_indices.mpr hJi)
          have hidx7 : idx < 7 := by have := (hblock_J b).1; unfold size at this; omega
          exact ⟨⟨idx, hidx7⟩, mem_indices.mpr hi, rfl⟩
      have := hperm.length_eq; rw [List.length_map] at this; exact this
    apply graph_equiv_golay22 (φ := φ)
    · intro u v hu hv; funext j; dsimp only [φ]
      rw [hembedP_add, hpi_add (hembedP_DP b u hu) (hembedP_DP b v hv), plus_apply]; rfl
    · intro u hu; funext j; dsimp only [φ]
      have h0 := (hpi_ker (hembedP_DP b u (simplex4_sub_hamming15 hu))).mpr (hembedP_simplex b u hu)
      rw [h0]; rfl
    · intro v hv
      rw [hφ_wt v hv, hpi_wt_mod4 (hembedP_DP b v hv), hembedP_wt b v]
  let σ (b : Fin k) : Fin 15 → Fin 15 := Classical.choose (hex_block_equiv b)
  let σ_inv (b : Fin k) : Fin 15 → Fin 15 := Classical.choose (Classical.choose_spec (hex_block_equiv b))
  let τ (b : Fin k) : Fin 7 → Fin 7 :=
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hex_block_equiv b)))
  let τ_inv (b : Fin k) : Fin 7 → Fin 7 :=
    Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hex_block_equiv b))))
  have hbe_spec : ∀ b,
      (∀ i, σ_inv b (σ b i) = i) ∧ (∀ i, σ b (σ_inv b i) = i) ∧
      (∀ j, τ_inv b (τ b j) = j) ∧ (∀ j, τ b (τ_inv b j) = j) ∧
      (∀ v : Word 15, Hamming15 v ↔ Hamming15 (fun i => v (σ_inv b i))) ∧
      (∀ v : Word 15, Hamming15 v →
        (fun j => pi (embedP b v) (blockW b (τ_inv b j))) = phi0 (fun i => v (σ_inv b i))) :=
    fun b => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hex_block_equiv b))))
  -- Build bijection `g : Fin (22 * k) → Fin n` and `f : Fin n → Fin (22 * k)`.
  let g (idx : Fin (22 * k)) : Fin n :=
    let b : Fin k := ⟨idx.val / 22, by omega⟩
    if hr : idx.val % 22 < 15 then
      blockP b (σ_inv b ⟨idx.val % 22, hr⟩)
    else
      blockW b (τ_inv b ⟨idx.val % 22 - 15, by omega⟩)
  let f (i : Fin n) : Fin (22 * k) :=
    if hxi : x i = false then
      let b := Classical.choose (hblockP_surj i hxi)
      let j := Classical.choose (Classical.choose_spec (hblockP_surj i hxi))
      ⟨22 * b.val + (σ b j).val, by have := b.isLt; have := (σ b j).isLt; omega⟩
    else
      have hxt : x i = true := by cases h1 : x i <;> simp [h1] at hxi ⊢
      let b := Classical.choose (hblockW_surj i hxt)
      let t := Classical.choose (Classical.choose_spec (hblockW_surj i hxt))
      ⟨22 * b.val + 15 + (τ b t).val, by have := b.isLt; have := (τ b t).isLt; omega⟩
  have hgf : ∀ i : Fin n, g (f i) = i := by
    intro i
    by_cases hxi : x i = false
    · dsimp only [f]; rw [dif_pos hxi]
      let b := Classical.choose (hblockP_surj i hxi)
      let j := Classical.choose (Classical.choose_spec (hblockP_surj i hxi))
      have hspec : blockP b j = i := Classical.choose_spec (Classical.choose_spec (hblockP_surj i hxi))
      have hs := (σ b j).isLt
      have hdiv : (22 * b.val + (σ b j).val) / 22 = b.val := by omega
      have hmod : (22 * b.val + (σ b j).val) % 22 = (σ b j).val := by omega
      dsimp only [g]
      have hlt15 : (22 * b.val + (σ b j).val) % 22 < 15 := by omega
      rw [dif_pos hlt15]
      have hb_eq : (⟨(22 * b.val + (σ b j).val) / 22, by omega⟩ : Fin k) = b := Fin.ext hdiv
      have hr_eq : (⟨(22 * b.val + (σ b j).val) % 22, hlt15⟩ : Fin 15) = σ b j := Fin.ext hmod
      rw [hb_eq, hr_eq, (hbe_spec b).1 j, hspec]
    · have hxt : x i = true := by cases h1 : x i <;> simp [h1] at hxi ⊢
      dsimp only [f]; rw [dif_neg hxi]
      let b := Classical.choose (hblockW_surj i hxt)
      let t := Classical.choose (Classical.choose_spec (hblockW_surj i hxt))
      have hspec : blockW b t = i := Classical.choose_spec (Classical.choose_spec (hblockW_surj i hxt))
      have ht := (τ b t).isLt
      have hdiv : (22 * b.val + 15 + (τ b t).val) / 22 = b.val := by omega
      have hmod : (22 * b.val + 15 + (τ b t).val) % 22 = 15 + (τ b t).val := by omega
      dsimp only [g]
      have hge15 : ¬((22 * b.val + 15 + (τ b t).val) % 22 < 15) := by omega
      rw [dif_neg hge15]
      have hb_eq : (⟨(22 * b.val + 15 + (τ b t).val) / 22, by omega⟩ : Fin k) = b := Fin.ext hdiv
      have hr_eq : (⟨(22 * b.val + 15 + (τ b t).val) % 22 - 15, by omega⟩ : Fin 7) = τ b t :=
        Fin.ext (by dsimp; omega)
      rw [hb_eq, hr_eq, (hbe_spec b).2.2.1 t, hspec]
  have hfg : ∀ idx : Fin (22 * k), f (g idx) = idx := by
    intro idx
    let b : Fin k := ⟨idx.val / 22, by omega⟩
    by_cases hr : idx.val % 22 < 15
    · have hg_eq : g idx = blockP b (σ_inv b ⟨idx.val % 22, hr⟩) := by
        dsimp only [g]; rw [dif_pos hr]
      rw [hg_eq]
      have hxi : x (blockP b (σ_inv b ⟨idx.val % 22, hr⟩)) = false := hblockP_x _ _
      dsimp only [f]; rw [dif_pos hxi]
      let b' := Classical.choose (hblockP_surj (blockP b (σ_inv b ⟨idx.val % 22, hr⟩)) hxi)
      let j' := Classical.choose (Classical.choose_spec (hblockP_surj (blockP b (σ_inv b ⟨idx.val % 22, hr⟩)) hxi))
      have hspec : blockP b' j' = blockP b (σ_inv b ⟨idx.val % 22, hr⟩) :=
        Classical.choose_spec (Classical.choose_spec (hblockP_surj _ hxi))
      obtain ⟨hb_eq, hj_eq⟩ := hblockP_inj _ _ _ _ hspec
      apply Fin.ext
      change 22 * b'.val + (σ b' j').val = idx.val
      rw [hb_eq, hj_eq, (hbe_spec b).2.1 ⟨idx.val % 22, hr⟩]
      dsimp [b]; omega
    · have hg_eq : g idx = blockW b (τ_inv b ⟨idx.val % 22 - 15, by omega⟩) := by
        dsimp only [g]; rw [dif_neg hr]
      rw [hg_eq]
      have hxt : x (blockW b (τ_inv b ⟨idx.val % 22 - 15, by omega⟩)) = true := hblockW_x _ _
      have hnf : ¬(x (blockW b (τ_inv b ⟨idx.val % 22 - 15, by omega⟩)) = false) := by
        rw [hxt]; exact Bool.noConfusion
      dsimp only [f]; rw [dif_neg hnf]
      let b' := Classical.choose (hblockW_surj (blockW b (τ_inv b ⟨idx.val % 22 - 15, by omega⟩)) hxt)
      let t' := Classical.choose (Classical.choose_spec (hblockW_surj (blockW b (τ_inv b ⟨idx.val % 22 - 15, by omega⟩)) hxt))
      have hspec : blockW b' t' = blockW b (τ_inv b ⟨idx.val % 22 - 15, by omega⟩) :=
        Classical.choose_spec (Classical.choose_spec (hblockW_surj _ hxt))
      obtain ⟨hb_eq, ht_eq⟩ := hblockW_inj _ _ _ _ hspec
      apply Fin.ext
      change 22 * b'.val + 15 + (τ b' t').val = idx.val
      rw [hb_eq, ht_eq, (hbe_spec b).2.2.2.1 ⟨idx.val % 22 - 15, by omega⟩]
      dsimp [b]; omega
  -- Helper: compute `left15` and `right7` of `block22 (fun idx => c (g idx)) b`
  have hleft_eq : ∀ (c : Word n) (b : Fin k),
      left15 (block22 (fun idx => c (g idx)) b) = fun i => c (blockP b (σ_inv b i)) := by
    intro c b; funext i
    dsimp only [left15, block22, g]
    have hi := i.isLt
    have hdiv : (22 * b.val + i.val) / 22 = b.val := by omega
    have hmod : (22 * b.val + i.val) % 22 = i.val := by omega
    have hlt15 : (22 * b.val + i.val) % 22 < 15 := by omega
    rw [dif_pos hlt15]
    have hb_eq : (⟨(22 * b.val + i.val) / 22, by omega⟩ : Fin k) = b := Fin.ext hdiv
    have hr_eq : (⟨(22 * b.val + i.val) % 22, hlt15⟩ : Fin 15) = i := Fin.ext hmod
    rw [hb_eq, hr_eq]
  have hright_eq : ∀ (c : Word n) (b : Fin k),
      right7 (block22 (fun idx => c (g idx)) b) = fun j => c (blockW b (τ_inv b j)) := by
    intro c b; funext j
    dsimp only [right7, block22, g]
    have hj := j.isLt
    have hdiv : (22 * b.val + (15 + j.val)) / 22 = b.val := by omega
    have hmod : (22 * b.val + (15 + j.val)) % 22 = 15 + j.val := by omega
    have hge15 : ¬((22 * b.val + (15 + j.val)) % 22 < 15) := by omega
    rw [dif_neg hge15]
    have hb_eq : (⟨(22 * b.val + (15 + j.val)) / 22, by omega⟩ : Fin k) = b := Fin.ext hdiv
    have hr_eq : (⟨(22 * b.val + (15 + j.val)) % 22 - 15, by omega⟩ : Fin 7) = j :=
      Fin.ext (by dsimp; omega)
    rw [hb_eq, hr_eq]
  -- Inclusion suffices because the two codes are self-dual.
  have hfwd : ∀ c : Word n, C c → GolaySum k (fun idx => c (g idx)) := by
    intro c hc b
    let v : Word n := fun i => if x i then false else c i
    have hvW : ∀ i, x i = true → v i = false := fun i hi => by simp [v, hi]
    have hvDP : DP v := by
      apply (hDP_perp_iff v hvW).mpr
      intro u huD
      have horth := (h c).mp hc u huD.1
      have hdot_eq : dot v u = dot c u := by
        unfold dot; congr 3; apply size_eq; intro i
        cases hxi : x i
        · simp [v, hxi]
        · have hu0 := huD.2 i (mem_indices.mpr hxi); simp [v, hxi, hu0]
      rwa [hdot_eq]
    let w : Word n := fun i => if x i then c i else false
    have hw_supp : ∀ i, x i = false → w i = false := fun i hi => by simp [w, hi]
    have hc_split : c = v ⊞ w := by funext i; cases hxi : x i <;> simp [v, w, hxi]
    have hw_eq : w = pi v := hpi_uniq hvDP hw_supp (hc_split ▸ hc)
    -- `v` restricted to block `b` is `vb := fun j => c (blockP b j) ∈ Hamming15`
    let vb : Word 15 := fun j => c (blockP b j)
    have hvb_eq : vb = fun j => v (blockP b j) := funext fun j => by simp [vb, v, hblockP_x b j]
    have hvb_H : Hamming15 vb := hvb_eq ▸ hvDP.2 b
    -- On block `b` of `W`, `pi v (blockW b t) = pi (embedP b vb) (blockW b t)` because all other blocks
    -- map into `J b'` disjoint from `J b`.
    have hpi_block_eq : ∀ t : Fin 7, pi v (blockW b t) = pi (embedP b vb) (blockW b t) := by
      intro t
      let v_rest : Word n := v ⊞ embedP b vb
      have hv_rest_DP : DP v_rest := hDP_lin.add_mem hvDP (hembedP_DP b vb hvb_H)
      -- Decompose `v_rest` as sum of `embedP b' _` for `b' ≠ b`
      have hrest_zero_J : pi v_rest (blockW b t) = false := by
        let comp (b' : Fin k) : Word n := embedP b' (fun j => v_rest (blockP b' j))
        have hcomp_at2 : ∀ b' b'' j', comp b' (blockP b'' j') = if b'' = b' then v_rest (blockP b'' j') else false := by
          intro b' b'' j'
          dsimp only [comp]
          rw [hembedP_at b' (fun j => v_rest (blockP b' j)) b'' j']
          by_cases hbb : b'' = b' <;> simp [hbb]
        have hcomp_W2 : ∀ b' i, x i = true → comp b' i = false := by
          intro b' i hi; exact hembedP_W b' (fun j => v_rest (blockP b' j)) i hi
        have hcomp_b : comp b = zero n := by
          funext i; cases hxi : x i
          · obtain ⟨b', j', rfl⟩ := hblockP_surj i hxi
            rw [hcomp_at2 b b' j']
            by_cases hbb : b' = b
            · subst hbb; simp only [↓reduceIte, v_rest, plus_apply, hembedP_at, v, vb, hblockP_x,
                Bool.false_eq_true, Bool.xor_self]; rfl
            · simp [hbb, zero]
          · rw [hcomp_W2 b i hxi]; rfl
        have hcomp_DP : ∀ b', DP (comp b') := fun b' => hembedP_DP b' _ (hv_rest_DP.2 b')
        have hcomp_zero_W : ∀ b', pi (comp b') (blockW b t) = false := by
          intro b'
          by_cases hbb : b' = b
          · subst hbb; rw [hcomp_b, (hpi_ker hDP_lin.zero_mem).mpr (h.linear.cut W).zero_mem]; rfl
          · have hnj : ¬J b' (blockW b t) := fun hJb' => hJ_disj b b' (Ne.symm hbb) _ (hblockW_J b t) hJb'
            exact ((hblock_J b').2.2 _).mp ⟨_, hv_rest_DP.2 b', rfl⟩ _ hnj
        have hv_rest_eq : v_rest = (List.finRange k).foldr (fun b' acc => comp b' ⊞ acc) (zero n) := by
          funext i
          have go : ∀ l : List (Fin k), l.Nodup →
              (l.foldr (fun b' acc => comp b' ⊞ acc) (zero n)) i =
              if ∃ b' ∈ l, ∃ j, blockP b' j = i then v_rest i else false := by
            intro l; induction l with
            | nil => intro _; simp [zero]
            | cons a l ihl =>
              intro hnd; obtain ⟨hanl, hlnd⟩ := List.nodup_cons.mp hnd
              simp only [List.foldr_cons, plus_apply, ihl hlnd]
              cases hxi : x i
              · obtain ⟨b', j', rfl⟩ := hblockP_surj i hxi
                rw [hcomp_at2 a b' j']
                by_cases hbb : b' = a
                · subst hbb
                  have hnl : ¬∃ b'' ∈ l, ∃ j, blockP b'' j = blockP b' j' := by
                    rintro ⟨b'', hbl, j, hj⟩
                    have := (hblockP_inj _ _ _ _ hj).1; exact hanl (this ▸ hbl)
                  have hex : ∃ b'' ∈ b' :: l, ∃ j, blockP b'' j = blockP b' j' :=
                    ⟨b', List.mem_cons_self, j', rfl⟩
                  rw [if_pos rfl, if_neg hnl, if_pos hex, Bool.xor_false]
                · have hiff : (∃ b'' ∈ a :: l, ∃ j, blockP b'' j = blockP b' j') ↔
                      (∃ b'' ∈ l, ∃ j, blockP b'' j = blockP b' j') := by
                    constructor
                    · rintro ⟨b'', hb'', j, hj⟩
                      rcases List.mem_cons.mp hb'' with rfl | hbl
                      · exact (hbb (hblockP_inj _ _ _ _ hj).1.symm).elim
                      · exact ⟨b'', hbl, j, hj⟩
                    · rintro ⟨b'', hbl, j, hj⟩; exact ⟨b'', List.mem_cons_of_mem a hbl, j, hj⟩
                  rw [if_neg hbb, Bool.false_xor]
                  by_cases h1 : ∃ b'' ∈ l, ∃ j, blockP b'' j = blockP b' j'
                  · rw [if_pos h1, if_pos (hiff.mpr h1)]
                  · rw [if_neg h1, if_neg (fun h2 => h1 (hiff.mp h2))]
              · rw [hcomp_W2 a i hxi, Bool.false_xor]
                have h1 : ¬∃ b'' ∈ l, ∃ j, blockP b'' j = i := by
                  rintro ⟨b'', _, j, rfl⟩; rw [hblockP_x b'' j] at hxi; exact Bool.noConfusion hxi
                have h2 : ¬∃ b'' ∈ a :: l, ∃ j, blockP b'' j = i := by
                  rintro ⟨b'', _, j, rfl⟩; rw [hblockP_x b'' j] at hxi; exact Bool.noConfusion hxi
                rw [if_neg h1, if_neg h2]
          rw [go (List.finRange k) (List.nodup_finRange k)]
          cases hxi : x i
          · obtain ⟨b', j', rfl⟩ := hblockP_surj i hxi
            have hex : ∃ b'' ∈ List.finRange k, ∃ j'', blockP b'' j'' = blockP b' j' :=
              ⟨b', List.mem_finRange b', j', rfl⟩
            rw [if_pos hex]
          · have hno : ¬∃ b'' ∈ List.finRange k, ∃ j'', blockP b'' j'' = i := by
              rintro ⟨b'', _, j'', rfl⟩; rw [hblockP_x b'' j''] at hxi; exact Bool.noConfusion hxi
            rw [if_neg hno, hv_rest_DP.1 i hxi]
        have hfold_pi : ∀ l : List (Fin k),
            DP (l.foldr (fun b' acc => comp b' ⊞ acc) (zero n)) ∧
            pi (l.foldr (fun b' acc => comp b' ⊞ acc) (zero n)) (blockW b t) = false := by
          intro l; induction l with
          | nil =>
            exact ⟨hDP_lin.zero_mem, by
              simp only [List.foldr_nil]
              rw [(hpi_ker hDP_lin.zero_mem).mpr (h.linear.cut W).zero_mem]; rfl⟩
          | cons a l ih =>
            simp only [List.foldr_cons]
            exact ⟨hDP_lin.add_mem (hcomp_DP a) ih.1, by
              rw [hpi_add (hcomp_DP a) ih.1, plus_apply, hcomp_zero_W a, ih.2]; rfl⟩
        rw [hv_rest_eq]; exact (hfold_pi (List.finRange k)).2
      rw [hpi_add hvDP (hembedP_DP b vb hvb_H), plus_apply] at hrest_zero_J
      cases h1 : pi v (blockW b t) <;> cases h2 : pi (embedP b vb) (blockW b t) <;> simp [h1, h2] at hrest_zero_J ⊢
    constructor
    · rw [hleft_eq c b]
      exact ((hbe_spec b).2.2.2.2.1 vb).mp hvb_H
    · rw [hright_eq c b, hleft_eq c b, ← (hbe_spec b).2.2.2.2.2 vb hvb_H]
      funext j
      have hcw : c (blockW b (τ_inv b j)) = pi v (blockW b (τ_inv b j)) := by
        rw [← hw_eq]; simp [w, hblockW_x]
      rw [hcw, hpi_block_eq]
  have hiff : ∀ c : Word n, C c ↔ GolaySum k (fun idx => c (g idx)) := by
    intro c
    constructor
    · exact hfwd c
    · intro hG
      apply (h c).mpr
      intro y hy
      rw [← dot_perm f g hgf hfg c y]
      exact (golaySum_selfDual k _).mp hG _ (hfwd y hy)
  exact ⟨⟨k, hn, f, g, hgf, hfg, hiff⟩, hx_shadow⟩

/-! ### Part 6: Converse and full Theorems A and B equality classifications -/

/-- Any code equivalent to `GolaySum k` is self-dual, reduced, of length `22 * k`, with shadow
minimum `7 * k` achieved by a unique coset (the shadow). -/
theorem equivalent_golaySum_properties {k : Nat} {C : Code n} (heq : Equivalent C (GolaySum k)) :
    n = 22 * k ∧
    SelfDual C ∧
    (∀ c, C c → weight c ≠ 2) ∧
    (∀ x, Shadow C x → n ≤ 2 * weight x + 8 * k) ∧
    (∃ x, Shadow C x ∧ 22 * weight x = 7 * n ∧ ∀ c, C c → weight x ≤ weight (x ⊞ c)) := by
  have hn : n = 22 * k := equivalent_length heq
  obtain ⟨f, g, hgf, hfg, hiff⟩ := heq
  have hSD : SelfDual C := by
    intro x
    rw [hiff x]
    constructor
    · intro hx y hy
      rw [← dot_perm f g hgf hfg x y]
      exact (golaySum_selfDual k _).mp hx _ ((hiff y).mp hy)
    · intro horth
      apply (golaySum_selfDual k _).mpr
      intro y hy
      have hy' : C (fun i => y (f i)) := (hiff _).mpr (by
        have : (fun j => y (f (g j))) = y := funext fun j => by rw [hfg j]
        rwa [this])
      have hd := horth _ hy'
      rw [← dot_perm f g hgf hfg] at hd
      have : (fun j => y (f (g j))) = y := funext fun j => by rw [hfg j]
      rwa [this] at hd
  have hred : ∀ c, C c → weight c ≠ 2 := by
    intro c hc
    rw [← weight_perm f g hgf hfg c]
    exact golaySum_reduced k _ ((hiff c).mp hc)
  have hshad_iff : ∀ x : Word n, Shadow C x ↔ Shadow (GolaySum k) (fun j => x (g j)) := by
    intro x
    constructor
    · intro hx y hy
      have hy' : C (fun i => y (f i)) := (hiff _).mpr (by
        have : (fun j => y (f (g j))) = y := funext fun j => by rw [hfg j]
        rwa [this])
      have hd := hx _ hy'
      rw [← dot_perm f g hgf hfg, ← weight_perm f g hgf hfg] at hd
      have : (fun j => y (f (g j))) = y := funext fun j => by rw [hfg j]
      rwa [this] at hd
    · intro hx c hc
      rw [← dot_perm f g hgf hfg x c, ← weight_perm f g hgf hfg c]
      exact hx _ ((hiff c).mp hc)
  have hlong : ∀ x, Shadow C x → n ≤ 2 * weight x + 8 * k := by
    intro x hx
    have h7k := (golaySum_shadow_min k).1 _ ((hshad_iff x).mp hx)
    rw [weight_perm f g hgf hfg x] at h7k
    omega
  -- Explicit shadow minimizer pulled back from `golay22ShadowWord` on each block
  let xsG : Word (22 * k) := fun idx => golay22ShadowWord ⟨idx.val % 22, by omega⟩
  have hxsG_block : ∀ b : Fin k, block22 xsG b = golay22ShadowWord := fun b => by
    funext i; unfold block22 xsG
    have hi := i.isLt
    have hmod : (22 * b.val + i.val) % 22 = i.val := by omega
    congr 1; exact Fin.ext hmod
  have hxsG_shad : Shadow (GolaySum k) xsG :=
    (golaySum_shadow_iff xsG).mpr fun b => by rw [hxsG_block b]; exact golay22_shadowWord_mem
  have hxsG_wt : weight xsG = 7 * k := by
    rw [weight_sum_blocks]
    have hmap : ∀ l : List (Fin k), (l.map fun b => weight (block22 xsG b)).sum = 7 * l.length := by
      intro l; induction l with
      | nil => rfl
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, hxsG_block a, golay22_shadowWord_weight, ih]
        omega
    rw [hmap, List.length_finRange]
  let xs : Word n := fun i => xsG (f i)
  have hxs_perm : (fun j => xs (g j)) = xsG := funext fun j => by dsimp only [xs]; rw [hfg j]
  have hxs_shad : Shadow C xs := (hshad_iff xs).mpr (by rw [hxs_perm]; exact hxsG_shad)
  have hxs_wt : weight xs = 7 * k := by
    rw [← weight_perm f g hgf hfg xs, hxs_perm, hxsG_wt]
  have hxs_lead : ∀ c, C c → weight xs ≤ weight (xs ⊞ c) := by
    intro c hc
    have hsh := Shadow.add hSD hxs_shad hc
    have h7k := (golaySum_shadow_min k).1 _ ((hshad_iff _).mp hsh)
    rw [weight_perm f g hgf hfg] at h7k
    omega
  exact ⟨hn, hSD, hred, hlong, ⟨xs, hxs_shad, by omega, hxs_lead⟩⟩

/-- Theorem A equality for reduced binary self-dual codes (both directions). -/
theorem reduced_code_eq {k : Nat} {C : Code n} (h : SelfDual C)
    (red : ∀ c, C c → weight c ≠ 2) :
    (n = 22 * k ∧ ∀ x, Shadow C x → n ≤ 2 * weight x + 8 * k) ↔ Equivalent C (GolaySum k) := by
  constructor
  · rintro ⟨hn, hlong⟩
    obtain ⟨x, hx, least⟩ := exists_shadow_min h
    have hlead : ∀ c, C c → weight x ≤ weight (x ⊞ c) := fun c hc => least _ (Shadow.add h hx hc)
    -- At n = 22k the shadow hypothesis gives weight at least 7k.
    have hle : 22 * weight x ≤ 7 * n := by
      let W := indices (fun i => x i = true)
      let D := cut C W
      have hmax : ∀ y, D y → weight y ≤ n - 2 * weight x := by
        intro y hy
        have hlow := hlead _ (h.linear.add_mem hy.1 h.one)
        have hrw : x ⊞ (y ⊞ one n) = (x ⊞ y) ⊞ one n := by funext i; simp [plus_apply]
        rw [hrw] at hlow
        have hcomp : weight ((x ⊞ y) ⊞ one n) + weight (x ⊞ y) = n := by
          have ha := weight_add_linear (x ⊞ y) (one n)
          have h1 : weight (one n) = n := by simpa [weight, one] using (size_all (n := n))
          rw [h1, size_eq (q := fun i => (x ⊞ y) i = true) (fun _ => by simp [one])] at ha
          unfold weight at *; omega
        have hadd := weight_add_linear x y
        rw [size_empty (fun i ⟨hxi, hyi⟩ => by
          have := hy.2 i (mem_indices.mpr hxi); rw [this] at hyi; exact Bool.noConfusion hyi)] at hadd
        omega
      obtain ⟨s, kill, le⟩ := anticode (h.linear.cut W) hmax
      have info := h.information (W ++ s) (by rw [cut_append]; exact kill)
      rw [List.length_append] at info
      have hact : size (active D) + weight x = n := by
        have hcompl := size_compl (fun i : Fin n => x i = true)
        have heq_act : size (active D) = size (fun i : Fin n => ¬x i = true) := by
          apply size_eq; intro i; constructor
          · rintro ⟨c, hcD, hci⟩ hxi
            have := hcD.2 i (mem_indices.mpr hxi); rw [this] at hci; exact Bool.noConfusion hci
          · intro hnx
            have hxi : x i = false := Bool.eq_false_iff.mpr hnx
            apply Classical.byContradiction; intro hna
            obtain ⟨c, hcC, hce⟩ := h.extend W (unit i) (fun y hy => by
              rw [dot_unit]; exact inactive hna hy)
            have heq_f : ∀ a, x a = false → c a = decide (i = a) := fun a ha =>
              hce a (fun hm => by have := mem_indices.mp hm; rw [ha] at this; exact Bool.noConfusion this)
            have hwt_c : weight c = size (fun a => x a = true ∧ c a = true) + 1 := by
              rw [← size_single i]; apply size_split
              · intro a; cases ha : x a
                · simp [heq_f a ha]; exact eq_comm
                · simp only [true_and]
                  exact ⟨Or.inl, fun h1 => h1.elim id (by rintro rfl; rw [hxi] at ha; exact Bool.noConfusion ha)⟩
              · intro a ha hb; subst hb; rw [hxi] at ha; exact Bool.noConfusion ha.1
            have hl2 := hlead c hcC
            have ha2 := weight_add_linear x c
            have hev := h.even hcC
            exact red c hcC (by omega)
        unfold weight at *; omega
      have hcomp_x := hlead _ h.one
      have htot_x : weight (x ⊞ one n) + weight x = n := by
        have ha := weight_add_linear x (one n)
        have h1 : weight (one n) = n := by simpa [weight, one] using (size_all (n := n))
        rw [h1, size_eq (q := fun i => x i = true) (fun _ => by simp [one])] at ha
        unfold weight at *; omega
      change n ≤ 2 * (weight x + s.length) at info
      change 8 * s.length + 16 * size (active D) ≤ _ at le
      omega
    have hshort := hlong x hx
    have heq22 : 22 * weight x = 7 * n := by omega
    obtain ⟨⟨k', hnk', heqC⟩, _⟩ := leader_equality h red hlead heq22
    have hkk : k' = k := by omega
    subst hkk; exact heqC
  · intro heq
    have hp := equivalent_golaySum_properties heq
    exact ⟨hp.1, hp.2.2.2.1⟩

/-- Theorem A equality for arbitrary binary self-dual codes: under `∀ x, Shadow C x → n ≤ 2 * weight x + 8 * k`,
equality `reducedLength C = 22 * k` holds iff `reducedCode C` is equivalent to `GolaySum k`. -/
theorem sharp_length_eq {k : Nat} {C : Code n} (h : SelfDual C)
    (long : ∀ x, Shadow C x → n ≤ 2 * weight x + 8 * k) :
    reducedLength C = 22 * k ↔ Equivalent (reducedCode C) (GolaySum k) := by
  have hlong_red : ∀ z, Shadow (reducedCode C) z → reducedLength C ≤ 2 * weight z + 8 * k :=
    (reducedCode_shadow_iff h).mp long
  constructor
  · intro hlen
    exact (reduced_code_eq (reducedCode_selfDual h) (reducedCode_reduced h)).mp ⟨hlen, hlong_red⟩
  · intro heq
    exact equivalent_length heq

/-- Uniqueness of the farthest coset: any two shadow words of a self-dual code lie in the same coset. -/
theorem shadow_coset_unique {C : Code n} (h : SelfDual C) {x y : Word n}
    (hx : Shadow C x) (hy : Shadow C y) : C (x ⊞ y) := by
  apply (h _).mpr
  intro c hc
  rw [dot_add, hx c hc, hy c hc, Bool.xor_self]

end
end FJ.BinaryShadows
