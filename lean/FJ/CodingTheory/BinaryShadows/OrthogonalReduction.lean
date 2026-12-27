import FJ.CodingTheory.BinaryShadows.OrthogonalBasic

/-!
Removing all weight-two summands preserves the defect. Each such pair
contributes one to every shadow weight. We use the same coordinate
restriction as for self-dual codes.
-/
namespace FJ.BinaryShadows

open Classical
noncomputable section

variable {n : Nat} {C : Code n}

private theorem pair_weight {i j : Fin n} (hne : i ≠ j) :
    weight (unit i ⊞ unit j) = 2 := by
  have hw := weight_add_linear (unit i) (unit j)
  rw [weight_unit, weight_unit, size_empty (by simp [unit]; grind)] at hw
  omega

private theorem pair_form {x : Word n} (hw : weight x = 2) :
    ∃ i j : Fin n, i ≠ j ∧ x = unit i ⊞ unit j := by
  let l := indices (fun i => x i = true)
  have hl : l.length = 2 := hw
  have ht : ∃ i j, l = [i, j] := by
    match l with
    | [] | [_] | _ :: _ :: _ :: _ => simp at hl
    | [i, j] => exact ⟨i, j, rfl⟩
  obtain ⟨i, j, heq⟩ := ht
  have hd : l.Nodup := nodup_indices _
  rw [heq] at hd
  have hne : i ≠ j := by simpa using hd
  refine ⟨i, j, hne, ?_⟩
  funext a
  have hm : x a = true ↔ a ∈ l := (mem_indices (p := fun i => x i = true)).symm
  rw [heq] at hm
  simp at hm
  simp only [plus_apply, unit]
  grind

namespace SelfOrthogonal

private theorem exists_pair (h : SelfOrthogonal C) {i : Fin n} (hi : i ∉ retainedIdx C) :
    ∃ j, j ≠ i ∧ C (unit i ⊞ unit j) ∧ ∀ k, k ≠ i → C (unit i ⊞ unit k) → k = j := by
  have hx : ∃ x, C x ∧ weight x = 2 ∧ x i = true := by
    apply Classical.byContradiction
    exact fun no => hi (mem_retainedIdx.mpr fun x hc hw =>
      Bool.eq_false_iff.mpr fun xi => no ⟨x, hc, hw, xi⟩)
  obtain ⟨x, hc, hw, xi⟩ := hx
  obtain ⟨a, b, hab, rfl⟩ := pair_form hw
  have hij : ∃ j, j ≠ i ∧ C (unit i ⊞ unit j) := by
    have e : i = a ∨ i = b := by simp only [plus_apply, unit] at xi; grind
    rcases e with rfl | rfl
    · exact ⟨b, Ne.symm hab, hc⟩
    · exact ⟨a, hab, by rwa [plus_comm]⟩
  obtain ⟨j, hji, hcj⟩ := hij
  refine ⟨j, hji, hcj, fun k hki hck => ?_⟩
  have hp := h.sub hcj _ hck
  rw [dot_add, dot_unit, dot_unit] at hp
  simpa [unit, hki, Ne.symm hji] using hp

private def mate (h : SelfOrthogonal C) (i : Fin n) : Fin n :=
  if hi : i ∉ retainedIdx C then Classical.choose (h.exists_pair hi) else i

private theorem pair (h : SelfOrthogonal C) {i : Fin n} (hi : i ∉ retainedIdx C) :
    h.mate i ≠ i ∧ C (unit i ⊞ unit (h.mate i)) ∧ h.mate i ∉ retainedIdx C ∧
      h.mate (h.mate i) = i := by
  have hs := Classical.choose_spec (h.exists_pair hi)
  have hm : h.mate i ≠ i ∧ C (unit i ⊞ unit (h.mate i)) := by
    unfold mate
    rw [dif_pos hi]
    exact ⟨hs.1, hs.2.1⟩
  have hn : h.mate i ∉ retainedIdx C := by
    intro ht
    have hh := (mem_retainedIdx.mp ht) _ hm.2 (pair_weight (Ne.symm hm.1))
    simp [unit, Ne.symm hm.1] at hh
  refine ⟨hm.1, hm.2, hn, ?_⟩
  have hc : C (unit (h.mate i) ⊞ unit i) := by rw [plus_comm]; exact hm.2
  have hu := (Classical.choose_spec (h.exists_pair hn)).2.2 i (Ne.symm hm.1) hc
  change (if h' : h.mate i ∉ retainedIdx C then _ else _) = _
  rw [dif_pos hn]
  exact hu.symm

private theorem paired (h : SelfOrthogonal C) {x : Word n} (hx : perp C x)
    (i : Fin n) (hi : i ∉ retainedIdx C) : x i = x (h.mate i) := by
  have hp := hx _ (h.pair hi).2.1
  rw [dot_comm, dot_add, dot_unit, dot_unit] at hp
  grind

/-- Count a union of deleted pairs by selecting one element in each pair. -/
private theorem count_pairs (h : SelfOrthogonal C) (p q : Fin n → Prop)
    (hp : ∀ i, p i → i ∉ retainedIdx C ∧ p (h.mate i))
    (hq : ∀ i, p i → (q (h.mate i) ↔ ¬q i)) :
    size p = 2 * size (fun i => p i ∧ q i) := by
  have split : size p = size (fun i => p i ∧ q i) + size (fun i => p i ∧ ¬q i) :=
    size_split (by grind) (by grind)
  have inj : ∀ i j, p i → p j → h.mate i = h.mate j → i = j := by
    intro i j hi hj he
    have := congrArg h.mate he
    rwa [(h.pair (hp i hi).1).2.2.2, (h.pair (hp j hj).1).2.2.2] at this
  have h₁ : size (fun i => p i ∧ q i) ≤ size (fun i => p i ∧ ¬q i) :=
    size_inject h.mate (fun i hi => ⟨(hp i hi.1).2, fun bad => (hq i hi.1).mp bad hi.2⟩)
      (fun i j hi hj => inj i j hi.1 hj.1)
  have h₂ : size (fun i => p i ∧ ¬q i) ≤ size (fun i => p i ∧ q i) :=
    size_inject h.mate (fun i hi => ⟨(hp i hi.1).2, (hq i hi.1).mpr hi.2⟩)
      (fun i j hi hj => inj i j hi.1 hj.1)
  omega

private theorem choose_lower (h : SelfOrthogonal C) (i : Fin n) (hi : i ∉ retainedIdx C) :
    (h.mate i).val < (h.mate (h.mate i)).val ↔ ¬i.val < (h.mate i).val := by
  have hs := h.pair hi
  rw [hs.2.2.2]
  have := hs.1
  omega

private theorem retained_size (C : Code n) (p : Fin n → Prop) :
    size (fun i => i ∈ retainedIdx C ∧ p i) =
      size (fun j => p (retainedPos C j)) := by
  have hnd : ((indices fun j => p (retainedPos C j)).map (retainedPos C)).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem (fun _ _ hne he => hne (retainedPos_inj C he)) (nodup_indices _)
  have hp : ((indices fun j => p (retainedPos C j)).map (retainedPos C)).Perm
      (indices fun i => i ∈ retainedIdx C ∧ p i) := by
    apply (List.perm_ext_iff_of_nodup hnd (nodup_indices _)).mpr
    intro i
    rw [List.mem_map, mem_indices]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rw [mem_indices] at hj
      exact ⟨retainedPos_mem C j, hj⟩
    · rintro ⟨hi, hpi⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
      exact ⟨⟨j, hj⟩, mem_indices.mpr hpi, rfl⟩
  simpa only [size, List.length_map] using hp.length_eq.symm

private theorem size_restrict (C : Code n) (p : Fin n → Prop) :
    size p = size (fun j => p (retainedPos C j)) + size (fun i => i ∉ retainedIdx C ∧ p i) := by
  rw [← retained_size]
  apply size_split <;> grind

private theorem dot_restrict (h : SelfOrthogonal C) {x y : Word n}
    (hx : ∀ i, i ∉ retainedIdx C → x i = x (h.mate i))
    (hy : ∀ i, i ∉ retainedIdx C → y i = y (h.mate i)) :
    dot x y = dot (restrictRetained C x) (restrictRetained C y) := by
  let p := fun i => i ∉ retainedIdx C ∧ x i = true ∧ y i = true
  have even := h.count_pairs p (fun i => i.val < (h.mate i).val)
    (fun i hi => ⟨hi.1, (h.pair hi.1).2.2.1, (hx i hi.1).symm.trans hi.2.1,
      (hy i hi.1).symm.trans hi.2.2⟩)
    (fun i hi => h.choose_lower i hi.1)
  unfold dot restrictRetained
  rw [size_restrict C (fun i => x i = true ∧ y i = true), even]
  congr 2
  omega

private def keep (C : Code n) (x : Word n) : Word n :=
  fun i => if i ∈ retainedIdx C then x i else false

private theorem dot_keep (C : Code n) (x y : Word n) :
    dot x (keep C y) = dot (restrictRetained C x) (restrictRetained C y) := by
  unfold dot restrictRetained
  rw [← retained_size C (fun i => x i = true ∧ y i = true)]
  congr 3
  apply size_eq
  intro i
  by_cases hi : i ∈ retainedIdx C <;> simp [keep, hi]

private theorem weight_keep (C : Code n) (x : Word n) :
    weight (keep C x) = weight (restrictRetained C x) := by
  unfold weight restrictRetained
  rw [← retained_size C (fun i => x i = true)]
  apply size_eq
  intro i
  by_cases hi : i ∈ retainedIdx C <;> simp [keep, hi]

/-- Every word orthogonal to the deleted summands is constant on each of them.
Its deleted part is a sum of the pairs and therefore lies in the code. -/
private theorem deleted_piece (h : SelfOrthogonal C) {x : Word n}
    (hx : perp (cut C (retainedIdx C)) x) : C (x ⊞ keep C x) := by
  have hx' : ∀ i, i ∉ retainedIdx C → x i = x (h.mate i) := by
    intro i hi
    have hs := h.pair hi
    have hp := hx _ ⟨hs.2.1, fun j hj =>
      (mem_retainedIdx.mp hj) _ hs.2.1 (pair_weight (Ne.symm hs.1))⟩
    rw [dot_comm, dot_add, dot_unit, dot_unit] at hp
    grind
  apply (perp_perp h.linear _).mp
  intro y hy
  rw [dot_comm, dot_add_right, dot_keep, h.dot_restrict (h.paired hy) hx', Bool.xor_self]

theorem zero_deleted_mem (h : SelfOrthogonal C) {c : Word n} (hc : C c) :
    C (fun i => if i ∈ retainedIdx C then c i else false) := by
  have hd := h.deleted_piece (x := c) (fun d hd => h.sub hc d hd.1)
  change C (keep C c)
  simpa only [← plus_assoc, plus_self, zero_plus] using h.add_mem hc hd

private def projected (C A : Code n) : Code (reducedLength C) :=
  fun y => ∃ x, A x ∧ y = restrictRetained C x

private theorem linear_projected (C : Code n) {A : Code n} (ha : Linear A) :
    Linear (projected C A) where
  zero_mem := ⟨_, ha.zero_mem, rfl⟩
  add_mem := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨_, ha.add_mem hx hy, rfl⟩

theorem reduced (h : SelfOrthogonal C) : SelfOrthogonal (reducedCode C) where
  toLinear := linear_projected C h.linear
  sub := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← dot_keep]
    exact h.sub hx _ (h.zero_deleted_mem hy)

theorem reduced_no_pairs (h : SelfOrthogonal C) :
    ∀ x, reducedCode C x → weight x ≠ 2 := by
  rintro _ ⟨x, hx, rfl⟩ hw
  have hk : C (keep C x) := h.zero_deleted_mem hx
  have hw' := (weight_keep C x).trans hw
  have hz : restrictRetained C x = zero _ := by
    funext j
    have hm := retainedPos_mem C j
    have h0 := (mem_retainedIdx.mp hm) _ hk hw'
    simpa [keep, hm, zero, restrictRetained] using h0
  rw [hz, weight_zero] at hw
  contradiction

private def fill (C : Code n) (z : Word (reducedLength C)) (a : Word n) : Word n :=
  fun i => if hi : i ∈ retainedIdx C then
    z ⟨(retainedIdx C).idxOf i, List.idxOf_lt_length_of_mem hi⟩ else a i

private theorem restrict_fill (C : Code n) (z : Word (reducedLength C)) (a : Word n) :
    restrictRetained C (fill C z a) = z := by
  funext j
  unfold restrictRetained fill
  rw [dif_pos (retainedPos_mem C j)]
  congr 1
  apply Fin.ext
  exact List.Nodup.idxOf_getElem (nodup_indices _) _ j.isLt

private theorem fill_restrict (C : Code n) (x : Word n) :
    fill C (restrictRetained C x) (zero n) = keep C x := by
  funext i
  unfold fill keep
  by_cases hi : i ∈ retainedIdx C
  · rw [dif_pos hi, if_pos hi]
    exact congrArg x (List.getElem_idxOf (List.idxOf_lt_length_of_mem hi))
  · rw [dif_neg hi, if_neg hi]
    rfl

/-- Dimension formula for projecting along the deleted coordinates. -/
private theorem proj_dim (C : Code n) {A : Code n} (ha : Linear A)
    (hk : ∀ x, A x → A (keep C x)) :
    dim A = dim (projected C A) + dim (cut A (retainedIdx C)) := by
  let L := indices (fun i => i ∉ retainedIdx C)
  let B := cut A L
  let K := cut A (retainedIdx C)
  have hb : Linear B := ha.cut L
  have hK : Linear K := ha.cut _
  have incl (x : Word n) (hx : A x) : B (keep C x) :=
    ⟨hk x hx, fun i hi => if_neg (mem_indices.mp hi)⟩
  have hd : dim B = dim (projected C A) := by
    apply dim_unique hb
    rw [← card_eq_pow_dim (linear_projected C ha)]
    apply card_biject (restrictRetained C) (fun z => fill C z (zero n))
    · exact fun x hx => ⟨x, hx.1, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      rw [fill_restrict]
      exact incl x hx
    · intro x hx
      rw [fill_restrict]
      funext i
      by_cases hi : i ∈ retainedIdx C
      · exact if_pos hi
      · exact (if_neg hi).trans (hx.2 i (mem_indices.mpr hi)).symm
    · exact fun z _ => restrict_fill C z _
  have hs : addSub B K = A := by
    funext x
    apply propext
    constructor
    · rintro ⟨b, k, hb', hk', rfl⟩
      exact ha.add_mem hb'.1 hk'.1
    · intro hx
      exact ⟨keep C x, keep C x ⊞ x, incl x hx,
        ⟨ha.add_mem (hk x hx) hx, fun i hi => by simp [keep, hi]⟩, by simp [← plus_assoc]⟩
  have hz : dim (interSub B K) = 0 := by
    apply (dim_eq_zero_iff (hb.interSub hK)).mpr
    intro x hx
    funext i
    by_cases hi : i ∈ retainedIdx C
    · exact hx.2.2 i hi
    · exact hx.1.2 i (mem_indices.mpr hi)
  have hdim := dim_addSub_add_dim_interSub hb hK
  rw [hs, hz, Nat.add_zero, hd] at hdim
  exact hdim

/-- Deleting all repetition pairs preserves the dimension of the quotient
of the dual by the code. -/
theorem reduced_defect (h : SelfOrthogonal C) : defect (reducedCode C) = defect C := by
  let K := cut C (retainedIdx C)
  have hK : Linear K := h.linear.cut _
  have hc : dim C = dim (reducedCode C) + dim K :=
    proj_dim C h.linear (fun _ hx => h.zero_deleted_mem hx)
  have hfull : projected C (perp K) = (fun _ => True) := by
    funext z
    apply propext
    refine iff_true_intro ⟨fill C z (zero n), ?_, (restrict_fill C _ _).symm⟩
    intro v hv
    unfold dot
    rw [size_empty (by
      rintro i ⟨hi, hvi⟩
      by_cases hm : i ∈ retainedIdx C
      · rw [hv.2 i hm] at hvi; contradiction
      · simp [fill, hm, zero] at hi)]
    rfl
  have hcut : cut (perp K) (retainedIdx C) = K := by
    funext x
    apply propext
    constructor
    · rintro ⟨hx, hx0⟩
      have hk : keep C x = zero n := by
        funext i
        by_cases hi : i ∈ retainedIdx C <;> simp [keep, zero, hi, hx0]
      have hp := h.deleted_piece hx
      rw [hk, plus_zero] at hp
      exact ⟨hp, hx0⟩
    · exact fun hx => ⟨fun _ hy => h.sub hx.1 _ hy.1, hx.2⟩
  have hp := proj_dim C (Linear.perp K) (by
    intro x hx v hv
    rw [dot_comm, dot_keep]
    have hz : restrictRetained C v = zero _ := funext fun j => hv.2 _ (retainedPos_mem C j)
    rw [hz, dot_zero_left])
  rw [hfull, dim_top, hcut] at hp
  have := dim_add_dim_perp hK
  unfold defect
  omega

private def selects (h : SelfOrthogonal C) (x : Word n) : Prop :=
  ∀ i, i ∉ retainedIdx C → (x (h.mate i) = true ↔ ¬x i = true)

private theorem selects_of_shadow (h : SelfOrthogonal C) {x : Word n} (hx : Shadow C x) :
    h.selects x := by
  intro i hi
  have hp := h.pair hi
  have hxi := hx _ hp.2.1
  rw [pair_weight (Ne.symm hp.1), dot_comm, dot_add, dot_unit, dot_unit] at hxi
  change (x i ^^ x (h.mate i)) = true at hxi
  grind

/-- Each shadow word meets every deleted pair exactly once. -/
theorem reduced_shadow_weight (h : SelfOrthogonal C) {x : Word n} (hx : Shadow C x) :
    reducedLength C + 2 * weight x = n + 2 * weight (restrictRetained C x) := by
  have ht := size_restrict C (fun _ => True)
  simp only [size_all, and_true] at ht
  have hd := h.count_pairs (fun i => i ∉ retainedIdx C) (fun i => x i = true)
    (fun _ hi => ⟨hi, (h.pair hi).2.2.1⟩) (h.selects_of_shadow hx)
  have hw := size_restrict C (fun i => x i = true)
  unfold weight restrictRetained
  omega

theorem reduced_shadow (h : SelfOrthogonal C) {x : Word n} (hx : Shadow C x) :
    Shadow (reducedCode C) (restrictRetained C x) := by
  rintro _ ⟨c, hc, rfl⟩
  rw [← dot_keep, ← weight_keep]
  exact hx _ (h.zero_deleted_mem hc)

private theorem shadow_of_selects (h : SelfOrthogonal C) {x : Word n} (sel : h.selects x)
    (hz : Shadow (reducedCode C) (restrictRetained C x)) : Shadow C x := by
  intro c hc
  let p := fun i => i ∉ retainedIdx C ∧ c i = true
  have hd := h.count_pairs p (fun i => x i = true)
    (fun i hi => ⟨hi.1, (h.pair hi.1).2.2.1, (h.paired (h.sub hc) i hi.1).symm.trans hi.2⟩)
    (fun i hi => sel i hi.1)
  have hw : weight c = weight (restrictRetained C c) + size p :=
    size_restrict C (fun i => c i = true)
  have hdot : size (fun i => x i = true ∧ c i = true) =
      size (fun j => restrictRetained C x j = true ∧ restrictRetained C c j = true) +
        size (fun i => p i ∧ x i = true) := by
    rw [size_restrict C (fun i => x i = true ∧ c i = true)]
    congr 1
    apply size_eq
    unfold p
    grind
  have hs := hz (restrictRetained C c) ⟨c, hc, rfl⟩
  unfold dot at hs ⊢
  rw [hdot]
  have hs' := Bool.eq_iff_iff.mp hs
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq] at hs' ⊢
  omega

/-- Extend a reduced shadow word by choosing the first coordinate in each pair. -/
theorem lift_shadow (h : SelfOrthogonal C) {z : Word (reducedLength C)}
    (hz : Shadow (reducedCode C) z) :
    ∃ x, Shadow C x ∧ restrictRetained C x = z := by
  let a := fun i : Fin n => decide (i.val < (h.mate i).val)
  let x := fill C z a
  have he : restrictRetained C x = z := restrict_fill C _ _
  have hs : h.selects x := by
    intro i hi
    have hj := (h.pair hi).2.2.1
    simpa [x, fill, a, hi, hj] using h.choose_lower i hi
  exact ⟨x, h.shadow_of_selects hs (by rw [he]; exact hz), he⟩

theorem reduced_shadow_min (h : SelfOrthogonal C) {x : Word n} (hx : Shadow C x)
    (least : ∀ y, Shadow C y → weight x ≤ weight y) :
    ∀ z, Shadow (reducedCode C) z → weight (restrictRetained C x) ≤ weight z := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := h.lift_shadow hz
  have := h.reduced_shadow_weight hx
  have := h.reduced_shadow_weight hy
  have := least y hy
  omega

/-- The gap between the length and twice the shadow minimum is unchanged. -/
theorem reduced_shadow_iff (h : SelfOrthogonal C) {b : Nat} :
    (∀ x, Shadow C x → n ≤ 2 * weight x + b) ↔
      (∀ z, Shadow (reducedCode C) z → reducedLength C ≤ 2 * weight z + b) := by
  constructor
  · intro hc z hz
    obtain ⟨x, hx, rfl⟩ := h.lift_shadow hz
    have := h.reduced_shadow_weight hx
    have := hc x hx
    omega
  · intro hr x hx
    have := h.reduced_shadow_weight hx
    have := hr _ (h.reduced_shadow hx)
    omega

end SelfOrthogonal
end
end FJ.BinaryShadows
