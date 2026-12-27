import FJ.Lattices.LongShadows.CircuitsWords

/-!
# The selector excludes long circuits

A shortest circuit of size at least four cannot be closed. An extra
point in its span splits it into two triangles. This leaves a four-point
circuit, and the selector on that circuit with the extra point requires
a second extra point. The two pair representations then force every
surviving nonempty mask to have weight four, a contradiction.
-/
namespace FJ.Lattices.LongShadows.Circuits

open FJ.BinaryShadows

variable {m : Nat} {H : IntVec m → Prop} {p d c a b x : Word m} {i j : Fin m}

/-- A position outside a support, represented by a subset of it. -/
structure Extra (H : IntVec m → Prop) (p : Word m) (i : Fin m) (a : Word m) : Prop where
  out : p i = false
  sub : Below a p
  rel : Rel H (unit i ⊞ a)

theorem closed_or_extra (hH : IsIntSubgroup H) (hp : Binary H p) :
    Closed H (support p) ∨ ∃ i a, Extra H p i a := by
  by_cases he : ∃ i a, Extra H p i a
  · exact .inr he
  left
  intro i a ha hr
  apply Classical.byContradiction
  intro hn
  have hi := Bool.eq_false_iff.mpr (fun h => hn (mem_support.mpr h))
  have hs : Below a p := fun l hl => mem_support.mp (ha _ hl)
  have hb := hp.of_below hs
  have hd := double_mem hH (bits a) (fun l hl => hb l (by
    cases h : a l
    · simp [bits, h] at hl
    · rfl))
  have ht : Two H i := by
    have e : smulInt 2 (unitInt i) =
        addInt (smulInt 2 (subInt (unitInt i) (bits a))) (smulInt 2 (bits a)) := by
      funext l; simp only [smulInt, addInt, subInt]; omega
    rw [Two, e]
    exact hH.add_mem (hH.smul_mem 2 hr) hd
  refine he ⟨i, a, hi, hs, (binary_unit.mpr ht).add hb, ?_⟩
  have e : bits (unit i ⊞ a) =
      addInt (subInt (unitInt i) (bits a)) (smulInt 2 (bits a)) := by
    funext l
    by_cases h : l = i
    · subst l; simp [unit, bits, unitInt, addInt, smulInt, subInt, hs.false_of_false hi]
    · cases h' : a l <;> simp [unit, bits, unitInt, addInt, smulInt, subInt, h, Ne.symm h, h']
  rw [e]
  exact hH.add_mem hr hd

namespace Extra

theorem bit (e : Extra H p i a) : (unit i ⊞ a) i = true := by
  simp [unit, e.sub.false_of_false e.out]

theorem binary (e : Extra H p i a) (hp : Binary H p) : Binary H (unit i ⊞ p) :=
  (binary_unit.mpr (e.rel.1 _ e.bit)).add hp

theorem compl (e : Extra H d i a) (hH : IsIntSubgroup H) (hd : Rel H d) :
    Extra H d i (a ⊞ d) := by
  refine ⟨e.out, e.sub.add (Below.refl d), ?_⟩
  rw [← plus_assoc]
  exact (linear_rel hH).add_mem e.rel hd

/-- Eliminate an extra generator from another point's representation. -/
theorem remove (e : Extra H d i a) (hH : IsIntSubgroup H)
    (e' : Extra H (unit i ⊞ d) j b) : i ≠ j ∧ ∃ x, Extra H d j x := by
  have hn : i ≠ j := by
    intro he
    subst j
    have := e'.out
    simp [unit, e.out] at this
  have hj : d j = false := by simpa [unit, hn] using e'.out
  refine ⟨hn, ?_⟩
  cases h : b i with
  | false => exact ⟨b, hj, below_erase e'.sub h, e'.rel⟩
  | true =>
    refine ⟨b ⊞ (unit i ⊞ a), hj,
      below_erase (e'.sub.add (below_insert_both e.sub e.out)) ?_, ?_⟩
    · simp only [plus_apply b, h, e.bit, Bool.xor_self]
    · rw [← plus_assoc]
      exact (linear_rel hH).add_mem e'.rel e.rel

/-- A representation on a circuit, together with the represented point,
is itself a circuit. -/
theorem circuit (e : Extra H d i a) (s : Simple H) (hd : Circuit H d) :
    Circuit H (unit i ⊞ a) := by
  have hlin := linear_rel s.subgroup
  have hproper : a ≠ d := by
    intro h
    have hh := hlin.add_mem e.rel hd.rel
    rw [h, plus_assoc, plus_self, plus_zero] at hh
    exact s.no_unit i hh
  have hsmall : ∀ y, Rel H y → Below y (unit i ⊞ a) → y i = false → y = zero m := by
    intro y hy hb hi
    have hya := below_erase hb hi
    rcases hd.minimal y hy (hya.trans e.sub) with h | h
    · exact h
    · subst y; exact False.elim (hproper (e.sub.antisymm hya))
  refine ⟨e.rel, ?_, ?_⟩
  · intro h
    have := e.bit
    rw [h] at this
    exact Bool.false_ne_true this
  · intro y hy hb
    cases hi : y i with
    | false => exact .inl (hsmall y hy hb hi)
    | true =>
      right
      apply add_zero_iff.mp
      apply hsmall _ (hlin.add_mem hy e.rel) (hb.add (Below.refl _))
      simp only [plus_apply y, hi, e.bit, Bool.xor_self]

end Extra

/-- Extending a functional across an added point only requires checking
the single relation giving that point. -/
theorem Ann.extend (hc : Ann H p c) (hH : IsIntSubgroup H)
    (e : Extra H p i a) (he : dot c (unit i ⊞ a) = false) : Ann H (unit i ⊞ p) c := by
  intro y hy hb
  cases hi : y i with
  | false => exact hc _ hy (below_erase hb hi)
  | true =>
    have hsub : Below (y ⊞ (unit i ⊞ a)) p := by
      apply below_erase (hb.add (below_insert_both e.sub e.out))
      simp only [plus_apply y, hi, e.bit, Bool.xor_self]
    have h := hc _ ((linear_rel hH).add_mem hy e.rel) hsub
    rw [dot_add_right, he, Bool.xor_false] at h
    exact h

/-- On a circuit exactly the even subwords vanish on all relations. -/
theorem Circuit.ann (hd : Circuit H d) (hc : Below c d) (he : weight c % 2 = 0) :
    Ann H d c := by
  intro y hy hb
  rcases hd.minimal _ hy hb with h | h
  · rw [h, dot_zero_right]
  · rw [h]; exact hc.dot_iff.mpr he

/-- When all negatives lie on a relation, at most half as many distinct
positive weights can survive. -/
theorem Selector.even_bound (hs : Selector H)
    (hp : Binary H p) (hd : Rel H d) (hsub : Below d p)
    (hc : Below c d) (ha : Ann H p c) (hcl : Closed H (support p)) :
    2 * weight c ≤ weight p + weight c / 2 := by
  let ws := (List.range (weight c / 2)).map (fun j => 2 * (j + 1))
  have hw : ∀ x, Below x c → Ann H p x → weight x = 0 ∨ weight x ∈ ws := by
    intro x hx hax
    have he := (hx.trans hc).dot_iff.mp (hax _ hd hsub)
    have hl := hx.weight_le
    by_cases h : weight x = 0
    · exact .inl h
    · right
      apply List.mem_map.mpr
      exact ⟨weight x / 2 - 1, List.mem_range.mpr (by omega), by omega⟩
  have h := (hs.words hp (hc.trans hsub) ha ws hw).2 hcl
  simpa [ws] using h

/-- Negate as many positions as possible, keeping the total even. -/
theorem Circuit.not_closed (hd : Circuit H d) (hs : Selector H) (hl : 4 ≤ weight d) :
    ¬ Closed H (support d) := by
  obtain ⟨c, hc, he, hw⟩ : ∃ c, Below c d ∧ weight c % 2 = 0 ∧ weight d ≤ weight c + 1 := by
    by_cases h : weight d % 2 = 0
    · exact ⟨d, Below.refl _, h, by omega⟩
    obtain ⟨i, hi⟩ := exists_true_of_ne_zero hd.ne
    have hb := below_unit_iff.mpr hi
    have hw := hb.weight_add
    rw [weight_unit] at hw
    exact ⟨unit i ⊞ d, hb.add (Below.refl _), by omega, by omega⟩
  intro hcl
  have := hs.even_bound hd.rel.1 hd.rel (Below.refl _) hc (hd.ann hc he) hcl
  omega

/-- A shortest circuit among those of size at least four. -/
structure Shortest (H : IntVec m → Prop) (d : Word m) : Prop where
  circuit : Circuit H d
  large : 4 ≤ weight d
  minimal : ∀ y, Circuit H y → weight y < weight d → weight y ≤ 3

/-- Each extra point partitions the circuit into two pairs. -/
theorem Shortest.split (h : Shortest H d) (s : Simple H) (e : Extra H d i a) :
    weight d = 4 ∧ weight a = 2 := by
  have e' := e.compl s.subgroup h.circuit.rel
  have hc := e.circuit s h.circuit
  have hc' := e'.circuit s h.circuit
  have hl := s.min_weight hc.rel hc.ne
  have hl' := s.min_weight hc'.rel hc'.ne
  have he := weight_insert (e.sub.false_of_false e.out)
  have he' := weight_insert (e'.sub.false_of_false e'.out)
  have hw := e.sub.weight_add
  have hu := h.minimal _ hc (by omega)
  have hu' := h.minimal _ hc' (by omega)
  omega

theorem Shortest.ann (h : Shortest H d) (s : Simple H) (e : Extra H d i a) :
    Ann H (unit i ⊞ d) d := by
  obtain ⟨hl, ha⟩ := h.split s e
  apply (h.circuit.ann (Below.refl _) (by omega)).extend s.subgroup e
  rw [dot_comm, dot_add, dot_unit, e.out, e.sub.dot_iff.mpr (by omega)]
  rfl

/-- With a single extra point the closed bound would read `8 ≤ 5 + 2`. -/
theorem Shortest.two_extras (h : Shortest H d) (s : Simple H) (hs : Selector H) :
    ∃ i j a b, i ≠ j ∧ Extra H d i a ∧ Extra H d j b := by
  obtain ⟨i, a, e⟩ := (closed_or_extra s.subgroup h.circuit.rel.1).resolve_left
    (h.circuit.not_closed hs h.large)
  have hb := e.binary h.circuit.rel.1
  rcases closed_or_extra s.subgroup hb with hc | ⟨j, b, e'⟩
  · have hbound := hs.even_bound hb h.circuit.rel (below_insert e.out) (Below.refl _)
      (h.ann s e) hc
    rw [weight_insert e.out, (h.split s e).1] at hbound
    omega
  · obtain ⟨hne, b', hb'⟩ := e.remove s.subgroup e'
    exact ⟨i, j, a, b', hne, e, hb'⟩

/-- A surviving pair must be one of the two pairs representing the
extra point. Its intersection with either pair has even size. -/
theorem Shortest.forced_pair (h : Shortest H d) (s : Simple H) (e : Extra H d i a)
    (hp : Below (unit i ⊞ d) p) (hb : Below x d) (ha : Ann H p x) (hw : weight x = 2) :
    Rel H (unit i ⊞ x) := by
  obtain ⟨hl, hpair⟩ := h.split s e
  have he := ha _ e.rel ((below_insert_both e.sub e.out).trans hp)
  rw [dot_comm, dot_add, dot_unit, hb.false_of_false e.out, Bool.false_xor, dot_comm] at he
  have hsub := hb.add e.sub
  have hsize := hsub.weight_le
  have hmod := weight_add_mod4 x a
  rw [he, hw, hpair] at hmod
  simp at hmod
  rcases (by omega : weight (x ⊞ a) = 0 ∨ weight (x ⊞ a) = weight d) with hz | heq
  · rw [add_zero_iff.mp (weight_eq_zero_iff.mp hz)]
    exact e.rel
  · have he' : x = a ⊞ d := by
      rw [← hsub.eq_of_weight heq, plus_comm x a, ← plus_assoc, plus_self, zero_plus]
    rw [he']
    exact (e.compl s.subgroup h.circuit.rel).rel

/-- Two distinct extra points cannot both be represented by the same
pair. Thus on their union with the circuit the only nonzero weight is four. -/
theorem Shortest.absurd (h : Shortest H d) (s : Simple H) (hs : Selector H) : False := by
  obtain ⟨i, j, a, b, hne, e, e'⟩ := h.two_extras s hs
  have hl := (h.split s e).1
  have e2 : Extra H (unit i ⊞ d) j b :=
    ⟨by simp [unit, hne, e'.out], e'.sub.trans (below_insert e.out), e'.rel⟩
  let p := unit j ⊞ (unit i ⊞ d)
  have hd : Below d p := (below_insert e.out).trans (below_insert e2.out)
  have hb : Binary H p := e2.binary (e.binary h.circuit.rel.1)
  have hann : Ann H p d := by
    apply (h.ann s e).extend s.subgroup e2
    have := (h.split s e').2
    rw [dot_comm, dot_add, dot_unit, e'.out, e'.sub.dot_iff.mpr (by omega)]
    rfl
  have hw : ∀ x, Below x d → Ann H p x → weight x = 0 ∨ weight x ∈ [4] := by
    intro x hxd hx
    have he := hxd.dot_iff.mp (hx d h.circuit.rel hd)
    have hle := hxd.weight_le
    have hnot : weight x ≠ 2 := by
      intro hx2
      have ha := h.forced_pair s e (below_insert e2.out) hxd hx hx2
      have hc := h.forced_pair s e' (below_insert_both (below_insert e.out) e2.out) hxd hx hx2
      have hsum := (linear_rel s.subgroup).add_mem ha hc
      rw [plus_assoc, plus_comm x (unit j ⊞ x), plus_assoc (unit j), plus_self, plus_zero] at hsum
      exact hne (s.eq_of_pair hsum)
    simp only [List.mem_singleton]
    omega
  have hbound := (hs.words hb hd hann [4] hw).1
  simp [hl] at hbound

theorem circuit_weight (s : Simple H) (hs : Selector H) (hd : Circuit H d) :
    weight d = 3 := by
  have hlo := s.min_weight hd.rel hd.ne
  apply Classical.byContradiction
  intro hn
  let bad := fun l => ∃ x : Word m, Circuit H x ∧ 4 ≤ weight x ∧ weight x = l
  obtain ⟨l, ⟨x, hx, hw, rfl⟩, hmin⟩ :=
    exists_min_nat bad ⟨weight d, d, hd, by omega, rfl⟩
  have h : Shortest H x := by
    refine ⟨hx, hw, ?_⟩
    intro y hy hlt
    apply Classical.byContradiction
    intro hh
    exact hmin _ hlt ⟨y, hy, by omega, rfl⟩
  exact h.absurd s hs

end FJ.Lattices.LongShadows.Circuits
