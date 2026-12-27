import FJ.Lattices.LongShadows.CyclesChain
import FJ.Lattices.LongShadows.CircuitsBasic

/-!
# Initial paths on binary labels

Until a higher-order pivot is used, every label in a pivot coset is
binary. Relations on blocks disjoint from the previous pivots can still
be tested in the quotient. A triangle therefore gives one singleton and
one balanced step. Changing the first vertex leaves the subgroup after
the second step unchanged.
-/

namespace FJ.Lattices.LongShadows.LabelBinary

open Circuits

variable {m : Nat} {H J K : IntVec m → Prop} {I B : List (Fin m)} {i j a b c : Fin m}
  {x : IntVec m}

private def BinaryOnly (H : IntVec m → Prop) (x : IntVec m) : Prop :=
  ∀ i, x i ≠ 0 → Two H i

private def BinaryPivots (H : IntVec m → Prop) (I B : List (Fin m)) : Prop :=
  ∀ i, i ∈ I ∨ i ∈ B → Two H i

private def Unused (I B : List (Fin m)) (i : Fin m) : Prop := i ∉ I ∧ i ∉ B

private theorem unit_binary (hi : Two H i) : BinaryOnly H (unitInt i) := by
  intro j hj
  by_cases e : j = i
  · exact e.symm ▸ hi
  · simp [unitInt, e] at hj

private theorem diff_binary (hi : Two H i) (hj : Two H j) :
    BinaryOnly H (subInt (unitInt j) (unitInt i)) := by
  intro l hl
  by_cases h : l = i
  · exact h.symm ▸ hi
  by_cases g : l = j
  · exact g.symm ▸ hj
  simp [subInt, unitInt, h, g] at hl

private theorem sum_zero (hi : i ∉ I) : labelSum I i = 0 := by
  induction I with
  | nil => rfl
  | cons j I ih =>
    simp only [List.mem_cons, not_or] at hi
    simp [labelSum, addInt, unitInt, hi.1, ih hi.2]

private theorem represent (p : LabelPath H J I B) (hp : BinaryPivots H I B)
    (hx : J x) :
    ∃ z, H (subInt x z) ∧ BinaryOnly H z ∧ ∀ i, Unused I B i → z i = 0 := by
  obtain ⟨S, T, hs, ht, he⟩ := p.expression hx
  have hz : ∀ i, Unused I B i → addInt (labelSum S) (labelSum T) i = 0 := by
    intro i hi
    rw [addInt, sum_zero (I := S) (fun h => hi.1 (hs.subset h)),
      sum_zero (I := T) (fun h => hi.2 (ht.subset h))]
    rfl
  refine ⟨_, he, ?_, hz⟩
  intro i hi
  apply hp
  by_cases h : i ∈ I
  · exact .inl h
  · right
    exact Classical.byContradiction fun g => hi (hz i ⟨h, g⟩)

private theorem normalize (p : LabelPath H J I B) (hp : BinaryPivots H I B)
    (hx : J x) (hb : BinaryOnly H x) :
    ∃ y, H y ∧ BinaryOnly H y ∧ ∀ i, Unused I B i → y i = x i := by
  obtain ⟨z, he, hz, h0⟩ := represent p hp hx
  refine ⟨_, he, ?_, ?_⟩
  · intro j hj
    by_cases h : x j = 0
    · exact hz j fun g => hj (by simp [subInt, g, h])
    · exact hb j h
  · intro i hi
    simp [subInt, h0 i hi]

private theorem same_binary (p : LabelPath H J I B) (hH : IsIntSubgroup H)
    (hp : BinaryPivots H I B) (hi : Two H i)
    (he : J (subInt (unitInt j) (unitInt i))) : Two H j := by
  obtain ⟨z, hm, hz, _⟩ := represent p hp he
  have eq : smulInt 2 (unitInt j) =
      addInt (addInt (smulInt 2 (subInt (subInt (unitInt j) (unitInt i)) z)) (smulInt 2 z))
        (smulInt 2 (unitInt i)) := by
    funext l; simp only [smulInt, subInt, addInt]; omega
  unfold Two
  rw [eq]
  exact hH.add_mem (hH.add_mem (hH.smul_mem 2 hm) (double_mem hH z hz)) hi

/-- The properties of one oriented triangle. -/
private structure Line (H : IntVec m → Prop) (a b c : Fin m) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  twoA : Two H a
  twoB : Two H b
  twoC : Two H c
  rel : H (addInt (addInt (unitInt a) (unitInt b)) (unitInt c))
  parity : ∀ x, H x → BinaryOnly H x → x a % 2 = x b % 2 ∧ x b % 2 = x c % 2

private theorem Line.swap (l : Line H a b c) : Line H b a c := by
  refine ⟨Ne.symm l.ab, l.bc, l.ac, l.twoB, l.twoA, l.twoC, ?_, ?_⟩
  · have eq : addInt (unitInt b) (unitInt a) = addInt (unitInt a) (unitInt b) := by
      funext i; simp only [addInt, Int.add_comm]
    rw [eq]; exact l.rel
  · intro x hx hb
    obtain ⟨h, g⟩ := l.parity x hx hb
    exact ⟨h.symm, h.trans g⟩

private theorem Line.step (l : Line H a b c) (hH : IsIntSubgroup H)
    (p : LabelPath H J I B) (hp : BinaryPivots H I B)
    (ha : Unused I B a) (hb : Unused I B b) (hc : Unused I B c) :
    LabelPath H (labelJoin (labelJoin J a) c) (a :: I) (c :: B) := by
  have fresh : ¬J (unitInt a) := by
    intro h
    obtain ⟨y, hy, hbin, ey⟩ := normalize p hp h (unit_binary l.twoA)
    have hpar := (l.parity y hy hbin).1
    simp [ey _ ha, ey _ hb, unitInt, Ne.symm l.ab] at hpar
  have one : labelSingle J a := by
    intro j h
    by_cases e : j = a
    · exact e
    have hj := same_binary p hH hp l.twoA h
    obtain ⟨y, hy, hbin, ey⟩ := normalize p hp h (diff_binary l.twoA hj)
    obtain ⟨h1, h2⟩ := l.parity y hy hbin
    rw [ey _ ha, ey _ hb] at h1
    rw [ey _ hb, ey _ hc] at h2
    by_cases e' : b = j
    · subst j
      simp [subInt, unitInt, Ne.symm l.ab, Ne.symm l.bc, Ne.symm l.ac] at h2
    · simp [subInt, unitInt, Ne.symm e, e', Ne.symm l.ab] at h1
  have q := p.single fresh (p.contains l.twoA) one
  have hp' : BinaryPivots H (a :: I) B := by
    intro j hj
    by_cases h : j = a
    · exact h.symm ▸ l.twoA
    · apply hp; simpa [h] using hj
  have new : ¬labelJoin J a (unitInt c) := by
    intro h
    obtain ⟨y, hy, hbin, ey⟩ := normalize q hp' h (unit_binary l.twoC)
    have hb' : Unused (a::I) B b := ⟨by simp [Ne.symm l.ab, hb.1], hb.2⟩
    have hc' : Unused (a::I) B c := ⟨by simp [Ne.symm l.ac, hc.1], hc.2⟩
    have hpar := (l.parity y hy hbin).2
    simp [ey _ hb', ey _ hc', unitInt, l.bc] at hpar
  have many : ¬labelSingle (labelJoin J a) c := by
    intro one'
    apply l.bc
    apply one' b
    right
    apply p.contains
    have eq : subInt (subInt (unitInt b) (unitInt c)) (unitInt a) =
        subInt (subInt (addInt (addInt (unitInt a) (unitInt b)) (unitInt c))
          (smulInt 2 (unitInt a))) (smulInt 2 (unitInt c)) := by
      funext i; simp only [subInt, addInt, smulInt]; omega
    rw [eq]
    exact hH.sub_mem (hH.sub_mem l.rel l.twoA) l.twoC
  exact q.balanced new (q.contains l.twoC) many

private theorem join_le (hK : IsIntSubgroup K) (h : ∀ x, J x → K x) (hi : K (unitInt i)) :
    ∀ x, labelJoin J i x → K x := by
  intro x hx
  rcases hx with hx | hx
  · exact h x hx
  · have he : x = addInt (subInt x (unitInt i)) (unitInt i) := by
      funext j; simp only [subInt, addInt]; omega
    rw [he]; exact hK.add_mem (h _ hx) hi

private theorem Line.join_le (l : Line H a b c) (hJ : IsIntSubgroup J) (h : ∀ x, H x → J x) :
    ∀ x, labelJoin (labelJoin J a) c x → labelJoin (labelJoin J b) c x := by
  have hB := labelJoin_subgroup hJ (h _ l.twoB)
  have hK := labelJoin_subgroup (i := c) hB (.inl (h _ l.twoC))
  have hc := labelJoin_pivot hB c
  have hb : labelJoin (labelJoin J b) c (unitInt b) := .inl (labelJoin_pivot hJ b)
  have hs : labelJoin (labelJoin J b) c (addInt (addInt (unitInt a) (unitInt b)) (unitInt c)) :=
    .inl (.inl (h _ l.rel))
  have ha : labelJoin (labelJoin J b) c (unitInt a) := by
    have eq : unitInt a = subInt (subInt (addInt (addInt (unitInt a) (unitInt b))
        (unitInt c)) (unitInt c)) (unitInt b) := by
      funext j; simp only [addInt, subInt]; omega
    rw [eq]; exact hK.sub_mem (hK.sub_mem hs hc) hb
  exact LabelBinary.join_le hK (LabelBinary.join_le hK (fun _ hx => .inl (.inl hx)) ha) hc

private theorem Line.join_swap (l : Line H a b c) (hJ : IsIntSubgroup J) (h : ∀ x, H x → J x) :
    labelJoin (labelJoin J a) c = labelJoin (labelJoin J b) c := by
  funext x
  exact propext ⟨l.join_le hJ h x, l.swap.join_le hJ h x⟩

variable {t u : Triple m} {S : List (Fin m)} {T : List (Triple m)} {f : Triple m → Fin m}

private theorem unique_row (blocks : BinaryBlocks H) (ht : t ∈ blocks.triangles)
    (hu : u ∈ blocks.triangles) (h : i ∈ row t) (h' : i ∈ row u) : t = u := by
  have hn := (List.nodup_append.mp blocks.nodup).2.1
  have hp := (List.pairwise_flatMap.mp hn).2
  let R := fun t u => i ∈ row t → i ∈ row u → t = u
  have hl : blocks.triangles.Pairwise R := hp.imp fun h a b => (h i a i b rfl).elim
  have hr : blocks.triangles.Pairwise (flip R) := hp.imp fun h a b => (h i b i a rfl).elim
  exact List.Pairwise.forall_of_forall_of_flip (fun _ _ _ _ => rfl) hl hr ht hu h h'

private theorem line (blocks : BinaryBlocks H) (ht : t ∈ blocks.triangles) :
    Line H t.1 t.2.1 t.2.2 := by
  have ⟨_, hn, hdis⟩ := List.nodup_append.mp blocks.nodup
  have hrow : (row t).Nodup := (List.pairwise_flatMap.mp hn).1 t ht
  simp [row] at hrow
  have htwo : ∀ i ∈ row t, Two H i := fun i hi =>
    (blocks.cover i).mp (List.mem_append.mpr (.inr (List.mem_flatMap_of_mem ht hi)))
  refine ⟨hrow.1.1, hrow.1.2, hrow.2, htwo _ (by simp [row]), htwo _ (by simp [row]),
    htwo _ (by simp [row]), ?_, fun x hx hb => ((blocks.rel_int x hb).mp hx).2 t ht⟩
  let y := fun i => decide (i ∈ row t)
  have heq : addInt (addInt (unitInt t.1) (unitInt t.2.1)) (unitInt t.2.2) = bits y := by
    funext j
    simp only [addInt, unitInt, bits, y, decide_eq_true_eq, row, List.mem_cons,
      List.not_mem_nil, or_false]
    split <;> split <;> split <;> grind
  rw [heq, blocks.rel y (fun i hi => htwo i (of_decide_eq_true hi))]
  constructor
  · intro j hj
    exact decide_eq_false_iff_not.mpr fun h => hdis j hj j (List.mem_flatMap_of_mem ht h) rfl
  · intro u hu
    by_cases h : u = t
    · subst u; simp [y, row]
    · have hnot : ∀ i ∈ row u, i ∉ row t := fun i hi h' => h (unique_row blocks hu ht hi h')
      simp [y, hnot u.1 (by simp [row]), hnot u.2.1 (by simp [row]),
        hnot u.2.2 (by simp [row])]

private def Choice (f : Triple m → Fin m) : Prop := ∀ t, f t = t.1 ∨ f t = t.2.1

private def Initial (H J : IntVec m → Prop) (S : List (Fin m)) (T : List (Triple m)) : Prop :=
  ∀ f, Choice f → LabelPath H J (S ++ T.map f) (T.map fun t => t.2.2)

private theorem subset (hf : Choice f) {i : Fin m}
    (hi : i ∈ S ++ T.map f ∨ i ∈ T.map (fun t => t.2.2)) :
    i ∈ S ++ T.flatMap row := by
  rcases hi with hi | hi
  · rcases List.mem_append.mp hi with hi | hi
    · exact List.mem_append.mpr (.inl hi)
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hi
    exact List.mem_append.mpr (.inr (List.mem_flatMap_of_mem ht (by
      rcases hf t with h | h <;> simp [h, row])))
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hi
    exact List.mem_append.mpr (.inr (List.mem_flatMap_of_mem ht (by simp [row])))

private theorem pivots (blocks : BinaryBlocks H) (hs : S ⊆ blocks.singles)
    (ht : T ⊆ blocks.triangles) (hf : Choice f) :
    BinaryPivots H (S ++ T.map f) (T.map (fun t => t.2.2)) := by
  intro i hi
  apply (blocks.cover i).mp
  rcases List.mem_append.mp (subset hf hi) with hi | hi
  · exact List.mem_append.mpr (.inl (hs hi))
  · obtain ⟨t, h, h'⟩ := List.mem_flatMap.mp hi
    exact List.mem_append.mpr (.inr (List.mem_flatMap_of_mem (ht h) h'))

private theorem triangle_steps (blocks : BinaryBlocks H) (ht : T ⊆ blocks.triangles)
    (hn : (T.flatMap row).Nodup) : ∃ J, Initial H J [] T := by
  induction T with
  | nil => exact ⟨H, fun _ _ => .start⟩
  | cons t T ih =>
    rw [List.flatMap_cons, List.nodup_append] at hn
    have hs : T ⊆ blocks.triangles := fun _ h => ht (List.mem_cons_of_mem _ h)
    obtain ⟨J, initial⟩ := ih hs hn.2.1
    have l := line blocks (t := t) (ht (by simp))
    refine ⟨labelJoin (labelJoin J t.1) t.2.2, ?_⟩
    intro f hf
    have p := initial f hf
    have hp := pivots blocks (S := []) (by simp) hs hf
    have hfree : ∀ i ∈ row t, Unused ([] ++ T.map f) (T.map fun t => t.2.2) i := by
      intro i hi
      have h : ¬(i ∈ [] ++ T.map f ∨ i ∈ T.map fun t => t.2.2) := by
        intro h
        exact hn.2.2 i hi i (subset hf h) rfl
      exact ⟨fun h' => h (.inl h'), fun h' => h (.inr h')⟩
    have ha := hfree t.1 (by simp [row])
    have hb := hfree t.2.1 (by simp [row])
    have hc := hfree t.2.2 (by simp [row])
    rw [List.map_cons, List.map_cons]
    rcases hf t with h | h
    · rw [h]; exact l.step blocks.subgroup p hp ha hb hc
    · rw [h, l.join_swap (p.subgroup blocks.subgroup) (fun _ hx => p.contains hx)]
      exact l.swap.step blocks.subgroup p hp hb ha hc

private theorem initial_steps (blocks : BinaryBlocks H) (hs : S ⊆ blocks.singles)
    (hn : (S ++ blocks.triangles.flatMap row).Nodup) :
    ∃ J, Initial H J S blocks.triangles := by
  induction S with
  | nil => exact triangle_steps blocks (fun _ h => h) hn
  | cons i S ih =>
    rw [List.cons_append, List.nodup_cons] at hn
    have hs' : S ⊆ blocks.singles := fun _ h => hs (List.mem_cons_of_mem _ h)
    obtain ⟨J, initial⟩ := ih hs' hn.2
    have hi : i ∈ blocks.singles := hs (by simp)
    have h2 := (blocks.cover i).mp (List.mem_append.mpr (.inl hi))
    refine ⟨labelJoin J i, ?_⟩
    intro f hf
    have p := initial f hf
    have hp := pivots blocks hs' (fun _ h => h) hf
    have hfree : Unused (S ++ blocks.triangles.map f) (blocks.triangles.map (fun t => t.2.2)) i :=
      ⟨fun h => hn.1 (subset hf (.inl h)), fun h => hn.1 (subset hf (.inr h))⟩
    have fresh : ¬J (unitInt i) := by
      intro h
      obtain ⟨y, hy, hbin, ey⟩ := normalize p hp h (unit_binary h2)
      have e := ((blocks.rel_int _ hbin).mp hy).1 i hi
      simp [ey _ hfree, unitInt] at e
    have one : labelSingle J i := by
      intro j hj
      by_cases e : j = i
      · exact e
      have hb := same_binary p blocks.subgroup hp h2 hj
      obtain ⟨y, hy, hbin, ey⟩ := normalize p hp hj (diff_binary h2 hb)
      have hpar := ((blocks.rel_int _ hbin).mp hy).1 i hi
      simp [ey _ hfree, subInt, unitInt, Ne.symm e] at hpar
    exact p.single fresh (p.contains h2) one

variable {k : Nat}

private theorem first_flip (paths : LabelPaths H k) (blocks : BinaryBlocks H)
    (init : Initial H J blocks.singles blocks.triangles)
    (q : LabelPath J K I B) (hf : ∀ i, K (unitInt i)) (ht : t ∈ blocks.triangles) :
    LabelCanFlip H (I ++ (blocks.singles ++ blocks.triangles.map Prod.fst)) t.1 := by
  let f := fun u : Triple m => if u.1 = t.1 then u.2.1 else u.1
  have hc : Choice f := by intro u; unfold f; split <;> simp
  have original := (init Prod.fst (fun _ => .inl rfl)).append q
  have changed := (init f hc).append q
  obtain ⟨χ, hχ, hi, _⟩ := paths.signs original hf (fun _ => false)
  obtain ⟨δ, hδ, gi, gb⟩ := paths.signs changed hf (fun _ => true)
  have h2 : δ (unitInt t.2.1) = true := by
    apply gi
    exact List.mem_append.mpr (.inr (List.mem_append.mpr
      (.inr (List.mem_map.mpr ⟨t, ht, by simp [f]⟩))))
  have h3 : δ (unitInt t.2.2) = true := by
    apply gb
    exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨t, ht, rfl⟩))
  have h1 := hδ.vanish _ (line blocks ht).rel
  rw [hδ.add, hδ.add, h2, h3, Bool.xor_assoc, Bool.xor_self, Bool.xor_false] at h1
  refine ⟨_, hχ.xor hδ, ?_⟩
  intro i hmem
  rw [hi i hmem]
  by_cases e : i = t.1
  · simp [e, h1]
  have hmem' : i ∈ I ++ (blocks.singles ++ blocks.triangles.map f) := by
    rcases List.mem_append.mp hmem with h | h
    · exact List.mem_append.mpr (.inl h)
    rcases List.mem_append.mp h with h | h
    · exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl h)))
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
    exact List.mem_append.mpr (.inr (List.mem_append.mpr
      (.inr (List.mem_map.mpr ⟨u, hu, if_neg e⟩))))
  simp [gi i hmem', e]

/-- Process the binary blocks first, and complete the path. Switching
the first pivot in any one triangle gives a second terminal sign. Their
quotient flips just the original pivot among the singleton pivots. -/
theorem binary_path (paths : LabelPaths H k) (blocks : BinaryBlocks H) :
    ∃ K I B, LabelPath H K (I ++ (blocks.singles ++ blocks.triangles.map Prod.fst)) B ∧
      (∀ i, K (unitInt i)) ∧ ∀ t ∈ blocks.triangles,
        LabelCanFlip H (I ++ (blocks.singles ++ blocks.triangles.map Prod.fst)) t.1 := by
  obtain ⟨J, init⟩ := initial_steps blocks (fun _ h => h) blocks.nodup
  have p := init Prod.fst (fun _ => .inl rfl)
  obtain ⟨K, I, B, q, hf⟩ := paths.complete p
  exact ⟨K, I, _, p.append q, hf, fun _ ht => first_flip paths blocks init q hf ht⟩

end FJ.Lattices.LongShadows.LabelBinary
