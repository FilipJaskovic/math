import FJ.Lattices.LongShadows.FanoBasic

/-!
# Leading triangles and single replacements

The flip identity says that any triangle of one leading list has
either one or three positions in another. In the latter case it is
also a triangle there. We use this to track the two positions added
by a single replacement.
-/

namespace FJ.Lattices.LongShadows.IntLattice.Fano

variable {α : Type} {k m : Nat}

theorem flat_nodup {t : Fin k → List α} (h : ∀ i, (t i).Nodup)
    (hd : ∀ i j, i ≠ j → ∀ x ∈ t i, x ∉ t j) :
    ((List.finRange k).flatMap t).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun i _ => h i, (List.nodup_finRange k).imp ?_⟩
  intro i j hij x hx y hy he
  exact hd i j hij x hx (he.symm ▸ hy)

theorem flat_length {t : Fin k → List α} (h : ∀ i, (t i).length = m) :
    ((List.finRange k).flatMap t).length = m * k := by
  simp [List.length_flatMap, h, List.map_const', Nat.mul_comm]

private theorem mapped_inj {f : Fin m → α} (h : ((List.finRange m).map f).Nodup)
    {i j : Fin m} (he : f i = f j) : i = j := by
  have ht : ∀ x y : Fin m, x.val < y.val → f x ≠ f y := by
    intro x y hxy
    have hh := List.pairwise_iff_getElem.mp (List.pairwise_map.mp h) x.val y.val
      (by simp) (by simp) hxy
    simpa using hh
  have hl : ¬ i.val < j.val := fun h => ht i j h he
  have hr : ¬ j.val < i.val := fun h => ht j i h he.symm
  omega

theorem flat_inj {f : Fin k → Fin m → α}
    (h : ((List.finRange k).flatMap (fun i => (List.finRange m).map (f i))).Nodup)
    {i i' : Fin k} {j j' : Fin m} (he : f i j = f i' j') : i = i' ∧ j = j' := by
  obtain ⟨ha, hb⟩ := List.pairwise_flatMap.mp h
  have ht : ∀ x y : Fin k, x.val < y.val → ∀ u v, f x u ≠ f y v := by
    intro x y hxy u v
    have hh := List.pairwise_iff_getElem.mp hb x.val y.val (by simp) (by simp) hxy
    simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta] at hh
    exact hh _ (List.mem_map.mpr ⟨u, List.mem_finRange _, rfl⟩)
      _ (List.mem_map.mpr ⟨v, List.mem_finRange _, rfl⟩)
  have hl : ¬ i.val < i'.val := fun h => ht i i' h _ _ he
  have hr : ¬ i'.val < i.val := fun h => ht i' i h _ _ he.symm
  have hi : i = i' := by omega
  subst i'
  exact ⟨rfl, mapped_inj (ha i (List.mem_finRange _)) he⟩

namespace System

variable [DecidableEq α] {S : System α k} {T U : List α} {a b c p q : α}

/-- A triangle together with the property that a relation supported on
the same leading list contains either all or none of its positions. -/
structure Line (S : System α k) (T : List α) (a b c : α) : Prop where
  lead : S.lead T
  mem : [a,b,c] ⊆ T
  nodup : [a,b,c].Nodup
  rel : S.rel [a,b,c]
  closure : ∀ {s}, s ⊆ T → s.Nodup → S.rel s →
    ∀ {x}, x ∈ [a,b,c] → x ∈ s → [a,b,c] ⊆ s

theorem active_of_mem (hT : S.lead T) {x : α} (hx : x ∈ T) : S.active x :=
  (S.active_iff x).mpr ⟨T, hT, hx⟩

theorem Line.transport {x y z : α} (l : S.Line T a b c)
    (ht : T.Perm U) (hp : [a,b,c].Perm [x,y,z]) : S.Line U x y z where
  lead := S.lead_perm ht l.lead
  mem := fun _ h => ht.mem_iff.mp (l.mem (hp.mem_iff.mpr h))
  nodup := hp.nodup l.nodup
  rel := S.rel_perm hp l.rel
  closure := by
    intro _ hs hn hr _ hu hu' _ hv
    exact l.closure (fun _ h => ht.mem_iff.mpr (hs h)) hn hr
      (hp.mem_iff.mpr hu) hu' (hp.mem_iff.mpr hv)

theorem Line.rotate (l : S.Line T a b c) : S.Line T b c a :=
  l.transport (.refl _) (List.perm_append_comm (l₁ := [a]) (l₂ := [b,c]))

theorem Line.swap (l : S.Line T a b c) : S.Line T a c b :=
  l.transport (.refl _) (.cons a (.swap c b []))

theorem Line.first (l : S.Line T a b c) : a ∈ T := l.mem (by simp)
theorem Line.second (l : S.Line T a b c) : b ∈ T := l.mem (by simp)
theorem Line.third (l : S.Line T a b c) : c ∈ T := l.mem (by simp)

theorem Line.ne (l : S.Line T a b c) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  simpa [and_assoc] using l.nodup

theorem Line.active (l : S.Line T a b c) : ∀ x ∈ [a,b,c], S.active x :=
  fun _ hx => active_of_mem l.lead (l.mem hx)

theorem indexed (hT : S.lead T) :
    ∃ t : Fin k → Fin 3 → α, T.Perm (triples t) ∧
      (∀ i i' j j', t i j = t i' j' → i = i' ∧ j = j') ∧
      (∀ i, S.Line T (t i 0) (t i 1) (t i 2)) := by
  obtain ⟨t, hperm, hrel⟩ := S.triangles hT
  have hn := hperm.nodup (S.lead_spec hT).1
  have hi : ∀ i i' j j', t i j = t i' j' → i = i' ∧ j = j' :=
    fun _ _ _ _ he => flat_inj (f := t) hn he
  refine ⟨t, hperm, hi, fun i => ?_⟩
  have hm : [t i 0, t i 1, t i 2] ⊆ T :=
    fun _ hx => hperm.mem_iff.mpr (List.mem_flatMap.mpr ⟨i, List.mem_finRange _, hx⟩)
  have hd : [t i 0, t i 1, t i 2].Nodup :=
    (List.pairwise_flatMap.mp hn).1 i (List.mem_finRange _)
  have hv : ∀ j, t i j ∈ [t i 0, t i 1, t i 2] :=
    fun j => (List.mem_map (f := t i) (l := List.finRange 3)).mpr ⟨j, List.mem_finRange _, rfl⟩
  refine ⟨hT, hm, hd, (hrel _ hm hd).mpr ?_, ?_⟩
  · have hh : ∀ x y, t x y ∈ [t i 0,t i 1,t i 2] ↔ x = i := by
      intro x y
      constructor
      · intro hx
        obtain ⟨j, _, he⟩ := (List.mem_map (f := t i) (l := List.finRange 3)).mp hx
        exact (hi x i y j he.symm).1
      · rintro rfl
        exact hv y
    intro x j j'
    rw [hh, hh]
  · intro s hs hnd hr x hx hx' y hy
    obtain ⟨j, _, rfl⟩ := (List.mem_map (f := t i) (l := List.finRange 3)).mp hx
    obtain ⟨j', _, rfl⟩ := (List.mem_map (f := t i) (l := List.finRange 3)).mp hy
    exact ((hrel s hs hnd).mp hr i j j').mp hx'

theorem through (hT : S.lead T) (ha : a ∈ T) : ∃ b c, S.Line T a b c := by
  obtain ⟨t, hp, _, h⟩ := indexed hT
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp (hp.mem_iff.mp ha)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl
  · exact ⟨_, _, h i⟩
  · exact ⟨_, _, (h i).rotate⟩
  · exact ⟨_, _, (h i).rotate.rotate⟩

/-- A triangle meets every leading list oddly. -/
theorem Line.flip (l : S.Line T a b c) (hU : S.lead U) :
    (a ∈ U → (b ∈ U ↔ c ∈ U)) ∧ (a ∉ U → (b ∈ U ↔ c ∉ U)) := by
  have h := S.flip _ l.nodup l.active l.rel hU
  by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;> by_cases hc : c ∈ U <;>
    simp [ha, hb, hc] at h ⊢

/-- If the retained point survives and another point is missing, the
other two positions of the new triangle are both outside the old list. -/
theorem Line.outside (l : S.Line T a b c) (hU : S.lead U)
    (hc : c ∈ U) (ha : a ∉ U) : ∃ p q, S.Line U c p q ∧ p ∉ T ∧ q ∉ T := by
  obtain ⟨p, q, m⟩ := through hU hc
  have he := (m.flip l.lead).1 l.third
  have hn : p ∉ T := by
    intro hp
    have hs : [c,p,q] ⊆ T := by
      simp only [List.subset_def, List.mem_cons, List.not_mem_nil]
      have := l.third
      have := he.mp hp
      grind
    have h := l.closure hs m.nodup m.rel (x := c) (by simp) (by simp)
    exact ha (m.mem (h (by simp)))
  exact ⟨p, q, m, hn, fun h => hn (he.mpr h)⟩

/-- Two triangles with different retained positions cannot share an
outside position when both retained positions occur in the first list. -/
theorem Line.separate {a' p' q' : α} (l : S.Line T a p q) (m : S.Line U a' p' q')
    (ha' : a' ∈ T) (ha : a ∉ [a',p',q']) : ∀ x ∈ [p,q], x ∉ [p',q'] := by
  intro x hx hx'
  have he := (m.flip l.lead).1 ha'
  have hm : x ∈ [a,p,q] := List.mem_cons.mpr (.inr hx)
  have hxt := l.mem hm
  have hp : p' ∈ T := by
    simp only [List.mem_cons, List.not_mem_nil] at hx'
    grind
  have hs : [a',p',q'] ⊆ T := by
    have := he.mp hp
    simp only [List.subset_def, List.mem_cons, List.not_mem_nil]
    grind
  exact ha (l.closure hs m.nodup m.rel hm (List.mem_cons.mpr (.inr hx')) (by simp))

end System
end FJ.Lattices.LongShadows.IntLattice.Fano
