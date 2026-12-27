import FJ.Lattices.LongShadows.CircuitsMinimal
import FJ.Lattices.LongShadows.CircuitsTriangles

/-!
# Binary labels split into independent singletons and triangles

Every nonzero position of a relation lies in a circuit contained in
that relation. The selector makes these circuits triples. Two distinct
triples cannot intersect, since their symmetric difference would be
a circuit of size four.
-/
namespace FJ.Lattices.LongShadows.Circuits

open FJ.BinaryShadows

variable {m : Nat} {H : IntVec m → Prop} {x y : Word m} {i j : Fin m}

def Triangle (H : IntVec m → Prop) : Code m := fun x => Rel H x ∧ weight x = 3

theorem triangle_unique (s : Simple H) (hs : Selector H) (hx : Triangle H x)
    (hy : Triangle H y) (hi : x i = true) (hj : y i = true) : x = y := by
  apply Classical.byContradiction
  intro hn
  have hnz : x ⊞ y ≠ zero m := fun h => hn (add_zero_iff.mp h)
  have he := weight_add_linear x y
  rw [hx.2, hy.2] at he
  have hp := (size_pos (p := fun j => x j = true ∧ y j = true)).mpr ⟨i, hi, hj⟩
  have hc := s.small_circuit ((linear_rel s.subgroup).add_mem hx.1 hy.1) hnz (by omega)
  have := circuit_weight s hs hc
  omega

/-- Minimize a subrelation through a given position. If a smaller
nonempty subrelation missed that position, its complement would contain it. -/
theorem subtriangle (s : Simple H) (hs : Selector H) (hx : Rel H x) (hi : x i = true) :
    ∃ y, Triangle H y ∧ y i = true ∧ Below y x := by
  let P := fun l => ∃ y, Rel H y ∧ y i = true ∧ Below y x ∧ weight y = l
  obtain ⟨_, ⟨y, hy, hyi, hb, rfl⟩, hmin⟩ :=
    exists_min_nat P ⟨weight x, x, hx, hi, Below.refl x, rfl⟩
  have hc : Circuit H y := by
    refine ⟨hy, ?_, ?_⟩
    · intro hz
      rw [hz] at hyi
      exact Bool.false_ne_true hyi
    · intro z hz hzy
      by_cases h : z = zero m
      · exact .inl h
      right
      have hw := hzy.weight_add
      cases hzi : z i with
      | false =>
        have hp := weight_pos_iff.mpr h
        have hrel := (linear_rel s.subgroup).add_mem hz hy
        exact False.elim (hmin (weight (z ⊞ y)) (by omega)
          ⟨_, hrel, by simp [hzi, hyi], (hzy.add (Below.refl _)).trans hb, rfl⟩)
      | true =>
        have hle := hzy.weight_le
        have hn : ¬weight z < weight y := fun hlt =>
          hmin (weight z) hlt ⟨z, hz, hzi, hzy.trans hb, rfl⟩
        exact hzy.eq_of_weight (by omega)
  exact ⟨y, ⟨hy, circuit_weight s hs hc⟩, hyi, hb⟩

theorem whole_triangle (s : Simple H) (hs : Selector H) (hx : Rel H x)
    (hy : Triangle H y) (hi : y i = true) (hxi : x i = true) : Below y x := by
  obtain ⟨z, hz, hzi, hb⟩ := subtriangle s hs hx hxi
  rw [triangle_unique s hs hy hz hi hzi]
  exact hb

theorem constant_on_triangle (s : Simple H) (hs : Selector H) (hx : Rel H x)
    (hy : Triangle H y) (hi : y i = true) (hj : y j = true) : x i = x j :=
  Bool.eq_iff_iff.mpr ⟨fun h => whole_triangle s hs hx hy hi h _ hj,
    fun h => whole_triangle s hs hx hy hj h _ hi⟩

/-- Delete one whole triangle at a time. Disjointness guarantees that
the remaining positions still have their original covering triangles. -/
theorem rel_of_cover (s : Simple H) (hs : Selector H)
    (h : ∀ i, x i = true → ∃ y, Triangle H y ∧ y i = true ∧ Below y x) : Rel H x := by
  generalize he : weight x = n
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases hz : x = zero m
    · rw [hz]; exact (linear_rel s.subgroup).zero_mem
    obtain ⟨i, hi⟩ := exists_true_of_ne_zero hz
    obtain ⟨y, hy, _, hb⟩ := h i hi
    have hw := hb.weight_add
    rw [hy.2] at hw
    have hrel : Rel H (y ⊞ x) := by
      apply ih (weight (y ⊞ x)) (by omega) _ rfl
      intro j hj
      have hxj := (hb.add (Below.refl _)) j hj
      obtain ⟨z, hz', hzj, hzb⟩ := h _ hxj
      refine ⟨z, hz', hzj, ?_⟩
      intro a ha
      have hya : y a = false := by
        apply Bool.eq_false_iff.mpr
        intro heq
        have hyz := triangle_unique s hs hy hz' heq ha
        simp [hyz, hxj, hzj] at hj
      simp [hya, hzb _ ha]
    have hsum := (linear_rel s.subgroup).add_mem hy.1 hrel
    simpa [← plus_assoc] using hsum

private theorem as_row (l : List (Fin m)) (h : l.length = 3) : ∃ t, row t = l := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp at h
  subst l
  exact ⟨(a,b,c), rfl⟩

private theorem rows_exist (l : List (Word m)) (hl : ∀ y ∈ l, weight y = 3) :
    ∃ ts : List (Triple m), ts.map row = l.map support := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons y l ih =>
    obtain ⟨t, ht⟩ := as_row (support y) (hl y (by simp))
    obtain ⟨ts, he⟩ := ih (fun z hz => hl z (List.mem_cons_of_mem _ hz))
    exact ⟨t :: ts, by simp [ht, he]⟩

private theorem nodup_supports (s : Simple H) (hs : Selector H)
    (l : List (Word m)) (hn : l.Nodup) (hl : ∀ y ∈ l, Triangle H y) :
    (l.flatMap support).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons y l ih =>
    have hy := hl y (by simp)
    have htail := fun z hz => hl z (List.mem_cons_of_mem _ hz)
    rw [List.nodup_cons] at hn
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨nodup_indices _, ih hn.2 htail, ?_⟩
    intro a ha b hb he
    subst b
    obtain ⟨z, hz, haz⟩ := List.mem_flatMap.mp hb
    have hyz := triangle_unique s hs hy (htail z hz) (mem_support.mp ha) (mem_support.mp haz)
    exact hn.1 (hyz.symm ▸ hz)

/-- Binary part of the classification of the labels in a leading list.
The only geometric input here is the pair of selector inequalities. -/
theorem binaryBlocks (hH : IsIntSubgroup H)
    (h0 : ∀ i, ¬ H (unitInt i))
    (hd : ∀ i j, Two H i → H (subInt (unitInt j) (unitInt i)) → j = i)
    (hs : Selector H) : Nonempty (BinaryBlocks H) := by
  let s : Simple H := ⟨hH, h0, hd⟩
  let l := wlist (Triangle H)
  have hl : ∀ y ∈ l, Triangle H y := fun _ h => mem_wlist.mp h
  obtain ⟨ts, he⟩ := rows_exist l (fun y hy => (hl y hy).2)
  have hn : (ts.flatMap row).Nodup := by
    rw [List.flatMap_def, he, ← List.flatMap_def]
    exact nodup_supports s hs l (nodup_wlist _) hl
  have hrow : ∀ t ∈ ts, ∃ y, Triangle H y ∧ support y = row t := by
    intro t ht
    have hm : row t ∈ ts.map row := List.mem_map_of_mem ht
    rw [he] at hm
    obtain ⟨y, hy, hy'⟩ := List.mem_map.mp hm
    exact ⟨y, hl _ hy, hy'⟩
  have hall : ∀ y, Triangle H y → ∃ t ∈ ts, row t = support y := by
    intro y hy
    have hm : support y ∈ l.map support := List.mem_map_of_mem (mem_wlist.mpr hy)
    rw [← he] at hm
    exact List.mem_map.mp hm
  let singles := indices fun i => Two H i ∧ i ∉ ts.flatMap row
  refine ⟨⟨hH, singles, ts, ?_, ?_, ?_⟩⟩
  · rw [List.nodup_append]
    refine ⟨nodup_indices _, hn, ?_⟩
    intro i hi j hj hij
    subst j
    exact (mem_indices.mp hi).2 hj
  · intro i
    rw [List.mem_append]
    constructor
    · rintro (hi | hi)
      · exact (mem_indices.mp hi).1
      · obtain ⟨t, ht, hit⟩ := List.mem_flatMap.mp hi
        obtain ⟨y, hy, heq⟩ := hrow _ ht
        rw [← heq] at hit
        exact hy.1.1 i (mem_support.mp hit)
    · intro hi
      by_cases hm : i ∈ ts.flatMap row
      · exact .inr hm
      · exact .inl (mem_indices.mpr ⟨hi, hm⟩)
  · intro x hb
    constructor
    · intro hr
      have hx : Rel H x := ⟨hb, hr⟩
      constructor
      · intro i hi
        apply Bool.eq_false_iff.mpr
        intro hxi
        obtain ⟨y, hy, hyi, _⟩ := subtriangle s hs hx hxi
        obtain ⟨t, ht, heq⟩ := hall y hy
        exact (mem_indices.mp hi).2 (List.mem_flatMap.mpr
          ⟨t, ht, by rw [heq]; exact mem_support.mpr hyi⟩)
      · intro t ht
        obtain ⟨y, hy, heq⟩ := hrow _ ht
        have hmem : ∀ i ∈ row t, y i = true := fun _ hi => mem_support.mp (heq.symm ▸ hi)
        exact ⟨constant_on_triangle s hs hx hy (hmem _ (by simp [row])) (hmem _ (by simp [row])),
          constant_on_triangle s hs hx hy (hmem _ (by simp [row])) (hmem _ (by simp [row]))⟩
    · rintro ⟨hzero, heq⟩
      suffices Rel H x from this.2
      apply rel_of_cover s hs
      intro i hi
      have hm : i ∈ ts.flatMap row := by
        apply Classical.byContradiction
        intro hn'
        exact Bool.false_ne_true ((hzero i (mem_indices.mpr ⟨hb _ hi, hn'⟩)).symm.trans hi)
      obtain ⟨t, ht, hit⟩ := List.mem_flatMap.mp hm
      obtain ⟨y, hy, hy'⟩ := hrow _ ht
      have hconst : ∀ j ∈ row t, x j = x t.1 := by
        intro j hj
        simp [row] at hj
        rcases hj with rfl | rfl | rfl
        · rfl
        · exact (heq _ ht).1.symm
        · exact ((heq _ ht).1.trans (heq _ ht).2).symm
      refine ⟨y, hy, mem_support.mp (hy'.symm ▸ hit), ?_⟩
      intro j hj
      have hj' : j ∈ row t := hy' ▸ mem_support.mpr hj
      exact (hconst _ hj').trans ((hconst _ hit).symm.trans hi)

end FJ.Lattices.LongShadows.Circuits
