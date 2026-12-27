import FJ.Lattices.LongShadows.CircuitsBasic

/-!
# Indexing the independent binary planes

After excluding higher-order labels, each plane is indexed by a row of
three positions. The binary and integer kernels both separate by row.
-/
namespace FJ.Lattices.LongShadows.Circuits

open FJ.BinaryShadows

variable {m k : Nat} {H : IntVec m → Prop}

theorem length_rows (ts : List (Triple m)) :
    (ts.flatMap row).length = 3 * ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    have hr : (row t).length = 3 := rfl
    omega

theorem BinaryBlocks.length (B : BinaryBlocks H) (hd : ∀ i, Two H i) :
    B.singles.length + 3 * B.triangles.length = m := by
  have he := size_of_list _ B.nodup
  rw [List.length_append, length_rows, size_eq (q := fun _ => True) (fun i =>
    ⟨fun _ => trivial, fun _ => (B.cover _).mpr (hd i)⟩), size_all] at he
  exact he.symm

private def atThree (s : Triple m) (j : Fin 3) : Fin m :=
  if j = 0 then s.1 else if j = 1 then s.2.1 else s.2.2

private theorem three_cases (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by omega

private theorem constant_on_rows {α : Type} (x : Fin m → α)
    (s : Fin k → Triple m) (ts : List (Triple m))
    (hs : (List.finRange k).map s = ts) :
    (∀ t ∈ ts, x t.1 = x t.2.1 ∧ x t.2.1 = x t.2.2) ↔
      ∀ i j j', x (atThree (s i) j) = x (atThree (s i) j') := by
  subst ts
  constructor
  · intro h i j j'
    have hm := h (s i) (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
    rcases three_cases j with (rfl | rfl | rfl) <;>
      rcases three_cases j' with (rfl | rfl | rfl) <;>
      simp [atThree, hm.1, hm.2]
  · intro h t ht
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
    exact ⟨h i 0 1, h i 1 2⟩

/-- Reindex the list of planes by `Fin k`. -/
def BinaryBlocks.toTriangles (B : BinaryBlocks H) (hs : B.singles = [])
    (hd : ∀ i, Two H i) (hl : B.triangles.length = k) : Triangles H k := by
  let s := fun i : Fin k => B.triangles.get (Fin.cast hl.symm i)
  have he : (List.finRange k).map s = B.triangles := by
    apply List.ext_getElem
    · simp [hl]
    · intro i hi hj
      simp [s, List.get_eq_getElem]
  refine ⟨fun i => atThree (s i), ?_, hd, ?_, ?_⟩
  · change (List.finRange m).Perm ((List.finRange k).flatMap fun i => row (s i))
    rw [← List.flatMap_map, he]
    have hn := B.nodup
    rw [hs, List.nil_append] at hn
    apply (List.perm_ext_iff_of_nodup (List.nodup_finRange _) hn).mpr
    intro i
    have hi := (B.cover i).mpr (hd i)
    rw [hs, List.nil_append] at hi
    exact ⟨fun _ => hi, fun _ => List.mem_finRange _⟩
  · intro x
    rw [B.rel x (fun i _ => hd i), hs, ← constant_on_rows x s _ he]
    simp
  · intro x
    rw [B.rel_int x (fun i _ => hd i), hs, ← constant_on_rows (fun j => x j % 2) s _ he]
    simp

private theorem nodup_part {α β : Type} {s : List α} {f : α → List β}
    (hn : (s.flatMap f).Nodup) {i : α} (hi : i ∈ s) : (f i).Nodup := by
  obtain ⟨u, v, rfl⟩ := List.mem_iff_append.mp hi
  rw [List.flatMap_append, List.flatMap_cons] at hn
  exact (List.nodup_append.mp (List.nodup_append.mp hn).2.1).1

private theorem disjoint_parts {α β : Type} {s : List α} {f : α → List β}
    (hn : (s.flatMap f).Nodup) {i j : α} (hi : i ∈ s) (hj : j ∈ s)
    {p : β} (hp : p ∈ f i) (hq : p ∈ f j) : i = j := by
  induction s with
  | nil => simp at hi
  | cons a s ih =>
    rw [List.flatMap_cons, List.nodup_append] at hn
    rcases List.mem_cons.mp hi with rfl | his <;>
      rcases List.mem_cons.mp hj with rfl | hjs
    · rfl
    · exact False.elim (hn.2.2 p hp p (List.mem_flatMap.mpr ⟨j, hjs, hq⟩) rfl)
    · exact False.elim (hn.2.2 p hq p (List.mem_flatMap.mpr ⟨i, his, hp⟩) rfl)
    · exact ih hn.2.1 his hjs

namespace Triangles

variable (T : Triangles H k)

def plane (i : Fin k) := [T.t i 0, T.t i 1, T.t i 2]

theorem nodup (i : Fin k) : (T.plane i).Nodup :=
  nodup_part (f := T.plane) (T.perm.nodup (List.nodup_finRange m)) (List.mem_finRange i)

theorem mem_plane (i : Fin k) (j : Fin 3) : T.t i j ∈ T.plane i := by
  rcases three_cases j with (rfl | rfl | rfl) <;> simp [plane]

theorem exists_index (a : Fin m) : ∃ i j, T.t i j = a := by
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp (T.perm.mem_iff.mp (List.mem_finRange a))
  refine ⟨i, ?_⟩
  simp at hi
  rcases hi with h | h | h
  · exact ⟨0, h.symm⟩
  · exact ⟨1, h.symm⟩
  · exact ⟨2, h.symm⟩

theorem plane_unique {i i' : Fin k} {a : Fin m} (h : a ∈ T.plane i) (h' : a ∈ T.plane i') :
    i = i' :=
  disjoint_parts (f := T.plane) (T.perm.nodup (List.nodup_finRange m))
    (List.mem_finRange i) (List.mem_finRange i') h h'

theorem mem_plane_iff {i i' : Fin k} {j : Fin 3} : T.t i j ∈ T.plane i' ↔ i = i' :=
  ⟨T.plane_unique (T.mem_plane _ _), by rintro rfl; exact T.mem_plane _ _⟩

theorem injective {i i' : Fin k} {j j' : Fin 3} (h : T.t i j = T.t i' j') :
    i = i' ∧ j = j' := by
  have hi : i = i' := T.mem_plane_iff.mp (by rw [h]; exact T.mem_plane _ _)
  subst i'
  refine ⟨rfl, ?_⟩
  have hn := T.nodup i
  simp [plane] at hn
  rcases three_cases j with (rfl | rfl | rfl) <;>
    rcases three_cases j' with (rfl | rfl | rfl) <;> grind

/-- Each triangle is a relation. -/
theorem plane_mem (i : Fin k) :
    H (bits fun a => decide (a ∈ T.plane i)) := by
  apply (T.rel _).mpr
  intro l j j'
  simp only [T.mem_plane_iff]

/-- Every union of whole planes is closed. -/
theorem closed_of_union (P : List (Fin m))
    (hP : ∀ i j j', T.t i j ∈ P → T.t i j' ∈ P) : Closed H P := by
  intro a x hx he
  obtain ⟨i, j, rfl⟩ := T.exists_index a
  apply Classical.byContradiction
  intro hn
  have hz : ∀ j', x (T.t i j') = false := by
    intro j'
    exact Bool.eq_false_iff.mpr fun hj => hn (hP i j' j (hx _ hj))
  obtain ⟨j', hj⟩ : ∃ j' : Fin 3, j' ≠ j := by
    by_cases h : j = 0
    · exact ⟨1, by omega⟩
    · exact ⟨0, Ne.symm h⟩
  have ne : T.t i j' ≠ T.t i j := fun h => hj (T.injective h).2
  have heq := (T.rel_int _).mp he i j j'
  simp [subInt, unitInt, bits, ne, hz] at heq

theorem closed (i : Fin k) : Closed H [T.t i 0, T.t i 1, T.t i 2] := by
  apply T.closed_of_union (T.plane i)
  intro l j j'
  simp only [T.mem_plane_iff, imp_self]

include T in
/-- Positions tied by every integer relation lie in the same triangle. -/
theorem pair {i j : Fin m} (h : i ≠ j)
    (he : ∀ x : IntVec m, H x → x i % 2 = x j % 2) :
    ∃ a : Fin m, i ≠ a ∧ j ≠ a ∧
      H (addInt (addInt (unitInt i) (unitInt j)) (unitInt a)) ∧ Closed H [i,j,a] := by
  obtain ⟨r, p, hip⟩ := T.exists_index i
  have hi : i ∈ T.plane r := hip ▸ T.mem_plane r p
  have hj : j ∈ T.plane r := by
    have htest := he _ (T.plane_mem r)
    apply Classical.byContradiction
    intro hn
    simp [bits, hi, hn] at htest
  have hj' := (List.mem_erase_of_ne (Ne.symm h)).mpr hj
  have hl : (((T.plane r).erase i).erase j).length = 1 := by
    rw [List.length_erase_of_mem hj', List.length_erase_of_mem hi]
    rfl
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hl
  have hp := (List.perm_cons_erase hi).trans ((List.perm_cons_erase hj').cons i)
  rw [ha] at hp
  have hn := hp.nodup (T.nodup r)
  simp at hn
  refine ⟨a, hn.1.2, hn.2, ?_, ?_⟩
  · have eq : addInt (addInt (unitInt i) (unitInt j)) (unitInt a) =
        bits (fun b => decide (b ∈ T.plane r)) := by
      funext b
      simp only [addInt, unitInt, bits, decide_eq_true_eq, hp.mem_iff, List.mem_cons,
        List.not_mem_nil, or_false]
      split <;> split <;> split <;> grind
    rw [eq]
    exact T.plane_mem r
  · intro u x hx hu
    exact hp.mem_iff.mp (T.closed r u x (fun b hb => hp.mem_iff.mpr (hx _ hb)) hu)

end Triangles
end FJ.Lattices.LongShadows.Circuits
