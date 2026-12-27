import FJ.Lattices.LongShadows.BlocksLists
import FJ.Lattices.LongShadows.BlocksMoments
import FJ.Lattices.LongShadows.CircuitsTriangles
import FJ.Lattices.LongShadows.FanoBasic
import FJ.Lattices.LongShadows.PackingBasic

/-!
# Changing two positions on a triangle

First translate the binary kernel of an indexed leading list to the
relation test on lists of axes. A relation with three distinct positions
must then be a whole row of the kernel decomposition. In particular any
two of its positions agree on the parity of every integer relation,
exactly the hypothesis for lifting a quadratic moment.
-/

namespace FJ.Lattices.LongShadows.IntLattice.Blocks

open Classical Circuits

variable {n m k : Nat} {L : IntLattice n} {a b w : IntVec n}
  {T : L.LeadingList a b w m} {s : List (RatVec n)}

private theorem subset_filter {α : Type} [DecidableEq α] {s t : List α}
    (hs : s.Nodup) (ht : t.Nodup) (hsub : s ⊆ t) :
    (t.filter fun v => decide (v ∈ s)).Perm s := by
  apply (List.perm_ext_iff_of_nodup (ht.filter _) hs).mpr
  intro v
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨And.right, fun h => ⟨hsub h, h⟩⟩

private theorem same_length_subset {α : Type} [DecidableEq α] {s t : List α}
    (hs : s.Nodup) (ht : t.Nodup) (hsub : s ⊆ t) (hl : s.length = t.length) : t ⊆ s := by
  have he := (subset_filter hs ht hsub).length_eq
  have hp := (List.filter_append_perm (fun v => decide (v ∈ s)) t).length_eq
  rw [List.length_append, he, hl] at hp
  have hz : (t.filter fun v => !decide (v ∈ s)) = [] :=
    List.length_eq_zero_iff.mp (by omega)
  intro v hv
  apply Classical.byContradiction
  intro hn
  have hm : v ∈ t.filter fun v => !decide (v ∈ s) := List.mem_filter.mpr ⟨hv, by simp [hn]⟩
  rw [hz] at hm
  cases hm

private theorem sum_bits (hs : s ⊆ listed T) (hn : s.Nodup) :
    T.F (bits fun i => decide (T.f i ∈ s)) = total s := by
  have h := subset_filter hn (listed_nodup T) hs
  rw [← total_perm h]
  funext j
  rw [total, layer_filter_sum, listed, List.map_map]
  apply sumFinRat_congr
  intro i
  by_cases hi : T.f i ∈ s <;> simp [bits, ofInt, hi]

/-- Every relation on an indexed list consists of whole triangles. -/
theorem listed_triangles (U : Triangles T.H k) :
    ∃ t : Fin k → Fin 3 → RatVec n, (listed T).Perm (Fano.triples t) ∧
      ∀ s, s ⊆ listed T → s.Nodup → (Rel s ↔ ∀ i j j', t i j ∈ s ↔ t i j' ∈ s) := by
  refine ⟨fun i j => T.f (U.t i j), ?_, ?_⟩
  · simpa only [listed, Fano.triples, List.map_flatMap, List.map_cons, List.map_nil]
      using U.perm.map T.f
  · intro s hs hn
    have ho : LeadingList.Bulk.Ortho T := fun i j => T.pivot_dot (U.two j) i
    have hrel : Rel s ↔ T.H (bits fun i => decide (T.f i ∈ s)) := by
      unfold Rel
      rw [← sum_bits hs hn]
      exact ⟨ho.H, And.left⟩
    rw [hrel, U.rel]
    simp only [decide_eq_decide]

private theorem element_row (U : Triangles T.H k) {s : List (RatVec n)}
    (hs : s ⊆ listed T) (hn : s.Nodup) (hr : Rel s)
    (hsize : s.length = 3) {i j : Fin m} (hi : T.f i ∈ s) (hj : T.f j ∈ s) :
    ∀ x : IntVec m, T.H x → x i % 2 = x j % 2 := by
  obtain ⟨r, l, rfl⟩ := U.exists_index i
  have ho : LeadingList.Bulk.Ortho T := fun i j => T.pivot_dot (U.two j) i
  have hb : T.H (bits fun i => decide (T.f i ∈ s)) := by
    apply ho.H
    rw [sum_bits hs hn]
    exact hr
  have hrow : ∀ l', T.f (U.t r l') ∈ s := fun l' =>
    (decide_eq_decide.mp ((U.rel _).mp hb r l l')).mp hi
  have hsub : ((U.plane r).map T.f) ⊆ s := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
    rcases show i = U.t r 0 ∨ i = U.t r 1 ∨ i = U.t r 2 by
      simpa [Triangles.plane] using hi with rfl | rfl | rfl <;> exact hrow _
  have hn' := nodup_map_on (U.nodup r) (e := T.f) fun _ _ _ _ h => T.f_inj h
  have hall := same_length_subset hn' hn hsub (by rw [List.length_map, hsize]; rfl)
  obtain ⟨j', hj', he⟩ := List.mem_map.mp (hall hj)
  have he' := T.f_inj he
  subst j'
  obtain ⟨r', l', rfl⟩ := U.exists_index j
  have hr' := U.mem_plane_iff.mp hj'
  subst r'
  exact fun x hx => (U.rel_int x).mp hx r l l'

private theorem erase_length {u v : RatVec n} (hs : s.Nodup) (hu : u ∈ s) (hv : v ∈ s)
    (hne : u ≠ v) : (s.filter fun t => decide (t ≠ u ∧ t ≠ v)).length + 2 = s.length := by
  let f := fun t => decide (t ≠ u ∧ t ≠ v)
  have hp : (s.filter fun t => !f t).Perm [u,v] := by
    apply (List.perm_ext_iff_of_nodup (hs.filter _) (by simp [hne])).mpr
    intro t
    simp [f]
    grind
  have he := (List.filter_append_perm f s).length_eq
  rw [List.length_append, hp.length_eq] at he
  exact he

private theorem erase_product (T : L.LeadingList a b w m) (i j : Fin m) (x : IntVec n) :
    product L ((listed T).filter fun t => decide (t ≠ T.f i ∧ t ≠ T.f j)) x =
      (((List.finRange m).filter fun l => decide (l ≠ i ∧ l ≠ j)).map (T.s x)).prod := by
  have hf : (fun t => decide (t ≠ T.f i ∧ t ≠ T.f j)) ∘ T.f =
      fun l => decide (l ≠ i ∧ l ≠ j) := by
    funext l
    apply decide_eq_decide.mpr
    have he : ∀ p q, T.f p = T.f q ↔ p = q := fun _ _ => ⟨T.f_inj, congrArg T.f⟩
    simp only [ne_eq, he]
  rw [product, listed, List.filter_map, hf, List.map_map]
  rfl

/-- The order-two moment obtained by averaging extensions of a plane
character and lifting from the simultaneous projection. -/
def Quadratics (T : L.LeadingList a b w m) : Prop :=
  ∀ i j : Fin m, i ≠ j → (∀ x : IntVec m, T.H x → x i % 2 = x j % 2) →
    ∃ p q : RatVec n, (∀ l, L.dotQ (T.f l) p = 0 ∧ L.dotQ (T.f l) q = 0) ∧
      sumListRat ((L.shortestLifts w).map fun x =>
        L.ordinarySign w x * L.dotQ p (ofInt x) * L.dotQ q (ofInt x) *
        (((List.finRange m).filter fun l => decide (l ≠ i ∧ l ≠ j)).map (T.s x)).prod) ≠ 0

/-- Replacing the two nominated vertices leaves a leading list and
uses two forms outside the original list. -/
theorem listed_replace (U : Triangles T.H k) (hm : Quadratics T)
    (u : RatVec n) (hu : u ∈ listed T) (v : RatVec n) (hv : v ∈ listed T)
    (z : RatVec n) (hz : z ∈ listed T) (hn : [u,v,z].Nodup) (hr : Rel [u,v,z]) :
    ∃ p q, p ∉ listed T ∧ q ∉ listed T ∧
      Lead L a w (p :: q :: (listed T).filter (fun t => decide (t ≠ u ∧ t ≠ v))) := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv
  have hi : T.f i ∈ listed T := List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  have hj : T.f j ∈ listed T := List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
  have hij : T.f i ≠ T.f j := fun h => (List.nodup_cons.mp hn).1 (by simp [h])
  have hs : [T.f i,T.f j,z] ⊆ listed T := by simp [hi, hj, hz]
  have hrow := element_row U hs hn hr rfl (i := i) (j := j) (by simp) (by simp)
  obtain ⟨p, q, ho, hpq⟩ := hm i j (fun h => hij (congrArg T.f h)) hrow
  let S := (listed T).filter fun t => decide (t ≠ T.f i ∧ t ≠ T.f j)
  have horth : ∀ v ∈ listed T, L.dotQ v p = 0 ∧ L.dotQ v q = 0 := by
    intro v hv
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hv
    exact ho l
  obtain ⟨u, v, hu, hv, htu, htv, hne⟩ := expand_pair (s := S) T.ha horth (by
    simpa only [S, erase_product] using hpq)
  refine ⟨u, v, htu, htv, ?_, ?_, hne⟩
  · rw [List.length_cons, List.length_cons]
    exact (erase_length (listed_nodup T) hi hj hij).trans (listed_lead T).length_eq
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hu
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hv
    exact (listed_lead T).form _ (List.mem_filter.mp ht).1

end FJ.Lattices.LongShadows.IntLattice.Blocks
