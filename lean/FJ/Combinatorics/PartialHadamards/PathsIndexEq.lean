import FJ.Lattices.LongShadows.Algebra

/-!
# Relative index of integer subgroups

Representatives for the image of L modulo M compute [L : L ∩ M]. This formulation
also applies to subgroups of different ranks without assuming that M has full rank.
-/

namespace FJ.Combinatorics.PartialHadamards

open FJ.Lattices.LongShadows

/-- A complete list of distinct cosets of M meeting L, represented in L. -/
def IndexEq {n : Nat} (L M : IntVec n → Prop) (j : Nat) : Prop :=
  ∃ reps : List (IntVec n), reps.length = j ∧ (∀ x ∈ reps, L x) ∧
    reps.Pairwise (fun x y => ¬ M (subInt x y)) ∧
    (∀ x, L x → ∃ y ∈ reps, M (subInt x y))

namespace IndexEq

variable {n : Nat} {L M N : IntVec n → Prop} {i j : Nat}

private theorem thin (hM : IsIntSubgroup M) (l : List (IntVec n)) :
    ∃ r : List (IntVec n), r ⊆ l ∧
      r.Pairwise (fun x y => ¬ M (subInt x y)) ∧
      ∀ x ∈ l, ∃ y ∈ r, M (subInt x y) := by
  induction l with
  | nil => exact ⟨[], by simp⟩
  | cons a l ih =>
    obtain ⟨r, hr, hp, hc⟩ := ih
    by_cases h : ∃ y ∈ r, M (subInt a y)
    · refine ⟨r, fun _ hx => List.mem_cons_of_mem _ (hr hx), hp, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h
      · exact hc x hx
    · refine ⟨a :: r, List.cons_subset_cons _ hr, List.pairwise_cons.mpr
        ⟨fun y hy he => h ⟨y, hy, he⟩, hp⟩, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · refine ⟨x, by simp, ?_⟩
        rw [show subInt x x = zeroInt n by funext k; simp [subInt, zeroInt]]
        exact hM.zero_mem
      · obtain ⟨y, hy, hxy⟩ := hc x hx
        exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩

/-- Finite coverage already gives a finite relative index. -/
theorem of_cover (hM : IsIntSubgroup M) (l : List (IntVec n))
    (hl : ∀ x ∈ l, L x) (hc : ∀ x, L x → ∃ y ∈ l, M (subInt x y)) :
    ∃ j, IndexEq L M j := by
  obtain ⟨r, hr, hp, hcov⟩ := thin hM l
  refine ⟨_, r, rfl, fun x hx => hl x (hr hx), hp, ?_⟩
  intro x hx
  obtain ⟨y, hy, hxy⟩ := hc x hx
  obtain ⟨z, hz, hyz⟩ := hcov y hy
  refine ⟨z, hz, ?_⟩
  rw [show subInt x z = addInt (subInt x y) (subInt y z) by
    funext k; simp only [subInt, addInt]; omega]
  exact hM.add_mem hxy hyz

private theorem le_length (hM : IsIntSubgroup M) (h : IndexEq L M i)
    (l : List (IntVec n)) (hc : ∀ x, L x → ∃ y ∈ l, M (subInt x y)) :
    i ≤ l.length := by
  classical
  obtain ⟨r, rfl, hr, hp, _⟩ := h
  let f := fun x => if hx : L x then Classical.choose (hc x hx) else zeroInt n
  have hf (x : IntVec n) (hx : x ∈ r) : f x ∈ l ∧ M (subInt x (f x)) := by
    simp only [f, dif_pos (hr x hx)]
    exact Classical.choose_spec (hc x (hr x hx))
  have hs : r.map f ⊆ l := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact (hf x hx).1
  have hd : (r.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply hp.imp_of_mem
    intro x y hx hy hne he
    have hm := hM.sub_mem (hf x hx).2 (hf y hy).2
    rw [he, show subInt (subInt x (f y)) (subInt y (f y)) = subInt x y by
      funext k; simp only [subInt]; omega] at hm
    exact hne hm
  simpa only [List.length_map] using hd.length_le_of_subset hs

/-- Two systems of representatives have the same size. -/
theorem unique (hM : IsIntSubgroup M) (h : IndexEq L M i) (h' : IndexEq L M j) :
    i = j := by
  apply Nat.le_antisymm
  · obtain ⟨l, rfl, _, _, hc⟩ := h'
    exact le_length hM h l hc
  · obtain ⟨l, rfl, _, _, hc⟩ := h
    exact le_length hM h' l hc

theorem pos (hL : IsIntSubgroup L) (h : IndexEq L M i) : 0 < i := by
  obtain ⟨r, rfl, _, _, hc⟩ := h
  obtain ⟨x, hx, _⟩ := hc _ hL.zero_mem
  exact List.length_pos_of_mem hx

theorem one_iff (hL : IsIntSubgroup L) (hM : IsIntSubgroup M) :
    IndexEq L M 1 ↔ ∀ {x}, L x → M x := by
  constructor
  · rintro ⟨r, hr, _, _, hc⟩
    obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp hr
    simp only [List.mem_singleton, exists_eq_left] at hc
    intro x hx
    have hm := hM.sub_mem (hc x hx) (hc _ hL.zero_mem)
    rwa [show subInt (subInt x y) (subInt (zeroInt n) y) = x by
      funext k; simp only [subInt, zeroInt]; omega] at hm
  · intro h
    refine ⟨[zeroInt n], rfl, ?_, by simp, ?_⟩
    · simpa using hL.zero_mem
    · intro x hx
      refine ⟨zeroInt n, by simp, ?_⟩
      rw [show subInt x (zeroInt n) = x by funext k; simp [subInt, zeroInt]]
      exact h hx

/-- Transfer a transversal through a map inducing a bijection of cosets. -/
theorem transport {k : Nat} {L' M' : IntVec k → Prop} (h : IndexEq L M i)
    (hM' : IsIntSubgroup M') (f : IntVec n → IntVec k)
    (hf : ∀ {x}, L x → L' (f x))
    (he : ∀ {x y}, L x → L y → (M' (subInt (f x) (f y)) ↔ M (subInt x y)))
    (hs : ∀ {z}, L' z → ∃ x, L x ∧ M' (subInt z (f x))) :
    IndexEq L' M' i := by
  obtain ⟨r, rfl, hr, hp, hc⟩ := h
  refine ⟨r.map f, List.length_map f, ?_, List.pairwise_map.mpr ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact hf (hr x hx)
  · apply hp.imp_of_mem
    intro x y hx hy hn hxy
    exact hn ((he (hr x hx) (hr y hy)).mp hxy)
  · intro z hz
    obtain ⟨x, hx, hzx⟩ := hs hz
    obtain ⟨y, hy, hxy⟩ := hc x hx
    refine ⟨f y, List.mem_map.mpr ⟨y, hy, rfl⟩, ?_⟩
    rw [show subInt z (f y) = addInt (subInt z (f x)) (subInt (f x) (f y)) by
      funext a; simp only [addInt, subInt]; omega]
    exact hM'.add_mem hzx ((he hx (hr y hy)).mpr hxy)

/-- Replace the denominator by its intersection with the numerator. -/
theorem inter (hL : IsIntSubgroup L) (h : IndexEq L M i) :
    IndexEq L (fun x => L x ∧ M x) i := by
  obtain ⟨r, rfl, hr, hp, hc⟩ := h
  refine ⟨r, rfl, hr, hp.imp (fun hn hxy => hn hxy.2), ?_⟩
  intro x hx
  obtain ⟨y, hy, hxy⟩ := hc x hx
  exact ⟨y, hy, hL.sub_mem hx (hr y hy), hxy⟩

/-- Composition of two transversals, for N ≤ M ≤ L. -/
theorem mul (hL : IsIntSubgroup L) (hM : IsIntSubgroup M)
    (hML : ∀ {x}, M x → L x) (hNM : ∀ {x}, N x → M x)
    (hi : IndexEq L M i) (hj : IndexEq M N j) :
    IndexEq L N (i * j) := by
  obtain ⟨r, rfl, hr, hp, hc⟩ := hi
  obtain ⟨s, rfl, hs, hq, hd⟩ := hj
  refine ⟨r.flatMap (fun x => s.map (addInt x)), ?_, ?_, List.pairwise_flatMap.mpr ?_, ?_⟩
  · suffices ∀ l : List (IntVec n), (l.flatMap (fun x => s.map (addInt x))).length =
        l.length * s.length from this r
    intro l
    induction l with
    | nil => simp
    | cons x l ih => simp [ih, Nat.add_mul, Nat.add_comm]
  · intro z hz
    obtain ⟨x, hx, hzx⟩ := List.mem_flatMap.mp hz
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hzx
    exact hL.add_mem (hr x hx) (hML (hs y hy))
  · constructor
    · intro x _
      apply List.pairwise_map.mpr
      apply hq.imp
      intro a b hab he
      apply hab
      rwa [show subInt (addInt x a) (addInt x b) = subInt a b by
        funext k; simp only [addInt, subInt]; omega] at he
    · apply hp.imp
      intro x y hxy a ha b hb he
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
      apply hxy
      have hm := hM.sub_mem (hNM he) (hM.sub_mem (hs u hu) (hs v hv))
      rwa [show subInt (subInt (addInt x u) (addInt y v)) (subInt u v) = subInt x y by
        funext k; simp only [addInt, subInt]; omega] at hm
  · intro z hz
    obtain ⟨x, hx, hzx⟩ := hc z hz
    obtain ⟨y, hy, hzy⟩ := hd _ hzx
    refine ⟨addInt x y, List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨y, hy, rfl⟩⟩, ?_⟩
    rwa [show subInt z (addInt x y) = subInt (subInt z x) y by
      funext k; simp only [addInt, subInt]; omega]

end IndexEq

end FJ.Combinatorics.PartialHadamards
