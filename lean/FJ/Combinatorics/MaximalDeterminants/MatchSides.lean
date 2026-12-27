import FJ.Combinatorics.MaximalDeterminants.MatchingDet

/-! Orienting the two involutions and reading the four blocks of H. -/

namespace FJ.MaxDet

variable {α β : Type} {I R : List α} {J S : List β} {A : Matrix α α} {f : α → α} {h : β → β}

structure Side (I R : List α) (A : Matrix α α) (f : α → α) : Prop where
  matchA : Matching I A
  nd : I.Nodup
  cover : (R ++ R.map f).Perm I
  sign : ∀ i ∈ R, Sign (A i (f i))

theorem Matching.side [DecidableEq α] (g : Matching I A) (d : I.Nodup) :
    ∃ (R : List α) (f : α → α), Side I R A f := by
  obtain ⟨R,f,b,c⟩ := g.split d
  exact ⟨R,f,g,d,b,c⟩

theorem Side.sub (d : Side I R A f) : R ⊆ I :=
  fun _ hi => d.cover.subset (List.mem_append_left _ hi)

theorem Side.mem (d : Side I R A f) {i : α} (hi : i ∈ R) : f i ∈ I :=
  d.cover.subset (List.mem_append_right _ (List.mem_map.mpr ⟨i,hi,rfl⟩))

theorem Side.size (d : Side I R A f) : R.length*2 = I.length := by
  have t := d.cover.length_eq; simp at t; omega

theorem Side.distinct (d : Side I R A f) {i k : α} (hi : i ∈ R) (hk : k ∈ R) : i ≠ f k :=
  (List.nodup_append.mp (d.cover.symm.nodup d.nd)).2.2 i hi (f k) (List.mem_map.mpr ⟨k,hk,rfl⟩)

theorem Side.within (d : Side I R A f) {i k : α} (hi : i ∈ R) (hk : k ∈ R) : A i k = 0 :=
  d.matchA.elsewhere (d.sub hi) (d.sign i hi).nz (d.mem hi) (d.sub hk) (d.distinct hk hi)

theorem Side.across [DecidableEq α] (d : Side I R A f) {i k : α} (hi : i ∈ R) (hk : k ∈ R) :
    A k (f k) * A i (f k) = δ i k := by
  by_cases q : i = k
  · subst k; rw [δ_self,(d.sign i hi).square]
  have z := d.matchA.elsewhere (d.mem hk)
    (show A (f k) k ≠ 0 by rw [d.matchA.symm]; exact (d.sign k hk).nz) (d.sub hk) (d.sub hi) q
  rw [d.matchA.symm i (f k),z,Rat.mul_zero,δ_zero q]

def other (A : Matrix α α) (f : α → α) (H : Matrix α β) : Matrix α β :=
  fun i j => A i (f i) * H (f i) j

namespace Band

variable [DecidableEq α] [DecidableEq β] {H : Matrix α β} {n : Rat}

theorem Tight.link_entry (g : Tight I J H n) (d : Side I R (quarter J H n) f)
    {i : α} {j : β} (hi : i ∈ R) (hj : j ∈ J) :
    transport I J H n i j = other (quarter J H n) f H i j := by
  rw [g.align (d.sub hi) (d.mem hi) (d.sign i hi).nz hj,g.transposed.cost_one hj,Rat.mul_one]
  rfl

theorem Tight.opposite (g : Tight I J H n) (d : Side I R (quarter J H n) f)
    (b : Side J S (quarter I (transpose H) n) h)
    {i : α} {j : β} (hi : i ∈ R) (hj : j ∈ S) :
    other (quarter J H n) f H i j = quarter I (transpose H) n j (h j)*H i (h j) := by
  rw [← g.link_entry d hi (b.sub hj),g.link (d.sub hi) (b.sub hj),g.transposed.link_entry b hj (d.sub hi)]
  rfl

theorem Tight.diagonal_block (g : Tight I J H n) (d : Side I R (quarter J H n) f)
    (b : Side J S (quarter I (transpose H) n) h)
    {i : α} {j : β} (hi : i ∈ R) (hj : j ∈ S) :
    quarter I (transpose H) n j (h j)*other (quarter J H n) f H i (h j) = H i j := by
  have q : quarter I (transpose H) n (h j) j ≠ 0 := by
    rw [quarter_symm I (transpose H) n (h j) j]; exact (b.sign j hj).nz
  rw [← g.link_entry d hi (b.mem hj),g.link (d.sub hi) (b.mem hj),
    g.transposed.align (b.mem hj) (b.sub hj) q (d.sub hi),g.transposed.transposed.cost_one (d.sub hi),
    quarter_symm I (transpose H) n (h j) j]
  have := (b.sign j hj).square
  unfold transpose at this ⊢; grind

theorem Tight.inner_same (g : Tight I J H n) (d : Side I R (quarter J H n) f)
    (b : Side J S (quarter I (transpose H) n) h)
    {i k : α} (hi : i ∈ R) (hk : k ∈ R) :
    let V := other (quarter J H n) f H
    gram S H i k + gram S V i k = n*δ i k := by
  have q := g.gram_decomp i k
  rw [d.within hi hk,Rat.mul_zero,Rat.add_zero,gram_at,dot,← total_perm b.cover,total_append,total_map] at q
  rw [← q]
  dsimp only
  rw [gram_at,gram_at,dot,dot]
  congr 1
  apply total_congr
  intro j hj
  rw [g.opposite d b hi hj,g.opposite d b hk hj]
  have := (b.sign j hj).square
  grind

theorem Tight.inner_across (g : Tight I J H n) (d : Side I R (quarter J H n) f)
    (b : Side J S (quarter I (transpose H) n) h)
    {i k : α} (hi : i ∈ R) (hk : k ∈ R) :
    let V := other (quarter J H n) f H
    dot S (H i) (V k) + dot S (V i) (H k) = 4*δ i k := by
  let V := other (quarter J H n) f H
  have q : dot J (H i) (V k) = 4*δ i k := by
    have e : dot J (H i) (V k) = quarter J H n k (f k)*gram J H i (f k) := by
      unfold V other
      rw [gram_at,dot,dot,← mul_total]
      exact total_congr fun _ _ => by grind
    rw [e,g.gram_decomp,δ_zero (d.distinct hi hk)]
    have := d.across hi hk; grind
  unfold dot at q
  rw [← total_perm b.cover,total_append,total_map] at q
  rw [← q]
  dsimp only
  unfold dot V
  congr 1
  apply total_congr
  intro j hj
  rw [g.opposite d b hi hj]
  have y := g.diagonal_block d b hk hj
  have := (b.sign j hj).square
  grind

end Band
end FJ.MaxDet
