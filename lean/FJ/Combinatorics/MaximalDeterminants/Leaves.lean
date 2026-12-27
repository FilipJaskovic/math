import FJ.Combinatorics.MaximalDeterminants.Agreement

/-! A unique possible neighbor of all leaves. Counting twice then
excludes leaves and vertices of degree two on either side. -/

namespace FJ.MaxDet.Band.SingletonCase

variable {α β : Type} [DecidableEq α] [DecidableEq β] {I T : List α} {J U : List β}
  {H : Matrix α β} {n : Rat} {a i k l : α} {b : β}
  (g : SingletonCase I J H n a b T U)
include g

omit [DecidableEq β] in
theorem quiet_nd : (quietRows T J H n).Nodup := g.row_nd.filter _

omit [DecidableEq β] in
theorem quiet_sub : quietRows T J H n ⊆ I := fun _ hi => g.row.right (mem_quiet.mp hi).1

omit [DecidableEq β] in
theorem quiet_ne : quietRows T J H n ≠ [] := by
  obtain ⟨i,hi⟩ := g.quiet_mem
  intro t; simp [t] at hi

theorem leaf (hi : i ∈ T) (f : neighbors T (quarter J H n) i = [k]) :
    k ∈ T ∧ Agree (quietRows U I (transpose H) n) H a k := by
  obtain ⟨hk,e⟩ := mem_neighbors.mp (show k ∈ neighbors T (quarter J H n) i by simp [f])
  obtain ⟨c,r⟩ := g.relation hi
  simp only [f,total_cons,total_nil,Rat.add_zero] at r
  refine ⟨hk,agree_of_product g.transposed.quiet_ne
    (fun j hj => g.signs _ g.row_mem j (g.transposed.quiet_sub hj))
    (fun j hj => g.signs _ (g.row.right hk) j (g.transposed.quiet_sub hj)) ?_⟩
  intro j hj l hl
  have v := r j hj
  have w := r l hl
  have := (g.signs _ g.row_mem j (g.transposed.quiet_sub hj)).square
  have := (g.signs _ g.row_mem l (g.transposed.quiet_sub hl)).square
  grind

theorem single_center :
    ∃ r ∈ T, ∀ i ∈ T, ∀ k, neighbors T (quarter J H n) i = [k] → k = r := by
  by_cases z : ∃ i ∈ T, ∃ k, neighbors T (quarter J H n) i = [k]
  · obtain ⟨i,hi,k,f⟩ := z
    obtain ⟨hk,e⟩ := g.leaf hi f
    refine ⟨k,hk,?_⟩
    intro l hl m w
    obtain ⟨hm,u⟩ := g.leaf hl w
    exact g.no_three g.high g.transposed.quiet_nd g.transposed.quiet_sub
      g.transposed.quiet_bound g.row_mem (g.row.right hm) (g.row.right hk)
      (by have := g.row_out; grind) (by have := g.row_out; grind) u e
  obtain ⟨r,hr⟩ := g.quiet_mem
  exact ⟨r,(mem_quiet.mp hr).1,fun i hi k w => False.elim (z ⟨i,hi,k,w⟩)⟩

theorem many_quiet : (1+2/15)*n < 2*((quietRows T J H n).length : Rat) := by
  obtain ⟨r,hr,e⟩ := g.single_center
  have v := count_leaves g.row_nd (quarter_symm J H n) (g.row.int_ord g.toShape) hr e
  have u := g.partition_size
  have w := g.cost_bound
  have := g.large
  unfold activeRows at u; grind

theorem no_pair (hi : i ∈ T) (r : neighbors T (quarter J H n) i = [k,l]) : False := by
  let A := quarter J H n
  obtain ⟨hk,x⟩ := mem_neighbors.mp (show k ∈ neighbors T A i by unfold A; simp [r])
  obtain ⟨hl,y⟩ := mem_neighbors.mp (show l ∈ neighbors T A i by unfold A; simp [r])
  have d : k ≠ l := by
    have e : (neighbors T (quarter J H n) i).Nodup := g.row_nd.filter _
    simpa [r] using e
  obtain ⟨c,f⟩ := g.relation hi
  simp only [r,total_cons,total_nil,Rat.add_zero] at f
  apply g.no_two g.high g.transposed.quiet_nd g.transposed.quiet_sub
    g.transposed.many_quiet (g.row.right hk) (g.row.right hl) d
  let D := quietRows U I (transpose H) n
  have w (j : β) (hj : j ∈ D) :
      2*A i k*A i l*(H l j*H k j) = c*c-A i k*A i k-A i l*A i l := by
    have m := congrArg (fun t : Rat => t*t) (f j hj)
    have v := g.transposed.quiet_sub hj
    have := (g.signs _ g.row_mem j v).square
    have := (g.signs _ (g.row.right hk) j v).square
    have := (g.signs _ (g.row.right hl) j v).square
    unfold A; grind
  refine agree_of_product g.transposed.quiet_ne
    (fun j hj => g.signs _ (g.row.right hk) j (g.transposed.quiet_sub hj))
    (fun j hj => g.signs _ (g.row.right hl) j (g.transposed.quiet_sub hj)) ?_
  intro j hj m hm
  have e := (w j hj).trans (w m hm).symm
  grind

theorem degree_three (hi : i ∈ activeRows T J H n) : 3 ≤ degree T (quarter J H n) i := by
  have b := degree_positive hi
  have h := (mem_noisy.mp hi).1
  unfold degree at b ⊢
  cases v : neighbors T (quarter J H n) i with
  | nil => rw [v,List.length_nil] at b; omega
  | cons k K =>
    cases K with
    | nil =>
      obtain ⟨hk,r⟩ := g.leaf h v
      exact False.elim (g.no_two g.high g.transposed.quiet_nd g.transposed.quiet_sub
        g.transposed.many_quiet g.row_mem (g.row.right hk) (by have := g.row_out; grind) r)
    | cons l L =>
      cases L with
      | nil => exact False.elim (g.no_pair h v)
      | cons => simp

end FJ.MaxDet.Band.SingletonCase
