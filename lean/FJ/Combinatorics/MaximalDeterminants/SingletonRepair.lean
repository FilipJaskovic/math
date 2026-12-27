import FJ.Combinatorics.MaximalDeterminants.SupportProduct

/-! The two singleton classes are repaired by one entry change. -/

namespace FJ.MaxDet.Band

variable {α β : Type} {I T : List α} {J U : List β} {A : Matrix α α} {B : Matrix β β}
  {H : Matrix α β} {n a c : Rat}

theorem minimum_degree (h : noisy T A ≠ []) :
    ∃ i ∈ noisy T A, ∀ k ∈ noisy T A, degree T A i ≤ degree T A k := by
  let L := (noisy T A).map (degree T A)
  have f : L ≠ [] := by simpa [L]
  obtain ⟨i,hi,t⟩ := List.mem_map.mp (List.min_mem f)
  refine ⟨i,hi,?_⟩
  intro k hk
  rw [t]
  exact List.min_le_of_mem (List.mem_map.mpr ⟨k,hk,rfl⟩)

theorem sparse_contradiction (p : 1024 ≤ n) (v : 3 ≤ a) (q : 0 ≤ c)
    (x : a*a ≤ 5*n/8+1/2) (y : a*c ≤ 5*n/8+1/2) :
    (a+1)*(c+1) < 13*n/15 := by
  have t := Rat.mul_le_mul_of_nonneg_right v q
  have f := Rat.mul_le_mul_of_nonneg_right p (show 0 ≤ n by grind)
  have b := sq_le (b := n/40) (a := a) (by grind) (by grind)
  grind

namespace SingletonCase

variable [DecidableEq α] [DecidableEq β] {i k : α} {j : β} {r : α} {b : β}
  (g : SingletonCase I J H n r b T U)
include g

omit [DecidableEq β] in
theorem minimum_bound {a : Nat} (v : ∀ i ∈ activeRows T J H n, a ≤ degree T (quarter J H n) i) :
    (a : Rat)*(activeRows T J H n).length ≤ 5*n/8+1/2 :=
  Rat.le_trans (count_minimum g.row_nd (g.row.int_ord g.toShape) v) g.cost_bound

theorem impossible (hi : i ∈ activeRows T J H n)
    (v : ∀ k ∈ activeRows T J H n, degree T (quarter J H n) i ≤ degree T (quarter J H n) k)
    (w : ∀ j ∈ activeRows U I (transpose H) n,
      degree T (quarter J H n) i ≤ degree U (quarter I (transpose H) n) j) : False := by
  let A := quarter J H n
  let a := degree T A i
  have u : a ≤ (activeRows T J H n).length :=
    subset_length (neighbors_in (quarter_symm J H n) (mem_noisy.mp hi).1) (g.row_nd.filter _)
  have t : (3 : Rat) ≤ a := by
    have := Rat.natCast_le_natCast.mpr (g.degree_three hi)
    rwa [Rat.natCast_ofNat] at this
  have x := Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr u)
      (show 0 ≤ (a : Rat) from Rat.natCast_nonneg)) (g.minimum_bound v)
  have y := g.transposed.minimum_bound w
  exact Rat.not_le.mpr (sparse_contradiction g.large t Rat.natCast_nonneg x y) (g.uncertainty hi)

theorem empty_side :
    activeRows T J H n = [] ∨ activeRows U I (transpose H) n = [] := by
  by_cases v : activeRows T J H n = []
  · exact .inl v
  by_cases w : activeRows U I (transpose H) n = []
  · exact .inr w
  obtain ⟨i,hi,x⟩ := minimum_degree v
  obtain ⟨j,hj,y⟩ := minimum_degree w
  by_cases z : degree T (quarter J H n) i ≤ degree U (quarter I (transpose H) n) j
  · exact False.elim (g.impossible hi x (fun k hk => Nat.le_trans z (y k hk)))
  exact False.elim (g.transposed.impossible hj y (fun k hk =>
    Nat.le_trans (Nat.le_of_not_ge z) (x k hk)))

omit [DecidableEq β] in
theorem orthogonal (e : activeRows T J H n = []) : Hadamard T J H := by
  have t := quiet_perm T (quarter J H n)
  rw [show noisy T (quarter J H n) = [] from e,List.append_nil] at t
  exact (g.row.ordinary_orthogonal g.toShape).perm t

theorem repair : WithinTwo I J H := by
  rcases g.empty_side with e|e
  · exact g.row.repair_one g.toShape g.high (g.orthogonal e)
  exact (g.col.repair_one g.toShape.transposed g.transposed.high
    (g.transposed.orthogonal e)).transposed g.toShape.transposed

end SingletonCase

variable [DecidableEq α] [DecidableEq β]

theorem Shape.classify (g : Shape I J H n) (h : High I J H n) :
    WithinTwo I J H ∨ Tight I J H n := by
  obtain ⟨K,T,t⟩ := g.split
  obtain ⟨L,U,u⟩ := g.transposed.split
  rcases t.exclusive u g h with ⟨v,w⟩|r|r|⟨r,s⟩
  · exact ((show Both I J H n from ⟨g,v,w⟩).classify h).imp WithinTwo.exactH id
  · exact .inl (t.repair_two g h r)
  · exact .inl ((u.repair_two g.transposed (h.transposed g) r).transposed g.transposed)
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp r
  obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp s
  exact .inl (SingletonCase.repair ⟨g,h,t,u⟩)

end FJ.MaxDet.Band
