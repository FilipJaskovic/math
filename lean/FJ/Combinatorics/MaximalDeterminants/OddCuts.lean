import FJ.Combinatorics.MaximalDeterminants.EvenStrip

/-! Simultaneous construction of all odd deletions from nine on, apart
from complements of sizes two, six and ten. -/

namespace FJ.MaxDet.Design

variable {α : Type} {I T : List α}

def evenColumns (T : List α) := (pairs T bits).map (fun x => some (some x,true))

theorem evenColumns_sub (p : T ⊆ I) : evenColumns T ⊆ domain I := by
  intro i hi
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hi
  exact vertex_mem.mpr (mem_pairs.mpr ⟨vertex_mem.mpr
    (pairs_sub p (List.Subset.refl bits) hk),by simp [bits]⟩)

theorem evenColumns_unique (d : T.Nodup) : (evenColumns T).Nodup :=
  nodup_map (by simp) (pairs_nodup d (by simp [bits]))

variable [DecidableEq α] {B : Matrix α α}

theorem even_positive (h : SkewCore I B) (d : I.Nodup) (p : T ⊆ I) (o : T.length%2 = 0)
    (j : twice α) (hj : j ∈ domain I) :
    prod (evenColumns T) (signCore (twiceCore B) j) = 1 := by
  have z : some (none,true) ∈ domain I := by simp [domain,doubled,bits]
  have e := core_signs (twice_skew h d) _ hj _ z
  simp only [evenColumns,prod_map,prod_pairs,bits,prod_cons,prod_nil,Rat.mul_one]
  rw [prod_congr (g := fun _ => signCore (twiceCore B) j (some (none,true)))
      (fun i hi => column_pair h d (p hi) hj),prod_const,e.even_pow o]

theorem grow_strip (h : SkewCore I B) (d : I.Nodup)
    {V : List (twice α)} {s : Rat} {n : Nat}
    (b : Cut (transpose (matrix (twiceCore B))) (columns (domain I)) (rows (domain I))
      (colCut (triple I) V) n s)
    (u : V ⊆ domain I) (l : 0 < V.length) (g : V.length < (domain I).length) :
    Grow (transpose (matrix (twiceCore B))) (columns (domain I)) (rows (domain I))
      (n+2) ((4*I.length+1)*(I.length*2+1)) s := by
  have p : ∃ j ∈ domain I, j ∉ V := by
    apply Classical.byContradiction
    intro e
    have a : domain I ⊆ V := fun i hi => Classical.byContradiction (fun f => e ⟨i,hi,f⟩)
    exact Nat.not_le.mpr g (subset_length a (double_unique (double_unique d)))
  obtain ⟨j,hj,nj⟩ := p
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil V (by intro a; simp [a] at l)
  have f : none ∈ triple I := star_mem _
  obtain ⟨E,m,r⟩ := add_two (twice_skew h d) b (triple_sub I) u f hi hj nj
  refine ⟨E,m,col_quads_of h d ?_⟩
  intro x hx a b' t
  exact (mem_rest.mp (mem_pairs.mp hx).1).2 (r _ _ _ t)

theorem col_extras (h : SkewCore I B) (d : I.Nodup) (p : 3 ≤ I.length) :
    Grow (transpose (matrix (twiceCore B))) (columns (domain I)) (rows (domain I)) 11
      ((4*I.length+1)*(I.length*2+1)) (-1) ∧
    Grow (transpose (matrix (twiceCore B))) (columns (domain I)) (rows (domain I)) 14
      ((4*I.length+1)*(I.length*2+1)) 1 := by
  have g : (domain I).length = 4*I.length+3 := by unfold domain; rw [double_size,double_size]; omega
  have u := List.take_subset 2 I
  have v := List.take_subset 1 I
  have t : (evenColumns (I.take 2)).length = 4 := by
    simp [evenColumns,bits,List.length_take]; omega
  have r : (oddColumns (I.take 1)).length = 3 := by rw [oddColumns_length,List.length_take]; omega
  refine ⟨grow_strip h d (nine_cols h d (by omega)) (oddColumns_sub v) (by omega) (by omega),?_⟩
  have a := List.take_subset 1 (doubled I)
  have b := even_strip (twice_skew h d) (triple_unique d) (evenColumns_unique d.take)
    (triple_sub I) (evenColumns_sub u) (by rw [triple_length]) (by omega)
    (positive_rows (doubled_skew h d) (double_unique d) a
      (by rw [List.length_take,double_size]; omega))
    (even_positive h d u (by rw [List.length_take]; omega))
  rw [triple_length,t] at b
  exact grow_strip h d b (evenColumns_sub u) (by omega) (by omega)

theorem odd_deletions (h : SkewCore I B) (d : I.Nodup) (p : 3 ≤ I.length)
    (n : Nat) (r : 9 ≤ n) (u : n ≤ order (domain I).length) (v : n%2 = 1)
    (z : ∀ t ∈ [2,6,10], order (domain I).length - n ≠ t) :
    (∃ K, Cut (matrix (twiceCore B)) (rows (domain I)) (columns (domain I)) K n (-1)) ∧
    ∃ L, Cut (transpose (matrix (twiceCore B))) (columns (domain I)) (rows (domain I)) L n (-1) := by
  classical
  by_cases q : n%4 = 1
  · exact admissible h d p n r u q
  have v3 : n%4 = 3 := by omega
  have a : (domain I).length = 4*I.length+3 := by unfold domain; rw [double_size,double_size]; omega
  have b : (domain I).Nodup := double_unique (double_unique d)
  have f := full_products (twice_skew h d) b (by omega)
  have sz : order (domain I).length = 8*((domain I).length*(I.length+1))+1 := by
    unfold order; rw [a]; grind
  have w : (domain I).length*(I.length+1) ≤ (4*I.length+1)*(I.length*2+1) := by
    rw [a,show (4*I.length+3)*(I.length+1) = 4*(I.length*I.length)+7*I.length+3 by grind,
      show (4*I.length+1)*(I.length*2+1) = 8*(I.length*I.length)+6*I.length+1 by grind]
    have m := Nat.mul_le_mul_right I.length p
    omega
  obtain ⟨g,k⟩ := row_extras h d p
  obtain ⟨l,m⟩ := col_extras h d p
  have z1 := z 2 (by simp)
  have z2 := z 6 (by simp)
  have z3 := z 10 (by simp)
  constructor
  · refine other_sizes (row_unique b) g k f.2 ?_ ?_ n r ?_ v3 ?_ ?_ ?_ <;> rw [row_count] <;> omega
  · refine other_sizes (col_unique b) (l.trim w) (m.trim w) f.1 ?_ ?_ n r ?_ v3 ?_ ?_ ?_ <;>
      rw [col_count] <;> omega

end FJ.MaxDet.Design
