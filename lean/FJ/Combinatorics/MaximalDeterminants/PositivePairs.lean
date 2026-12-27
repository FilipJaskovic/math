import FJ.Combinatorics.MaximalDeterminants.ColumnDeletion

/-! Positive sets from an odd number of paired lines and their common product. -/

namespace FJ.MaxDet.Design

variable {α β : Type} {I T : List α}

theorem pairs_sub {J U : List β} (p : T ⊆ I) (q : U ⊆ J) : pairs T U ⊆ pairs I J := by
  intro i hi
  obtain ⟨a,b⟩ := mem_pairs.mp hi
  exact mem_pairs.mpr ⟨p a,q b⟩

theorem doubled_sub (p : T ⊆ I) : doubled T ⊆ doubled I := by
  rintro (_|j) hj
  · exact star_mem _
  exact vertex_mem.mpr (pairs_sub p (List.Subset.refl bits) (vertex_mem.mp hj))

def oddColumns (T : List α) := (doubled T).map (fun i => some (i,true))

theorem oddColumns_sub (p : T ⊆ I) : oddColumns T ⊆ doubled (doubled I) := by
  intro i hi
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hi
  exact vertex_mem.mpr (mem_pairs.mpr ⟨doubled_sub p hk,by simp [bits]⟩)

theorem oddColumns_unique (d : T.Nodup) : (oddColumns T).Nodup :=
  nodup_map (by simp) (double_unique d)

theorem oddColumns_length (T : List α) : (oddColumns T).length = T.length*2+1 := by
  rw [oddColumns,List.length_map,double_size]

theorem paired_product {f : Option (α × Bool) → Rat}
    (o : T.length%2 = 1) (s : Sign (f none))
    (p : ∀ i ∈ T, f (some (i,false))*f (some (i,true)) = f none) :
    prod (doubled T) f = 1 := by
  simp only [doubled,extend,prod_cons,prod_map,prod_pairs,bits,prod_nil,Rat.mul_one]
  rw [prod_congr p,prod_const,s.odd_pow o,s.square]

variable [DecidableEq α] {B : Matrix α α}

theorem positive_rows (h : SkewCore I B) (d : I.Nodup) (p : T ⊆ I) (o : T.length%2 = 1)
    (j : Option (α × Bool)) (hj : j ∈ doubled I) :
    prod (doubled T) (fun i => signCore (doubleCore B) i j) = 1 :=
  paired_product o (core_signs (doubled_skew h d) _ (star_mem _) _ hj)
    (fun _ hi => row_pair h (p hi) hj)

theorem positive_columns (h : SkewCore I B) (d : I.Nodup) (p : T ⊆ I) (o : T.length%2 = 1)
    (j : Option (Option (α × Bool) × Bool)) (hj : j ∈ doubled (doubled I)) :
    prod (oddColumns T) (signCore (doubleCore (doubleCore B)) j) = 1 := by
  rw [oddColumns,prod_map]
  have z : some (none,true) ∈ doubled (doubled I) := by simp [doubled,bits]
  exact paired_product o
    (core_signs (doubled_skew (doubled_skew h d) (double_unique d)) _ hj _ z)
    (fun _ hi => column_pair h d (p hi) hj)

abbrev twice (α : Type) := Option (Option (α × Bool) × Bool)
abbrev domain (I : List α) := doubled (doubled I)
abbrev twiceCore (B : Matrix α α) := doubleCore (doubleCore B)

theorem twice_skew (h : SkewCore I B) (d : I.Nodup) :
    SkewCore (domain I) (twiceCore B) :=
  doubled_skew (doubled_skew h d) (double_unique d)

def baseRows (I : List α) : List (Row (twice α)) := rowCut none (oddColumns (I.take 3))
def triple (I : List α) : List (twice α) := doubled ((doubled I).take 1)
def baseCols (I : List α) : List (Column (twice α)) := colCut (triple I) (oddColumns (I.take 1))

theorem nine_rows (h : SkewCore I B) (d : I.Nodup) (p : 3 ≤ I.length) :
    Cut (matrix (twiceCore B)) (rows (domain I)) (columns (domain I)) (baseRows I) 9 (-1) := by
  have t : (I.take 3).length = 3 := by rw [List.length_take]; omega
  have s := List.take_subset 3 I
  have g := row_cut (twice_skew h d) (oddColumns_unique (d.take)) (oddColumns_sub s)
    (by rw [oddColumns_length,t]) (j := none) (star_mem _)
    (positive_columns h d s (by omega))
  rw [oddColumns_length,t] at g
  exact g

theorem nine_cols (h : SkewCore I B) (d : I.Nodup) (p : 1 ≤ I.length) :
    Cut (transpose (matrix (twiceCore B))) (columns (domain I)) (rows (domain I))
      (baseCols I) 9 (-1) := by
  have t : (I.take 1).length = 1 := by rw [List.length_take]; omega
  have v : ((doubled I).take 1).length = 1 := by rw [List.length_take,double_size]; omega
  have a := List.take_subset 1 (doubled I)
  have b := List.take_subset 1 I
  have g := column_cut (twice_skew h d) (double_unique ((double_unique d).take))
    (oddColumns_unique (d.take)) (doubled_sub a) (oddColumns_sub b)
    (by rw [double_size,v]) (by rw [oddColumns_length,t])
    (positive_rows (doubled_skew h d) (double_unique d) a (by omega))
    (positive_columns h d b (by omega))
  rw [double_size,oddColumns_length,t,v] at g
  exact g

end FJ.MaxDet.Design
