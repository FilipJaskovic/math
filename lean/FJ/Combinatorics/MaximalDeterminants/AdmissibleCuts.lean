import FJ.Combinatorics.MaximalDeterminants.RowQuads

/-! Disjoint column quadruples and simultaneous deletions of every
admissible cardinality, including the full design. -/

namespace FJ.MaxDet.Design

variable {α : Type} {I : List α}

abbrev ColumnKey (α : Type) := Option (twice α) × Option (α × Bool)

def groupCol (x : ColumnKey α) (s t : Bool) : Column (twice α) :=
  some (t,x.1,some (x.2,s))

theorem groupCol_inj (x y : ColumnKey α) (s t u v : Bool) (e : groupCol x s u = groupCol y t v) :
    x = y ∧ s = t ∧ u = v := by
  simp only [groupCol,Option.some.injEq,Prod.mk.injEq] at e
  exact ⟨Prod.ext e.2.1 e.2.2.1,e.2.2.2,e.1⟩

theorem triple_sub (I : List α) : triple I ⊆ domain I := doubled_sub (List.take_subset _ _)
theorem triple_unique (d : I.Nodup) : (triple I).Nodup := double_unique (double_unique d).take

theorem triple_length (I : List α) : (triple I).length = 3 := by
  unfold triple; rw [double_size,List.length_take,double_size]; omega

variable [DecidableEq α] {B : Matrix α α}

def available (I : List α) :=
  rest (extend (domain I)) ((triple I).map some)

theorem available_size (d : I.Nodup) : (available I).length = 4*I.length+1 := by
  have t : (triple I).map some ⊆ extend (domain I) := by
    intro x hx; obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact vertex_mem.mpr (triple_sub I hy)
  have f := rest_length (extend_unique (double_unique (double_unique d)))
    (nodup_map (by simp) (triple_unique d)) t
  rw [List.length_map,triple_length,length_extend] at f
  rw [double_size,double_size] at f
  unfold available; change (rest (extend (doubled (doubled I))) _).length = _; omega

theorem groupCol_mem {x : ColumnKey α} (hx : x ∈ pairs (available I) (doubled I)) (s t : Bool) :
    groupCol x s t ∈ columns (domain I) ∧ groupCol x s t ∉ baseCols I := by
  obtain ⟨a,b⟩ := mem_pairs.mp hx
  obtain ⟨m,n⟩ := mem_rest.mp a
  refine ⟨vertex_mem.mpr (mem_pairs.mpr ⟨by cases t <;> simp,
    mem_pairs.mpr ⟨m,vertex_mem.mpr (mem_pairs.mpr ⟨b,by cases s <;> simp [bits]⟩)⟩⟩),?_⟩
  intro g
  obtain ⟨⟨p,q⟩,hp,h⟩ := List.mem_map.mp g
  simp only [groupCol,Option.some.injEq,Prod.mk.injEq] at h
  exact n (List.mem_map.mpr ⟨p,(mem_pairs.mp hp).1,h.2.1⟩)

theorem col_quads_of (h : SkewCore I B) (d : I.Nodup)
    {E : List (Column (twice α))} (avoid : ∀ x ∈ pairs (available I) (doubled I), ∀ s t, groupCol x s t ∉ E) :
    Quads (transpose (matrix (twiceCore B))) (columns (domain I)) (rows (domain I)) E
      ((4*I.length+1)*(I.length*2+1)) := by
  have p := twice_skew h d
  rw [← available_size d,← double_size,← length_pairs]
  have u : (available I).Nodup := by unfold available rest; exact (extend_unique (double_unique (double_unique d))).filter _
  refine quad_builder (pairs_nodup u (double_unique d)) groupCol groupCol_inj
    (fun x hx s t => ⟨(groupCol_mem hx s t).1,avoid x hx s t⟩) ?_
  rintro x hx (a|a) ha
  · have g := mem_left.mp ha
    obtain ⟨m,n⟩ := mem_pairs.mp hx
    have r := (mem_rest.mp m).1
    have e (s : Bool) : transpose (matrix (twiceCore B)) (groupCol x s false) (.inl a) *
        transpose (matrix (twiceCore B)) (groupCol x s true) (.inl a) = 1 :=
      (upper_sign p _ g (x.1,some (x.2,s)) (mem_pairs.mpr
        ⟨r,vertex_mem.mpr (mem_pairs.mpr ⟨n,by cases s <;> simp [bits]⟩)⟩)).square
    rw [e,e,Rat.one_mul]
  obtain ⟨m,n⟩ := mem_pairs.mp hx
  obtain ⟨g,b⟩ := mem_pairs.mp (mem_right.mp ha)
  have r := (mem_rest.mp m).1
  have c := core_skew p
  have e (s : Bool) : transpose (matrix (twiceCore B)) (groupCol x s false) (.inr a) *
      transpose (matrix (twiceCore B)) (groupCol x s true) (.inr a) =
      if a.1 = x.1 then 1 else -1 := by
    have v := (rect_signs p _ b (some (x.2,s))
      (vertex_mem.mpr (mem_pairs.mpr ⟨n,by cases s <;> simp [bits]⟩))).square
    simp only [transpose,matrix,groupCol,half,axis,lower,tensor,pm]
    by_cases z : a.1 = x.1
    · rw [← z,c.self g,δ_self]; grind
    have q := (c.off _ g _ r z).square
    rw [δ_zero z,if_neg z]; grind
  rw [e,e]; split <;> grind

theorem col_quads (h : SkewCore I B) (d : I.Nodup) :
    Quads (transpose (matrix (twiceCore B))) (columns (domain I)) (rows (domain I)) (baseCols I)
      ((4*I.length+1)*(I.length*2+1)) :=
  col_quads_of h d fun _ hx s t => (groupCol_mem hx s t).2

/-- Two last doublings, with no restriction on the earlier skew core. -/
theorem admissible (h : SkewCore I B) (d : I.Nodup) (p : 3 ≤ I.length)
    (n : Nat) (r : 9 ≤ n) (u : n ≤ order (domain I).length) (v : n%4 = 1) :
    (∃ K, Cut (matrix (twiceCore B)) (rows (domain I)) (columns (domain I)) K n (-1)) ∧
    ∃ L, Cut (transpose (matrix (twiceCore B))) (columns (domain I)) (rows (domain I)) L n (-1) := by
  classical
  have a : (domain I).length = 4*I.length+3 := by unfold domain; rw [double_size,double_size]; omega
  have b : (domain I).Nodup := double_unique (double_unique d)
  have f := full_products (twice_skew h d) b (by omega)
  have z : order (domain I).length = 8*((domain I).length*(I.length+1))+1 := by
    unfold order; rw [a]; grind
  unfold domain at *
  constructor
  · refine all_sizes (row_unique b) (nine_rows h d p) (row_quads h d) f.2 ?_ ?_ n r ?_ v <;>
      rw [row_count] <;> first | omega | exact Nat.le_of_eq z
  refine all_sizes (col_unique b) (nine_cols h d (by omega)) (col_quads h d) f.1 ?_ ?_ n r ?_ v
  · rw [col_count]; omega
  · rw [col_count,z,a]
    have z1 : (4*I.length+3)*(I.length+1) = 4*(I.length*I.length)+7*I.length+3 := by grind
    have z2 : (4*I.length+1)*(I.length*2+1) = 8*(I.length*I.length)+6*I.length+1 := by grind
    have m := Nat.mul_le_mul_right I.length p
    rw [z1,z2]; omega
  · rw [col_count]; exact u

end FJ.MaxDet.Design
