import FJ.Combinatorics.MaximalDeterminants.CutSupport

/-! Disjoint positive quadruples of bottom rows in the doubled design. -/

namespace FJ.MaxDet.Design

variable {α : Type} {I : List α}

def pack : Option α → Bool → Option (Option (α × Bool))
  | none, true => none
  | none, false => some none
  | some i, t => some (some (i,t))

theorem identify_pack (x : Option α) (t : Bool) : identify (pack x t) = (x,t) := by
  cases x <;> cases t <;> rfl

theorem pack_inj {x y : Option α} {s t : Bool} (h : pack x s = pack y t) : x = y ∧ s = t := by
  have g := congrArg identify h
  simpa only [identify_pack,Prod.mk.injEq] using g

theorem pack_mem {x : Option α} (hx : x ∈ extend I) (t : Bool) :
    pack x t ∈ extend (doubled I) := by
  cases x <;> cases t <;> simp_all [pack,doubled,bits]

abbrev QuadKey (α : Type) := twice α × Option α

def groupRow (x : QuadKey α) (s t : Bool) : Row (twice α) :=
  .inr (some x.1,pack (pack x.2 s) t)

theorem groupRow_inj (x y : QuadKey α) (s t u v : Bool) (e : groupRow x s u = groupRow y t v) :
    x = y ∧ s = t ∧ u = v := by
  simp only [groupRow,Sum.inr.injEq,Prod.mk.injEq,Option.some.injEq] at e
  obtain ⟨h,rfl⟩ := pack_inj e.2
  obtain ⟨g,rfl⟩ := pack_inj h
  exact ⟨Prod.ext e.1 g,rfl,rfl⟩

theorem groupRow_mem {x : QuadKey α} (hx : x ∈ pairs (domain I) (extend I)) (s t : Bool) :
    groupRow x s t ∈ rows (domain I) ∧ groupRow x s t ∉ baseRows I := by
  obtain ⟨a,b⟩ := mem_pairs.mp hx
  refine ⟨mem_right.mpr (mem_pairs.mpr ⟨vertex_mem.mpr a,pack_mem (pack_mem b s) t⟩),?_⟩
  simp [groupRow,baseRows,rowCut]

variable [DecidableEq α] {B : Matrix α α}

theorem rect_pair (h : SkewCore I B) {x : Option α} (hx : x ∈ extend I)
    {i : Option (α × Bool)} (hi : i ∈ doubled I) :
    rect (doubleCore B) (pack x false) i * rect (doubleCore B) (pack x true) i =
      signCore (doubleCore B) none i := by
  cases x with
  | none => exact Rat.mul_one _
  | some x => exact row_pair h (vertex_mem.mp hx) hi

theorem row_quads_of (h : SkewCore I B) (d : I.Nodup)
    {E : List (Row (twice α))} (avoid : ∀ x ∈ pairs (domain I) (extend I), ∀ s t, groupRow x s t ∉ E) :
    Quads (matrix (twiceCore B)) (rows (domain I)) (columns (domain I)) E
      ((domain I).length*(I.length+1)) := by
  have p := twice_skew h d
  rw [← length_extend,← length_pairs]
  refine quad_builder (pairs_nodup (double_unique (double_unique d)) (extend_unique d))
    groupRow groupRow_inj (fun x hx s t => ⟨(groupRow_mem hx s t).1,avoid x hx s t⟩) ?_
  rintro x hx (_|⟨t,z,i⟩) hj
  · simp [matrix,groupRow]
  obtain ⟨a,b⟩ := mem_pairs.mp hx
  obtain ⟨u,v⟩ := mem_pairs.mp (mem_pairs.mp (vertex_mem.mp hj)).2
  have w : some x.1 ∈ extend (domain I) := vertex_mem.mpr a
  have c := core_skew p
  have eq (s : Bool) : matrix (twiceCore B) (groupRow x s false) (some (t,z,i)) *
      matrix (twiceCore B) (groupRow x s true) (some (t,z,i)) =
      if some x.1 = z then 1 else signCore (twiceCore B) none i := by
    change (δ (some x.1) z + pm t * (complete (twiceCore B) (some x.1) z *
        rect (twiceCore B) (pack (pack x.2 s) false) i)) *
      (δ (some x.1) z + pm t * (complete (twiceCore B) (some x.1) z *
        rect (twiceCore B) (pack (pack x.2 s) true) i)) = _
    by_cases g : some x.1 = z
    · subst z; rw [c.self w,δ_self,if_pos rfl]; grind
    have q := (c.off _ w _ u g).square
    have e : pm t * pm t = 1 := by cases t <;> decide +kernel
    have r := rect_pair (doubled_skew h d) (pack_mem b s) (i := i) v
    rw [δ_zero g,if_neg g]
    unfold twiceCore at *; grind
  rw [eq,eq]; split
  · exact Rat.one_mul _
  exact (core_signs p _ (star_mem _) _ v).square

theorem row_quads (h : SkewCore I B) (d : I.Nodup) :
    Quads (matrix (twiceCore B)) (rows (domain I)) (columns (domain I)) (baseRows I)
      ((domain I).length*(I.length+1)) :=
  row_quads_of h d fun _ hx s t => (groupRow_mem hx s t).2

end FJ.MaxDet.Design
