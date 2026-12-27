import FJ.Combinatorics.MaximalDeterminants.DoubleCore

/-! Deleting full rows, including their intersections with the deleted columns. -/

namespace FJ.MaxDet

variable {α β : Type}

theorem prod_one (J : List α) : prod J (fun _ => 1) = 1 := by
  induction J <;> simp only [prod_cons,prod_nil,Rat.one_mul, *]

theorem prod_comm (I : List α) (J : List β) (f : α → β → Rat) :
    prod I (fun i => prod J (f i)) = prod J (fun j => prod I (fun i => f i j)) := by
  induction I with
  | nil => simp only [prod_nil,prod_one]
  | cons i I ih =>
    simp only [prod_cons]
    rw [ih,prod_times J (f i) (fun j => prod I (fun k => f k j))]

theorem prod_odd_mul {I : List α} {x : Rat} (s : Sign x) (o : I.length%2 = 1)
    {f : α → Rat} (p : prod I f = 1) :
    prod I (fun i => x * f i) = x := by
  rw [prod_times I (fun _ => x) f,prod_const,s.odd_pow o,p,Rat.mul_one]

def Cut (A : Matrix α β) (I : List α) (J : List β) (K : List α) (n : Nat) (s : Rat) :=
  K.Nodup ∧ K ⊆ I ∧ K.length = n ∧ ∀ j ∈ J, prod K (fun i => A i j) = s

namespace Design

def rowCut (j : α) (V : List α) : List (Row α) :=
  (V.map (fun y => Sum.inl (j,y))) ++ [.inr (none,some j),.inr (none,none)]

variable {I V : List α} {j : α}

theorem rowCut_unique (d : V.Nodup) (j : α) : (rowCut j V).Nodup := by
  exact List.nodup_append.mpr ⟨nodup_map (by simp) d,by simp,by simp⟩

theorem rowCut_sub (v : V ⊆ I) (hj : j ∈ I) : rowCut j V ⊆ rows I := by
  intro i hi
  simp only [rowCut,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with ⟨y,hy,rfl⟩ | rfl | rfl
  · exact mem_left.mpr (mem_pairs.mpr ⟨hj,v hy⟩)
  · simp [rows,hj]
  · simp [rows]

variable [DecidableEq α] {B : Matrix α α}

theorem top_product (h : SkewCore I B) (o : V.length%2 = 1) (hj : j ∈ I)
    (p : ∀ i ∈ I, prod V (signCore B i) = 1) {x : Option α} {i : α}
    (hx : x ∈ extend I) (hi : i ∈ I) :
    prod V (fun y => upper B (j,y) (x,i)) =
      match x with | none => -1 | some _ => -signCore B j i := by
  cases x with
  | none =>
    simp only [upper]
    simpa only [Rat.neg_mul,Rat.one_mul] using
      prod_odd_mul (x := -1) (.inr rfl) o (p i hi)
  | some x =>
    change prod V (fun y => δ i j + B i j * signCore B x y) = -signCore B j i
    by_cases q : i = j
    · subst i
      simp only [signCore,skew_diag h hj,δ_self,Rat.zero_mul,Rat.add_zero,prod_one]; grind
    simp only [δ_zero q,Rat.zero_add]
    rw [prod_odd_mul (h.off i hi j hj q) o (p x (vertex_mem.mp hx))]
    rw [signCore,δ_zero (Ne.symm q)]; have := h.skew i hi j hj; grind

theorem row_cut (h : SkewCore I B) (d : V.Nodup) (s : V ⊆ I) (o : V.length%2 = 1)
    (hj : j ∈ I) (p : ∀ i ∈ I, prod V (signCore B i) = 1) :
    Cut (matrix B) (rows I) (columns I) (rowCut j V) (V.length+2) (-1) := by
  refine ⟨rowCut_unique d j,rowCut_sub s hj,by simp [rowCut],?_⟩
  rintro (_|⟨t,x,i⟩) hk
  · simp only [rowCut,prod_append,prod_map,prod_cons,prod_nil,matrix,Rat.mul_one,prod_const]
    exact Sign.odd_pow (x := -1) (.inr rfl) o
  have v := mem_pairs.mp (mem_pairs.mp (vertex_mem.mp hk)).2
  have r := top_product h o hj p (x := x) (i := i) v.1 v.2
  have z := (core_signs h j hj i v.2).square
  have m : pm t * pm t = 1 := by cases t <;> decide +kernel
  simp only [rowCut,prod_append,prod_map,prod_cons,prod_nil,matrix,Rat.mul_one,r]
  cases x <;> simp [half,axis,lower,tensor,complete,rect,δ] <;> grind

end Design
end FJ.MaxDet
