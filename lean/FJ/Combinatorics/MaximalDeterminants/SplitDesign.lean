import FJ.Combinatorics.MaximalDeterminants.DesignFactors

/-! The two pieces of the regular design before adding the first column. -/

namespace FJ.MaxDet.Design

variable {α : Type} [DecidableEq α] {I : List α} {B : Matrix α α}

abbrev Top (α : Type) := α × α
abbrev Bottom (α : Type) := Option α × Option α
abbrev Side (α : Type) := Option α × α

def upper (B : Matrix α α) (a : Top α) : Side α → Rat
  | (none,i) => -signCore B i a.2
  | (some x,i) => δ i a.1 + B i a.1 * signCore B x a.2

def axis (a : Bottom α) (j : Side α) : Rat := δ a.1 j.1

def lower (B : Matrix α α) := tensor (complete B) (rect B)

def half (B : Matrix α α) (s : Rat) (a : Bottom α) (j : Side α) :=
  axis a j + s * lower B a j

theorem upper_sign (h : SkewCore I B) :
    Signs (upper B) (pairs I I) (pairs (extend I) I) := by
  rintro ⟨j,y⟩ hj ⟨x,i⟩ hi
  obtain ⟨r,t⟩ := mem_pairs.mp hj
  obtain ⟨p,q⟩ := mem_pairs.mp hi
  cases x with
  | none =>
    have e := core_signs h i q y t
    rw [upper]; unfold Sign at *; dsimp; grind
  | some x =>
    rw [upper]
    change Sign (δ i j + B i j * signCore B x y)
    by_cases e : i = j
    · subst j; rw [skew_diag h q,δ_self,Rat.zero_mul,Rat.add_zero]; exact .inl rfl
    rw [δ_zero e,Rat.zero_add]
    exact (h.off i q j r e).mul (core_signs h x (vertex_mem.mp p) y t)

theorem half_sign (h : SkewCore I B) {s : Rat} (b : Sign s) :
    Signs (half B s) (pairs (extend I) (extend I)) (pairs (extend I) I) := by
  rintro ⟨x,y⟩ hx ⟨u,i⟩ hu
  obtain ⟨p,q⟩ := mem_pairs.mp hx
  obtain ⟨r,t⟩ := mem_pairs.mp hu
  change Sign (δ x u + s*(complete B x u*rect B y i))
  by_cases e : x = u
  · subst u; rw [(core_skew h).self p,δ_self,Rat.zero_mul,Rat.mul_zero,Rat.add_zero]
    exact .inl rfl
  rw [δ_zero e,Rat.zero_add]
  exact b.mul (((core_skew h).off x p u r e).mul (rect_signs h y q i t))

theorem group_sum (h : SkewCore I B) (d : I.Nodup) {a : Top α}
    (ha : a ∈ pairs I I) (x : Option α) :
    total I (fun i => upper B a (x,i)) = 1 := by
  obtain ⟨r,t⟩ := mem_pairs.mp ha
  cases x with
  | none => simp only [upper,total_minus,core_columns h d t]; grind
  | some x =>
    simp only [upper,total_add,total_mul]
    rw [sum_delta d r,skew_column h r]; grind

theorem upper_gram (h : SkewCore I B) (d : I.Nodup) :
    Orthogonal (pairs I I) (pairs (extend I) I) (upper B) (I.length*((I.length : Rat)+1)) := by
  rintro ⟨j,y⟩ hj ⟨k,z⟩ hk
  obtain ⟨r,t⟩ := mem_pairs.mp hj
  obtain ⟨p,q⟩ := mem_pairs.mp hk
  dsimp only at r t p q
  have dot (x : α) : total I (fun i => upper B (j,y) (some x,i) * upper B (k,z) (some x,i)) =
      δ j k + B j k * signCore B x z + B k j * signCore B x y +
        ((I.length : Rat)*δ j k-1)*(signCore B x y*signCore B x z) := by
    rw [total_congr (g := fun i =>
        δ j i*δ k i + (δ j i*B i k)*signCore B x z + (δ k i*B i j)*signCore B x y +
        (B i j*B i k)*(signCore B x y*signCore B x z))
        (fun i _ => by simp only [upper]; rw [δ_symm i j,δ_symm i k]; grind),
      total_add,total_add,total_add,total_mul,total_mul,total_mul,total_δ d r (δ k),
      total_δ d r (fun i => B i k),total_δ d p (fun i => B i j),skew_column_gram h r p,δ_symm k j]
  unfold gram mm transpose
  rw [total_pairs,total_extend,total_congr (fun x _ => dot x)]
  rw [total_congr (g := fun i => signCore B i y*signCore B i z)
    (fun i _ => by simp only [upper]; grind),core_dual h d t q]
  simp only [total_add,total_const,mul_total]
  rw [core_columns h d q,core_columns h d t,core_dual h d t q,h.skew j r k p,δ_pair]
  dsimp; grind

theorem upper_axis (h : SkewCore I B) (d : I.Nodup) {a : Top α} {b : Bottom α}
    (ha : a ∈ pairs I I) (hb : b ∈ pairs (extend I) (extend I)) :
    total (pairs (extend I) I) (fun u => upper B a u * axis b u) = 1 := by
  simp only [total_pairs,axis,total_mul,group_sum h d ha,Rat.one_mul]
  exact delta_total (extend_unique d) (mem_pairs.mp hb).1

theorem bottom_gram (h : SkewCore I B) (d : I.Nodup) {a b : Bottom α}
    (ha : a ∈ pairs (extend I) (extend I)) (hb : b ∈ pairs (extend I) (extend I)) :
    gram (pairs (extend I) I) axis a b + gram (pairs (extend I) I) (lower B) a b =
    (I.length : Rat)*(I.length+1)*δ a b := by
  obtain ⟨u,v⟩ := mem_pairs.mp ha
  obtain ⟨r,t⟩ := mem_pairs.mp hb
  have eq : gram (pairs (extend I) I) axis a b = I.length*δ a.1 b.1 := by
    simp only [gram,mm,transpose,axis,total_pairs,total_const,mul_total]
    rw [total_δ (extend_unique d) u (δ b.1),δ_symm b.1 a.1]
  rw [eq,lower,tensor_gram,tensor,(core_skew h).gramEq _ u _ r,rect_gram h d v t,
      length_extend,Rat.natCast_add,Rat.natCast_ofNat,δ_pair]
  grind

end FJ.MaxDet.Design
