import FJ.Combinatorics.MaximalDeterminants.SplitDesign

/-! Regular sign matrices at order 2q(q+1)+1 from every skew core of order q. -/

namespace FJ.MaxDet.Design

variable {α : Type}

abbrev Row (α : Type) := Top α ⊕ Bottom α
abbrev Column (α : Type) := Option (Bool × Side α)

def rows (I : List α) := tagged (pairs I I) (pairs (extend I) (extend I))
def columns (I : List α) := extend (pairs [false,true] (pairs (extend I) I))

def order (q : Nat) := 2*q*(q+1)+1

theorem row_count (I : List α) : (rows I).length = order I.length := by
  simp only [rows,length_tagged,length_pairs,length_extend,order]; grind

theorem col_count (I : List α) : (columns I).length = order I.length := by
  simp only [columns,length_extend,length_pairs,List.length_cons,List.length_nil,order]; grind

theorem row_unique {I : List α} (d : I.Nodup) : (rows I).Nodup :=
  tagged_nodup (pairs_nodup d d) (pairs_nodup (extend_unique d) (extend_unique d))

theorem col_unique {I : List α} (d : I.Nodup) : (columns I).Nodup :=
  extend_unique (pairs_nodup (by simp) (pairs_nodup (extend_unique d) d))

theorem total_columns (I : List α) (f : Column α → Rat) :
    total (columns I) f = f none + total (pairs (extend I) I)
      (fun j => f (some (false,j)) + f (some (true,j))) := by
  simp only [columns,total_extend,total_pairs,total_cons,total_nil,total_add,Rat.add_zero]; grind

def pm (t : Bool) : Rat := if t then -1 else 1

variable [DecidableEq α] {I : List α} {B : Matrix α α}

def matrix (B : Matrix α α) : Matrix (Row α) (Column α)
  | .inl _, none => -1
  | .inr _, none => 1
  | .inl i, some (_,j) => upper B i j
  | .inr i, some (t,j) => half B (pm t) i j

theorem signs (h : SkewCore I B) : Signs (matrix B) (rows I) (columns I) := by
  intro i hi j hj
  cases i with
  | inl a =>
    cases j
    · exact .inr rfl
    · exact upper_sign h _ (mem_left.mp hi) _ (mem_pairs.mp (vertex_mem.mp hj)).2
  | inr b =>
    cases j with
    | none => exact .inl rfl
    | some j =>
      have t : Sign (pm j.1) := by unfold pm Sign; split <;> simp
      exact half_sign h t _ (mem_right.mp hi) _ (mem_pairs.mp (vertex_mem.mp hj)).2

theorem margin (h : SkewCore I B) (d : I.Nodup) (i : Row α) (hi : i ∈ rows I) :
    rowSum (columns I) (matrix B) i = 2*I.length+1 := by
  rw [rowSum,total_columns]
  cases i with
  | inl a =>
    simp only [matrix,total_add,total_pairs,group_sum h d (mem_left.mp hi),total_const,
      length_extend,Rat.natCast_add,Rat.natCast_ofNat]; grind
  | inr b =>
    rw [total_congr (g := fun j => 2 * axis b j) (fun j _ => by
      simp only [matrix,half,pm]; grind),mul_total]
    simp only [axis,total_pairs,total_const,mul_total,matrix]
    rw [delta_total (extend_unique d) (mem_pairs.mp (mem_right.mp hi)).1]; grind

private theorem mixed (h : SkewCore I B) (d : I.Nodup) {a : Top α} {b : Bottom α}
    (ha : a ∈ pairs I I) (hb : b ∈ pairs (extend I) (extend I)) :
    gram (columns I) (matrix B) (.inl a) (.inr b) = 1 := by
  rw [gram,mm,total_columns]
  rw [total_congr (g := fun j => 2 * (upper B a j * axis b j)) (fun j _ => by
    simp only [matrix,transpose,half,pm]; grind),mul_total,upper_axis h d ha hb]
  simp only [matrix,transpose]; grind

theorem design_gram (h : SkewCore I B) (d : I.Nodup) :
    RankOneGram (rows I) (columns I) (matrix B) (2*I.length*(I.length+1)) := by
  intro i hi k hk
  cases i with
  | inl a =>
    cases k with
    | inl b =>
      rw [gram,mm,total_columns]
      rw [total_congr (g := fun j => 2 * (upper B a j * upper B b j)) (fun j _ => by
        simp only [matrix,transpose]; grind),mul_total]
      change (-1 : Rat)*(-1)+2*gram (pairs (extend I) I) (upper B) a b = _
      rw [upper_gram h d _ (mem_left.mp hi) _ (mem_left.mp hk)]
      simp only [δ,Sum.inl.injEq]; grind
    | inr b =>
      rw [mixed h d (mem_left.mp hi) (mem_right.mp hk),δ_zero (by simp)]; grind
  | inr a =>
    cases k with
    | inl b =>
      rw [gram_symm,mixed h d (mem_left.mp hk) (mem_right.mp hi),δ_zero (by simp)]; grind
    | inr b =>
      rw [gram,mm,total_columns]
      rw [total_congr (g := fun j => 2 * (axis a j*axis b j+lower B a j*lower B b j))
        (fun j _ => by simp only [matrix,transpose,half,pm]; grind),mul_total,total_add]
      change (1:Rat)*1 + 2*(gram (pairs (extend I) I) axis a b +
        gram (pairs (extend I) I) (lower B) a b) = _
      rw [bottom_gram h d (mem_right.mp hi) (mem_right.mp hk)]
      simp only [δ,Sum.inr.injEq]; grind

end FJ.MaxDet.Design
