import FJ.Combinatorics.MaximalDeterminants.SwitchCut

/-! Two starting sizes for the remaining odd cardinalities of row selections. -/

namespace FJ.MaxDet.Design

variable {α : Type} [DecidableEq α] {I : List α} {B : Matrix α α}

def low (i : Option α) : Row α := .inr (none,i)

omit [DecidableEq α] in
theorem low_mem {i : α} (hi : i ∈ I) : low (some i) ∈ rows I := by simp [low,rows,hi]

theorem low_pair {i j a : α} (p : ∀ k ∈ I,
    signCore B i k*signCore B j k = signCore B a k) {u : Column α} (hu : u ∈ columns I) :
    matrix B (low (some i)) u * matrix B (low (some j)) u =
    matrix B (low (some a)) u * matrix B (low none) u := by
  rcases u with _|⟨t,x,k⟩
  · rfl
  have g : k ∈ I := (mem_pairs.mp (mem_pairs.mp (vertex_mem.mp hu)).2).2
  have e := p k g
  cases x <;> simp [matrix,low,half,lower,axis,tensor,complete,rect,δ] <;> grind

def shifted (V : List α) (j i k : α) : List (Row α) :=
  V.map (fun y => .inl (j,y)) ++ [low (some i),low (some k)]

theorem pair_replacement {j i k : α} {V : List α} {n : Nat}
    (h : Cut (matrix B) (rows I) (columns I) (rowCut j V) n (-1))
    (d : V.Nodup) (s : V ⊆ I) (hj : j ∈ I) (hi : i ∈ I) (hk : k ∈ I) (ne : i ≠ k)
    (p : ∀ l ∈ I, signCore B i l*signCore B k l = signCore B j l) :
    Cut (matrix B) (rows I) (columns I) (shifted V j i k) n (-1) := by
  obtain ⟨_,_,rfl,u⟩ := h
  refine ⟨List.nodup_append.mpr ⟨nodup_map (by simp) d,by simp [low,ne],by simp [low]⟩,
    ?_,by simp [shifted,rowCut],?_⟩
  · intro l hl
    simp only [shifted,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with ⟨y,hy,rfl⟩ | rfl | rfl
    · exact mem_left.mpr (mem_pairs.mpr ⟨hj,s hy⟩)
    · exact low_mem hi
    · exact low_mem hk
  intro u' hu
  have g := u u' hu
  simp only [shifted,rowCut,prod_append,prod_cons,prod_nil,Rat.mul_one] at g ⊢
  rw [low_pair p hu]
  exact g

theorem row_extras (h : SkewCore I B) (d : I.Nodup) (p : 3 ≤ I.length) :
    Grow (matrix (twiceCore B)) (rows (domain I)) (columns (domain I)) 11
      ((domain I).length*(I.length+1)) (-1) ∧
    Grow (matrix (twiceCore B)) (rows (domain I)) (columns (domain I)) 14
      ((domain I).length*(I.length+1)) 1 := by
  classical
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil I (by intro t; simp [t] at p)
  let a : Option (α × Bool) := none
  let b := some (x,false)
  have ha : a ∈ doubled I := star_mem _
  have hb : b ∈ doubled I := by simp [b,doubled,bits,hx]
  have loc {i} (hi : i ∈ doubled I) (t : Bool) : some (i,t) ∈ domain I :=
    vertex_mem.mpr (mem_pairs.mpr ⟨hi,by cases t <;> simp [bits]⟩)
  let j := some (a,false)
  let k := some (a,true)
  let m := some (b,false)
  let l := some (b,true)
  have hj := loc ha false
  have hk := loc ha true
  have hm := loc hb false
  have hl := loc hb true
  have q := twice_skew h d
  have z := doubled_skew h d
  let V := oddColumns (I.take 3)
  let U := oddColumns (I.take 1)
  have len : V.length = 7 := by unfold V; rw [oddColumns_length,List.length_take]; omega
  have sz : U.length = 3 := by unfold U; rw [oddColumns_length,List.length_take]; omega
  have r9 : Cut (matrix (twiceCore B)) (rows (domain I)) (columns (domain I)) (rowCut j V) 9 (-1) := by
    rw [show 9 = V.length+2 by omega]
    exact row_cut q (oddColumns_unique d.take) (oddColumns_sub (List.take_subset _ _))
      (by change V.length%2=1; omega) hj
      (positive_columns h d (List.take_subset _ _) (by rw [List.length_take]; omega))
  have small : Cut (matrix (twiceCore B)) (rows (domain I)) (columns (domain I)) (rowCut none U) 5 (-1) := by
    rw [show 5 = U.length+2 by omega]
    exact row_cut q (oddColumns_unique d.take) (oddColumns_sub (List.take_subset _ _))
      (by change U.length%2=1; omega) (star_mem _)
      (positive_columns h d (List.take_subset _ _) (by rw [List.length_take]; omega))
  have pa (i : twice α) (hi : i ∈ domain I) := row_pair z ha hi
  have pb (i : twice α) (hi : i ∈ domain I) := row_pair z hb hi
  constructor
  · have m0 : low (some j) ∈ rowCut j V := by simp [rowCut,low]
    have p0 : low (some k) ∉ rowCut j V := by simp [rowCut,low,j,k]
    have p1 : low (some m) ∉ rowCut j V := by simp [rowCut,low,j,m,a,b]
    have p2 : low (some l) ∉ rowCut j V := by simp [rowCut,low,j,l]
    have step := r9.switch m0 (low_mem hk) (low_mem hm) (low_mem hl) p0 p1 p2
      (by simp [low]) (by simp [low,a,b]) (by simp [low]) (by
        intro u hu
        have g := low_pair pa hu
        have f := low_pair pb hu
        have t := (signs q _ (low_mem hk) _ hu).square
        change matrix (twiceCore B) (low (some (some (a,false)))) u = _
        unfold twiceCore at *; grind)
    refine ⟨_,step,row_quads_of h d ?_⟩
    intro w _ u v
    simp only [List.mem_cons]
    simp [groupRow,low,rowCut]
  · have r5 := pair_replacement small (oddColumns_unique d.take) (oddColumns_sub (List.take_subset _ _))
      (star_mem _) hm hl (by simp) pb
    have combo := r9.concat r5 (by
      intro i hi
      simp only [shifted,rowCut,low,j,a,b,List.mem_append,List.mem_map,List.mem_cons] at hi ⊢
      grind)
    rw [show (-1:Rat)*(-1) = 1 by decide +kernel] at combo
    refine ⟨_,combo,row_quads_of h d ?_⟩
    intro w _ u v; simp [groupRow,rowCut,shifted,low]

end FJ.MaxDet.Design
