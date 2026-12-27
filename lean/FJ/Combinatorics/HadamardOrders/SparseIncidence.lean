import FJ.Combinatorics.HadamardOrders.Incidence

/-! For the seven lengths there is one signed permutation on each
unequal pair of vertices for each tag. The same row-count argument
therefore gives the incident list without assuming one. -/
namespace Skew.Fitting
open Index Poly Band Extension Numbering Quartic Tree
open scoped Classical
private local instance (n : Nat) : Index (Bits n) := bitsIndex n
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000

variable {β κ σ : Type} [Index β] [DecidableEq β] [Index κ] [DecidableEq κ]
  [Index σ] [DecidableEq σ] {n v k : Nat} {s : Int}
  {p : Place σ n → β → Bool} {A B : β → Mat (Place σ n)}
  {E : σ → σ → Prop}

theorem board_value (a : Board p A B s E) (x y : σ × Tag) (i : Word n) :
    sum elems (fun j => sum elems
      (fun b => A b (x,i) (y,j) * A b (x,i) (y,j))) =
      if E x.1 y.1 then 1 else 0 := by
  obtain ⟨b,⟨_,_,⟨⟨t,d⟩,_⟩,_⟩,q,_⟩ := a.cover x y
  let l : Word n := act (n+1) t i
  have one (j : Word n) :
      sum elems (fun c => A c (x,i) (y,j) * A c (x,i) (y,j)) =
      read (A b) x y i j * read (A b) x y i j := by
    rw [sum_single elems nodup b (mem b)]
    · rfl
    · intro c ne
      change read (A c) x y i j * read (A c) x y i j = _
      rw [q c ne i j,Int.zero_mul]
  simp only [one]
  rw [sum_single elems nodup l (mem l)]
  · split
    next h => rcases (d i l).1 ⟨h,rfl⟩ with e|e <;> simp [e]
    next h => simp [(d i l).2 (by simp [h])]
  · intro j ne
    rw [(d i j).2 (fun h => ne h.2.symm),Int.zero_mul]

theorem off_count (i : Fin v) (u : Int) :
    sum elems (fun j => if i ≠ j then 0+u else 0) = u*((v:Int)-1) := by
  have d := congrArg (fun M : Mat Bool => M false false)
    (Block.off_constant i u (1 : Mat Bool))
  simp only [total_at,scale_at,one_at,if_true,Int.mul_one,size_fin] at d
  rw [← d]
  apply congrArg (sum elems)
  funext j
  by_cases e : i = j <;> simp [e]

theorem sparse_weight {p : Place (Site κ v) n → β → Bool}
    {A B : β → Mat (Place (Site κ v) n)}
    (a : Board p A B s unequal) (x : Place (Site κ v) n) :
    sum elems (fun y => sum elems (fun b => A b x y * A b x y)) =
    32*((v:Int)-1)*size κ := by
  obtain ⟨⟨⟨z,i⟩,u⟩,l⟩ := x
  let x := (((z,i),u),l)
  let F y := sum elems (fun b => A b x y * A b x y)
  change sum (pairs (pairs (pairs elems elems) elems) elems) F = _
  rw [sum_pairs]
  simp only [F,x,board_value a]
  rw [sum_pairs]
  have h (y : Site κ v) :
      sum elems (fun _ : Tag => if unequal (z,i) y then (1:Int) else 0) =
      if i ≠ y.2 then 0+32 else 0 := by
    by_cases e : i = y.2 <;> simp [unequal,e,count_equal,show (elems (α:=Tag)).length = 32 from rfl,sum_vanish]
  simp only [h]
  rw [sum_pairs]
  simp only [off_count,count_equal,size]

variable {D : β → Type} [∀ b, Index (D b)] [∀ b, DecidableEq (D b)]
  {R : ∀ b, D b → D b → Prop} {f : ∀ b, Embedding (D b) (Site (Bits k) v)}

theorem sparse_incidence (h : 1 < v) (d : partition unequal f R)
    {M N : ∀ b, Mat (Place (D b) n)}
    (a : ∀ i, Tile (R i) (M i) (N i) (32*((v:Int)-1))) : incidence k f := by
  let z := emptyWord k
  obtain ⟨i,_⟩ := (d (z,⟨0,by omega⟩) (z,⟨1,h⟩)).1.mp (by simp [unequal])
  have g := fill_board d i a
  intro x
  let y : Place (Site (Bits k) v) n := ((x,0,false),emptyWord (n+1))
  have t := sparse_weight g y
  rw [bit_count] at t
  obtain ⟨w,p⟩ := by_weight g.left y (by omega) t
  exact ⟨w,fun j => by simpa only [active,y,decide_eq_true_eq] using p j⟩

theorem sparse_order {h : Nat} (e : v = 2*h+1) (v0 : 1 < v)
    (d : partition unequal f R)
    (tiles : ∀ b, ∃ M N : Mat (Place (D b) n), Tile (R b) M N (32*((v:Int)-1))) :
    Amicable (16*(2^(10*(k+3))*2^(4*(n+1)+1))*v) := by
  let M := fun b => Classical.choose (tiles b)
  let N := fun b => Classical.choose (Classical.choose_spec (tiles b))
  have g (b : β) : Tile (R b) (M b) (N b) (32*((v:Int)-1)) :=
    Classical.choose_spec (Classical.choose_spec (tiles b))
  exact from_partition e (sparse_incidence v0 d g) d tiles

end Skew.Fitting
