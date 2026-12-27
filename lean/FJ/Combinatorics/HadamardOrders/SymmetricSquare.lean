import FJ.Combinatorics.HadamardOrders.Colour
import FJ.Combinatorics.HadamardOrders.SymmetricBlocks

/-! The two expansions contribute together to a symmetric square. -/
namespace Skew.Sym
open Poly Colour Index
set_option linter.unusedSectionVars false

variable {α : Type} [Index α] [DecidableEq α] {q n : Int}
variable {X Y : Grid α}

def piece (t : Bool) (V : Grid α) : Mat (F × α) :=
  mask t false false ⊗ V false false + mask t false true ⊗ V false true +
  (mask t true false ⊗ V true false + mask t true true ⊗ V true true)

def both (X Y : Grid α) := piece false X + piece true Y

theorem position (X Y : Grid α) (i j : F) (x y : α) :
    both X Y (i,x) (j,y) =
      let k := key i j
      entry i j * ((if k.1 then Y else X) k.2.1 k.2.2 x y) := by
  let f : Key → Mat (F × α) :=
    fun (t,a,b) => mask t a b ⊗ (if t then Y else X) a b
  have eq : both X Y = total f := by
    simp only [total_pair,total_bool,f,both,piece,Bool.false_eq_true,if_false,if_true]
  rw [eq,total_at,sum_single elems nodup (key i j) (mem _)]
  · simp [f,mask]
  · rintro ⟨t,a,b⟩ ne; simp [f,mask,ne]

theorem nil_product (t u : Bool) : piece t X * piece u Y = 0 := by
  simp only [piece,mul_add,add_mul,tensor_mul,Colour.nil,zero_tensor,zero_add]

theorem unlike (t u : Bool) (ne : t ≠ u) :
    piece t X * (piece u Y)ᵀ = 0 ∧ (piece t X)ᵀ * piece u Y = 0 := by
  simp only [piece,tr_add,tr_tensor,mul_add,add_mul,tensor_mul,rows,cols,
    ne,false_and,if_false,zero_tensor,zero_add,and_self]

theorem like (t : Bool) (e : Balanced X n) :
    piece t X * (piece t X)ᵀ + (piece t X)ᵀ * piece t X =
      mass t ⊗ (n •ₘ (1 : Mat α)) := by
  have r : piece t X * (piece t X)ᵀ =
      left t false false ⊗ row X false false + left t false true ⊗ row X false true +
      (left t true false ⊗ row X true false + left t true true ⊗ row X true true) := by
    simp only [piece,row,tr_add,tr_tensor,mul_add,add_mul,tensor_mul,rows,tensor_add,
      and_self,true_and,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false,
      zero_tensor,add_zero,zero_add]
    ext i j; simp only [add_at]; omega
  have c : (piece t X)ᵀ * piece t X =
      right t false false ⊗ col X false false + right t false true ⊗ col X false true +
      (right t true false ⊗ col X true false + right t true true ⊗ col X true true) := by
    simp only [piece,col,tr_add,tr_tensor,mul_add,add_mul,tensor_mul,cols,tensor_add,
      and_self,true_and,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false,
      zero_tensor,add_zero,zero_add]
    ext i j; simp only [add_at]; omega
  rw [r,c]
  simp [e.rows,e.cols,mass,add_tensor]

theorem both_sq (a : Balanced X n) (b : Balanced Y n) :
    Square (both X Y + (both X Y)ᵀ) (16*n) := by
  have z : both X Y * both X Y = 0 := by simp [both,mul_add,add_mul,nil_product]
  have zt : (both X Y)ᵀ * (both X Y)ᵀ = 0 := by rw [← tr_mul,z,tr_zero]
  have e := unlike (X:=X) (Y:=Y) false true (by decide)
  have f := unlike (X:=Y) (Y:=X) true false (by decide)
  have g : both X Y * (both X Y)ᵀ + (both X Y)ᵀ * both X Y =
      (mass false + mass true) ⊗ (n •ₘ (1 : Mat α)) := by
    rw [add_tensor,← like false a,← like true b]
    simp only [both,tr_add,mul_add,add_mul,e.1,e.2,f.1,f.2,add_zero,zero_add]
    ext; simp only [add_at]; omega
  unfold Square
  rw [add_mul,mul_add,mul_add,z,zt,zero_add,add_zero,g,partition,scales]

theorem piece_switch (t : Bool) (S : Mat α) (e : ∀ i j, S * X i j = Y i j * S) :
    D ⊗ S * piece t X = -(piece (!t) Y * D ⊗ S) := by
  simp only [piece,mul_add,add_mul,tensor_mul,exchange,e,neg_tensor]
  ext; simp only [add_at,neg_at]; omega

theorem joined {S : Mat α} (ht : Sᵀ = S) (hs : S * S = q •ₘ 1)
    {V : Grid α} (H : Balanced V n) :
    let A := D ⊗ S
    let B := both (after V S) (before V S)
    (A + (B+Bᵀ))ᵀ = A + (B+Bᵀ) ∧ Square (A + (B+Bᵀ)) (16*q + 16*(q*n)) := by
  let A := D ⊗ S
  let B := both (after V S) (before V S)
  have at' : Aᵀ = A := by rw [show A = D ⊗ S from rfl,tr_tensor,symmetric,ht]
  have g : Anti A B := by
    have e := piece_switch (X:=after V S) (Y:=before V S) false S
      (fun i j => (switch V hs i j).1)
    have f := piece_switch (X:=before V S) (Y:=after V S) true S
      (fun i j => (switch V hs i j).2)
    unfold Anti B A both
    rw [mul_add,add_mul,e,f]
    ext; simp only [Bool.not_false,Bool.not_true,add_at,neg_at]; omega
  have gt : Anti A Bᵀ := by
    have t := congrArg tr g.swap
    simpa only [Anti,tr_mul,tr_neg,at'] using t
  change (A + (B+Bᵀ))ᵀ = A + (B+Bᵀ) ∧ Square _ _
  refine ⟨?_,?_⟩
  · rw [tr_add,tr_add,at',tr_tr]
    ext; simp only [add_at]; omega
  · have gs : Square A (16*q) := Square.tensor square hs
    have c := H.expand ht hs
    exact gs.add (both_sq c.1 c.2) (g.add gt)

end Skew.Sym
