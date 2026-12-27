import FJ.Combinatorics.HadamardOrders.GrowthGram

/-! Each triangular graph still selects a unique entry. The outer
changes of basis prepare all four kinds of blocks for the next bit. -/
namespace Skew.Growth
open Split Poly
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

theorem edge_split (s t : Bool) (x y : F) :
    SplitSign (edge s t x y) (colEdge s t x y) (rowEdge s t x y) (diagEdge s t x y) := by
  unfold SplitSign Duel On
  cases s <;> cases t <;> revert x y <;> apply check <;> decide +kernel

theorem SplitSign.mul {a b c d u : Int} (e : SplitSign a b c d)
    (h : Sign u ∨ u = 0) : SplitSign (a*u) (b*u) (c*u) (d*u) := by
  rcases h with (rfl|rfl)|rfl <;> simp [SplitSign,Duel,On,Sign] at * <;> grind

namespace Prepared
variable {α ι : Type} [Index α] [DecidableEq α] [Index ι] {k : Nat} {r : Int}
  {A : Masks ι α k r} (D : Prepared A)

theorem core_valid (i j : ι) (s t : Bool) (x y : α) :
    Sign (D.core i j s t x y) ∨ D.core i j s t x y = 0 := by
  have e := D.signs i j x y
  unfold SplitSign Duel On at e
  cases s <;> cases t <;> simp only [core] <;> grind

def next (z : ι) : Prepared (D.grow z) where
  left := front.turn D.left.pick
  right := back.turn D.right.pick
  row x y := rowEdge x.2 y.2 ⊗ D.core x.1 y.1 x.2 y.2
  col x y := colEdge x.2 y.2 ⊗ D.core x.1 y.1 x.2 y.2
  both x y := diagEdge x.2 y.2 ⊗ D.core x.1 y.1 x.2 y.2
  eqRow := by
    intro x y
    simp only [Outer.turn,grow,block,tensor_mul,one_mul,scalar_tensor,row_edge]
    rfl
  eqCol := by
    intro x y
    simp only [Outer.turn,grow,block,tr_tensor,tr_one,tensor_mul,mul_one,scalar_tensor,col_edge]
    rfl
  eqBoth := by
    intro x y
    simp only [Outer.turn,tr_tensor,tr_one,tensor_mul,mul_one,scalar_tensor,diag_edge]
    rfl
  signs := by
    intro i j x y
    exact (edge_split i.2 j.2 x.1 y.1).mul (D.core_valid i.1 j.1 i.2 j.2 x.2 y.2)

theorem pick_second (i j : ι) (g : Bool) (x y : F × α)
    (h : Sign (A.B i j x.2 y.2)) :
    ∃ s, ∀ a, On (a = s) (D.block (i,a) (j,a ^^ g) x y) := by
  obtain ⟨_,p,q⟩ := D.signs i j x.2 y.2
  cases g
  · rcases pq x.1 y.1 with ⟨r,z⟩|⟨z,r⟩
    · refine ⟨false,?_⟩
      intro a
      cases a
      · exact ⟨fun _ => Poly.sign_mul r h,by simp⟩
      · simp [On,block,core,edge,z]
    · refine ⟨true,?_⟩
      intro a
      cases a
      · simp [On,block,core,edge,z]
      · exact ⟨fun _ => Poly.sign_mul r (q.1 h),by simp⟩
  · rcases p.1 h with ⟨r,z⟩|⟨z,r⟩
    · refine ⟨false,?_⟩
      intro a
      cases a
      · exact ⟨fun _ => Poly.sign_mul (signC _ _) r,by simp⟩
      · simp [On,block,core,edge,z]
    · refine ⟨true,?_⟩
      intro a
      cases a
      · simp [On,block,core,edge,z]
      · exact ⟨fun _ => Poly.sign_mul (signC _ _) r,by simp⟩

theorem no_second (i j : ι) (a t : Bool) (x y : F × α)
    (h : A.B i j x.2 y.2 = 0) : D.block (i,a) (j,t) x y = 0 := by
  have ne : ¬ Sign (A.B i j x.2 y.2) := by simp [h,Sign]
  obtain ⟨_,p,q⟩ := D.signs i j x.2 y.2
  obtain ⟨f,g⟩ := p.2 ne
  have r := q.2 ne
  cases a <;> cases t <;> simp [block,core,h,f,g,r]

end Prepared
end Skew.Growth
