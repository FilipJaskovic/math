import FJ.Combinatorics.HadamardOrders.Mirrors
import FJ.Combinatorics.HadamardOrders.Halves

/-! Any two sparse arrays satisfying the hypotheses of the
opposite-sign lemma yield an amicable pair at its stated order. -/
namespace Skew.Opposite
open Poly Tree Growth Index
open scoped Classical
private local instance (n : Nat) : Index (Bits n) := bitsIndex n
set_option linter.unusedSectionVars false

variable {ι α β : Type} [Index ι] [Index α] [Index β] [DecidableEq α] [DecidableEq β]
  {k l b v h : Nat} {r s : Int}
  {A : Masks ι α k r} {D : Masks (Bits b) β l s} {P : ArrayOn ι b v}

theorem woven {x y : α} {i j : ι} {p : Prop} {u w : Fin v}
    (c : ∀ i' j', On (i' = i ∧ j' = j) (A.B i' j' x y))
    (d : Picks b D) (g : Draw P i j u w p) (a e : β) :
    On p ((A.product D).weave P ((x,a),u) ((y,e),w)) := by
  obtain ⟨t,z⟩ := g
  obtain ⟨q,f⟩ := d t a e
  have point (m n : ι × Bits b) :
      On (p ∧ m = (i,q) ∧ n = (j,act b t q))
        ((A.product D).B m n (x,a) (y,e) * P m n u w) := by
    obtain ⟨m,o⟩ := m; obtain ⟨n,y'⟩ := n
    change On _ (A.B m n x y * D.B o y' a e * P (m,o) (n,y') u w)
    by_cases h : m = i ∧ n = j
    · rcases h with ⟨rfl,rfl⟩
      by_cases hv : act b t o = y'
      · subst y'
        exact (((c m n).mul (f o)).mul (z _ _)).change (by simp; grind)
      · rw [(z o y').2 (by grind),Int.mul_zero]
        simp only [On,Prod.mk.injEq]; grind
    · rw [(c m n).2 h,Int.zero_mul,Int.zero_mul]
      simp only [On,Prod.mk.injEq]; grind
  constructor
  · intro hp
    apply (A.product D).at_one P _ _ _ _ (i,q) (j,act b t q)
    · exact (point _ _).1 ⟨hp,rfl,rfl⟩
    · intro m n ne; exact (point m n).2 (by grind)
  · intro hp
    simp only [Masks.weave,Masks.row,total_at,tensor_at]
    apply sum_vanish
    intro m; apply sum_vanish; intro n
    exact (point m n).2 (by grind)

theorem fits (c : Mirrors A) (d : Picks b D) (g : Oriented P) :
    ((A.product D).frames v).Fits ((A.product D).weave P) := by
  refine ⟨(A.product D).weave_skew _,(A.product D).weave_sym _,?_⟩
  intro ⟨⟨x,a⟩,u⟩ ⟨⟨y,e⟩,w⟩
  change Duel (u ≠ w) _ _
  obtain ⟨i,j,z⟩ := c x y
  obtain ⟨p,q,f1,f2,o1,o2⟩ := g i j u w
  have h1 := woven (A:=A) (x:=x) (y:=y) (fun m n => (z m n).1) d f1 a e
  have h2 := woven (A:=A) (x:=y) (y:=x) (fun m n => (z m n).2) d f2 e a
  constructor
  · intro ne
    rcases o1 ne with h|h
    · exact .inl ⟨h1.1 h.1,h2.2 h.2⟩
    · exact .inr ⟨h1.2 h.1,h2.1 h.2⟩
  · intro eq
    exact ⟨h1.2 (o2 (by grind)).1,h2.2 (o2 (by grind)).2⟩

theorem contract (c : Mirrors A) (d : Picks b D) (g : Oriented P)
    (e : v = 2*h+1) {u : Int} (a : Gram P u)
    (n : r*s*u = (↑(k*l) : Int)*h) :
    Amicable (16*(k*l)*v) := by
  apply ((A.product D).frames v).finish (fits c d g) e
  rw [← n]
  apply (A.product D).gram P
  intro i j
  have t := a i j
  by_cases eq : i = j
  · rw [if_pos eq] at t ⊢
    exact t
  · rw [if_neg eq] at t ⊢
    exact t

/-- With 2^(2p+1) labels and b internal bits, the extra bit gives
a power-of-four label count and can be absorbed in the paired selector. -/
theorem amicable {p : Nat} {P Q : ArrayOn (Bits (2*p+1)) b v}
    {f : Choice (Bits (2*p+1)) v}
    (e : v = 2*h+1) (u : Gram P (2^(2*p+1)*((v:Int)-1)))
    (w : Gram Q (2^(2*p+1)*((v:Int)-1))) (g : OppositeSigns P Q f) :
    Amicable (16*(2^(10*(p+1))*2^(4*b+1))*v) := by
  obtain ⟨α,ix,de,A,c⟩ := mirrors (p+1)
  letI : Index α := ix
  letI : DecidableEq α := de
  obtain ⟨β,iy,df,r,hr,D,d,_⟩ := Growth.supply b
  letI : Index β := iy
  letI : DecidableEq β := df
  have o := halves_oriented g
  have a := halves_gram g u w
  refine contract c d o e a ?_
  rw [e,hr]
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow,Int.natCast_one,
    show ((2 : Nat) : Int) = 2 by rfl, Int.add_sub_cancel]
  have z : (2:Int)^(10*(p+1)) = 2^(8*(p+1)) * 2^(2*p+1) * 2 := by
    rw [← Int.pow_add,← Int.pow_succ,show (8*(p+1)+(2*p+1)).succ = 10*(p+1) by omega]
  rw [z]
  grind

end Skew.Opposite
