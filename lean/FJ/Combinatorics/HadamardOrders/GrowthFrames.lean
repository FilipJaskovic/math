import FJ.Combinatorics.HadamardOrders.Outer
import FJ.Combinatorics.HadamardOrders.Turn

/-! The two joined frames and their changes of basis. -/
namespace Skew.Growth
open Split Poly
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {α ι : Type} [Index α] [DecidableEq α] [Index ι] {k : Nat} {r : Int}

def joined (D : Bool → Base α k) : Base (F × α) (16*k) where
  H := join (D false).H (D true).H + K ⊗ (1 : Mat α)
  T := join (D false).T (D true).T
  card := by rw [size_prod,size_fin,(D false).card]
  ht := by
    rw [tr_add,join_tr,tr_tensor,(D false).ht,(D true).ht,K_tr,tr_one]
    ext; simp [join]; omega
  tt := by rw [join_tr,(D false).tt,(D true).tt]
  anti := ((join_anti (D false).anti (D true).anti).swap.add (join_k _ _).swap).swap
  hsq := by
    have e := (join_sq (D false).hsq (D true).hsq).add
      ((show Square K (-15) from K_sq).tensor (sq_one (α:=α))) (join_k _ _).swap
    simpa [show 16*((1:Int)-k) + -15 = 1 - 16*k by omega] using e
  tsq := by simpa using join_sq (D false).tsq (D true).tsq
  hs := by
    intro ⟨i,x⟩ ⟨j,y⟩
    have s := join_on i j ((D false).hs x y) ((D true).hs x y)
    exact (s.add ((on_K i j).mul (on_one x y)) (by grind)).change (by grind)
  ts := by
    intro ⟨i,x⟩ ⟨j,y⟩
    have e (b : Bool) : On True ((D b).T x y) :=
      ⟨fun _ => (D b).ts _ _,fun h => (h trivial).elim⟩
    exact (join_on i j (e false) (e true)).1 trivial

namespace Outer
variable (O : Outer)

def liftPair (A B : Mat α) := O.A ⊗ A + O.B ⊗ B

theorem on_lift {p : Prop} {A B : Mat α} {x y : α}
    (i j : F) (a : On p (A x y)) (b : On p (B x y)) :
    On p (O.liftPair A B (i,x) (j,y)) := by
  rcases O.split i j with ⟨s,t⟩ | ⟨s,t⟩
  · simpa [liftPair,t] using a.scale s
  · simpa [liftPair,s] using b.scale t

theorem move (A B : Mat α) : O.liftPair A B * (O.W ⊗ (1 : Mat α)) =
    (O.W ⊗ (1 : Mat α)) * join A B := by
  simp only [liftPair,join,add_mul,mul_add,tensor_mul,mul_one,one_mul,O.first,O.second]

def turn (D : Bool → Base α k) : Turn (joined D) where
  W := O.W ⊗ (1 : Mat α)
  left := by rw [tr_tensor,tr_one,tensor_mul,O.left,one_mul,← scalar_tensor,tensor_one]
  right := by rw [tr_tensor,tr_one,tensor_mul,O.right,one_mul,← scalar_tensor,tensor_one]
  H := O.liftPair (D false).H (D true).H + O.L ⊗ (1 : Mat α)
  T := O.liftPair (D false).T (D true).T
  hw := by simp only [joined,add_mul,mul_add,O.move,tensor_mul,O.skew]
  tw := O.move _ _
  hs := by
    intro ⟨i,x⟩ ⟨j,y⟩
    have s := O.on_lift i j ((D false).hs x y) ((D true).hs x y)
    exact (s.add ((O.ls i j).mul (on_one x y)) (by grind)).change (by grind)
  ts := by
    intro ⟨i,x⟩ ⟨j,y⟩
    have e (b : Bool) : On True ((D b).T x y) :=
      ⟨fun _ => (D b).ts _ _,fun h => (h trivial).elim⟩
    exact (O.on_lift i j (e false) (e true)).1 trivial

end Outer

theorem edge_K (s t : Bool) : Anti K (edge s t) := by
  cases s <;> cases t
  · exact KP
  · exact KC
  · exact KCt
  · exact KQ

theorem align (A B : Bool → Mat α) (X : Mat α) (s t : Bool)
    (e : A s * X = X * B t) :
    join (A false) (A true) * (edge s t ⊗ X) =
    (edge s t ⊗ X) * join (B false) (B true) := by
  have a : P * Cᵀ = 0 := by
    have h := congrArg tr cp
    rwa [tr_mul,P_tr,tr_zero] at h
  have b : Cᵀ * Q = 0 := by
    have h := congrArg tr qc
    rwa [tr_mul,Q_tr,tr_zero] at h
  have c : Q * Cᵀ = Cᵀ * P := by
    have h := congrArg tr pc
    rw [tr_mul,tr_mul,P_tr,Q_tr] at h; exact h.symm
  cases s <;> cases t <;> simp only [edge,join,add_mul,mul_add,tensor_mul,a,b,c,
    pq0,qp0,pc,cp,qc,zero_tensor,zero_add,add_zero,e]

namespace Prepared
variable {A : Masks ι α k r} (D : Prepared A)

def block (x y : ι × Bool) : Mat (F × α) := edge x.2 y.2 ⊗ D.core x.1 y.1 x.2 y.2

theorem block_links (x y : ι × Bool) :
    Links (joined D.left.pick) (joined D.right.pick) (D.block x y) := by
  rcases x with ⟨i,s⟩
  rcases y with ⟨j,t⟩
  obtain ⟨p,q⟩ := D.core_links i j s t
  constructor
  · have a := align (fun b => (D.left.pick b).H) (fun b => -(D.right.pick b).H)
      (D.core i j s t) s t (by rw [mul_neg]; exact p)
    have b := (edge_K s t).tensor (comm_one (D.core i j s t))
    unfold Anti at b
    simp only [joined,block,add_mul,mul_add,a,b]
    simp only [join,tensor_neg,mul_add,mul_neg]
    ext; simp; omega
  · exact align (fun b => (D.left.pick b).T) (fun b => (D.right.pick b).T) _ s t q

end Prepared
end Skew.Growth
