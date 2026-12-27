import FJ.Combinatorics.HadamardOrders.LastBit
import FJ.Combinatorics.HadamardOrders.TriInsert

/-! The paired step holds the prefix fixed under the small Walsh
conjugation. Recolouring can then put the pairing bit back at the end. -/
namespace Skew.Poly
open Tree
open scoped Classical
private local instance (n : Nat) : Index (Bits n) := bitsIndex n
variable {n h : Nat} {M N : Coeff (Bits n)}

def Shared (n : Nat) (M : Coeff (Bits n)) :=
  ∃ t : Tree n, ∀ x, ∃ a : Bool, ∀ c d p q z,
    On (q = (p ^^ a) ∧ z = act n t x) (M (c,p,x) (d,q,z))

theorem Last.spread (P : Last n M) (u v : Bool) : Shared n (Poly.layer u v
M) := by
  obtain ⟨t,h⟩ := P u v
  refine ⟨t,fun x => ?_⟩
  obtain ⟨a,g⟩ := h x
  refine ⟨a,fun c d p q z => ?_⟩
  rw [layer_at,Int.mul_comm _ (w d v)]
  exact ((g p q z).scale (w_sign c u)).scale (w_sign d v)

theorem Last.reflected (P : Last n Mᵀ) (u v : Bool) : Shared n (layer u v M)ᵀ := by
  have e : (layer u v M)ᵀ = layer v u Mᵀ := by
    simp only [layer,tr_mul,tr_tr,assoc]
  rw [e]; exact P.spread v u

theorem Shared.twist (P : Shared n M) (D : Pattern M) : Shared n (twisted M) := by
  obtain ⟨t,h⟩ := P
  refine ⟨t,fun x => ?_⟩
  obtain ⟨a,g⟩ := h x
  obtain ⟨y,b,q⟩ := D.twist.2 x
  suffices e : y = act n t x by rw [← e]; exact ⟨b,q⟩
  apply Classical.byContradiction
  intro bad
  have zero (p r : Bool) : M (false,p,x) (false,r,y) = 0 :=
    (g false false p r y).2 (fun z => bad z.2)
  have sign := (q false false false (false ^^ b) y).1 ⟨rfl,rfl⟩
  simp [twisted,flip_right,flip_left,zero,Sign] at sign

theorem shared_away (P : Shared n M) (Q : Shared n N) :
    Last (n+1) (change old (quad M 0 0 N)) := by
  intro c d
  obtain ⟨t,h⟩ := P
  obtain ⟨s,g⟩ := Q
  refine ⟨(false,fun i => if i then s else t),fun ⟨i,x⟩ => ?_⟩
  cases i
  · obtain ⟨a,u⟩ := h x
    refine ⟨a,fun p q ⟨j,y⟩ => ?_⟩
    change On (q = (p ^^ a) ∧ ((j,y) : Bool × Bits n) = (false,act n t x)) _
    cases j
    · exact (u (c ^^ p) (d ^^ q) p q y).change (by simp)
    · simp [On,change,old,quad]
  · obtain ⟨a,u⟩ := g x
    refine ⟨a,fun p q ⟨j,y⟩ => ?_⟩
    change On (q = (p ^^ a) ∧ ((j,y) : Bool × Bits n) = (true,act n s x)) _
    cases j
    · simp [On,change,old,quad]
    · exact (u (c ^^ p) (d ^^ q) p q y).change (by simp)

theorem shared_middle (n : Nat) :
    Last (n+1) (change old (quad 0 (flipBit (α:=Bits n)) flipBit 0)) := by
  intro c d
  refine ⟨(true,fun _ => idTree n), fun ⟨i,x⟩ => ⟨c ^^ d,fun p q ⟨j,y⟩ => ?_⟩⟩
  have e : (c ^^ p) = (d ^^ q) ↔ q = (p ^^ (c ^^ d)) := by
    cases c <;> cases d <;> cases p <;> cases q <;> decide
  change On (q = (p ^^ (c ^^ d)) ∧ ((j,y) : Bool × Bits n) = (i ^^ true,act n (idTree n) x)) _
  cases i <;> cases j <;> simp [change,old,quad,On,flip_entry,e,identity] <;>
    split <;> have := w_sign p q <;> grind

theorem step_ordered {F : Fin h → Coeff (Bits n)} (P : Normal F (2*h))
    (L : ∀ i, Last n (F i)) (R : ∀ i, Last n (F i)ᵀ) :
    ∃ G : Fin (4*h+1) → Coeff (Bool × Bits n), Normal G (2*((4*h+1:Nat):Int)) ∧
      ∀ i, Last (n+1) (G i) := by
  obtain ⟨A,S⟩ := exists_spread F
  let D := fun i => twisted (A (turn i))ᵀ
  let G := fun i => change old (border flipBit A D i)
  have corners : Corner flipBit A D := by
    refine ⟨flip_tr,flip_sq,fun i => ?_⟩
    simp only [D,turn_turn]
    rcases place_cover i with rfl|⟨u,v,k,rfl⟩
    · simp [S.1,twisted_zero,scale_zero]; ext;simp
    · rw [S.2]; exact (layer_pattern_tr _ (R k).matching u v).twist.1
  refine ⟨G,?_,?_⟩
  · have H := (corners.border_normal (S.normal P)).change old old_unique
    rw [show 4*(2*(h:Int))+2 = 2*((4*h+1:Nat):Int) by omega] at H
    exact H
  intro i
  rcases place_cover i with rfl|⟨u,v,k,rfl⟩
  · simp only [G,border,central,D,turn_mid,S.1,tr_zero,twisted_zero,if_true]
    exact shared_middle n
  · have z : Shared n (D (place u v k)) := by
      rcases place_cover (turn (place u v k)) with bad|⟨r,s,j,hj⟩
      · have a := congrArg turn bad
        rw [turn_turn,turn_mid] at a
        exact (place_ne u v k a).elim
      · simp only [D,hj,S.2]
        exact ((R j).reflected r s).twist (layer_pattern_tr _ (R j).matching _ _)
    simp only [G,border,central,if_neg (place_ne u v k),S.2]
    exact shared_away ((L k).spread u v) z

end Skew.Poly

namespace Skew
open Poly
open scoped Classical
private local instance (n : Nat) : Index (Bits n) := bitsIndex n

theorem Labelled.step {n h : Nat} (H : Labelled (n+1) h) :
    Labelled (n+2) (4*h+1) := by
  obtain ⟨F,L,f⟩ := H
  obtain ⟨G,N,g⟩ := step_ordered (n:=n) (L.change (move n) (move_unique n))
    (fun i => (f i).last) (fun i => (f i).transpose.last)
  refine ⟨_,N.change (placeLast (n+1)) (placeLast_unique (n+1)),fun i => (g i).ordered⟩

namespace Derives
variable {p : Bool} {u a : Nat}

theorem labelled (D : Derives p u a) :
    ∃ n, u = n+1 ∧ (p = true → 0 < n) ∧ Labelled n a := by
  induction D with
  | seed => exact ⟨0,rfl,by simp,Labelled.single 0⟩
  | @widen p u v a _ e ih =>
    obtain ⟨k,r,h,H⟩ := ih
    exact ⟨v-1,by omega,by intro g; have := h g; omega,H.widen (by omega)⟩
  | product _ _ ih jh =>
    obtain ⟨k,r,h,H⟩ := ih
    obtain ⟨l,s,_,L⟩ := jh
    exact ⟨max k l,by omega,by intro g; have := h g; omega,
      (H.widen (Nat.le_max_left _ _)).product (L.widen (Nat.le_max_right _ _))⟩
  | insert _ _ ih jh =>
    obtain ⟨k,r,_,H⟩ := ih
    obtain ⟨l,s,_,L⟩ := jh
    exact ⟨l+k+2,by omega,by simp,H.insert L⟩
  | pair _ ih =>
    obtain ⟨k,r,_,H⟩ := ih
    exact ⟨k+1,by omega,by simp,H.copy⟩
  | forget _ ih =>
    obtain ⟨k,r,_,H⟩ := ih
    exact ⟨k,r,by simp,H⟩
  | step _ ih =>
    obtain ⟨k,r,h,H⟩ := ih
    have := h rfl
    cases k with
    | zero => omega
    | succ k => exact ⟨k+2,by omega,by simp,H.step⟩

theorem triangular (D : Derives p u a) :
    ∃ P : Packet (u-1) a, P.Full ∧ ∀ t, Ordered (u-1) (P.matrix t) := by
  obtain ⟨n,r,_,H⟩ := D.labelled
  subst u
  exact H.packet

end Derives
#print axioms Derives.triangular
end Skew
