import FJ.Combinatorics.HadamardOrders.Insert

/-! The two-colour packet rules in the paper. Costs here are full log-widths. -/
namespace Skew

/-- A derivation with a pairing flag, a log-width and an exact length. -/
inductive Derives : Bool → Nat → Nat → Prop where
  | seed : Derives false 1 1
  | widen {p u v a} : Derives p u a → u ≤ v → Derives p v a
  | product {p u v a b} : Derives p u a → Derives p v b → Derives p (max u v) (2*a*b)
  | insert {u v a b} : Derives false u a → Derives false v b → Derives false (u+v+1) (2*a+b)
  | pair {u a} : Derives false u a → Derives true (u+1) a
  | forget {u a} : Derives true u a → Derives false u a
  | step {u a} : Derives true u a → Derives true (u+1) (4*a+1)

def Realized : Bool → Nat → Nat → Prop
  | false,u,a => ∃ (k : Nat) (P : Packet k a), u = k+1 ∧ P.Full
  | true,u,a => ∃ (k : Nat) (P : Packet (k+1) a), u = k+2 ∧ P.Paired

namespace Derives
variable {p : Bool} {u v a b : Nat}

theorem positive (D : Derives p u a) : 0 < u ∧ 0 < a := by
  induction D with
  | product _ _ h g => exact ⟨by omega,Nat.mul_pos (Nat.mul_pos (by decide) h.2) g.2⟩
  | _ => omega

theorem sound (D : Derives p u a) : Realized p u a := by
  induction D with
  | seed =>
    obtain ⟨P,h⟩ := packet_seed 0
    exact ⟨0,P,rfl,h⟩
  | @widen p u v a _ e ih =>
    cases p
    · obtain ⟨k,P,r,h⟩ := ih
      obtain ⟨Q,t⟩ := h.widen (d:=v-1) (by omega)
      exact ⟨v-1,Q,by omega,t⟩
    · obtain ⟨k,P,r,h⟩ := ih
      obtain ⟨Q,t⟩ := h.widen (d:=v-2) (by omega)
      exact ⟨v-2,Q,by omega,t⟩
  | @product p u v a b _ _ ih jh =>
    cases p
    · obtain ⟨k,P,r,h⟩ := ih
      obtain ⟨l,Q,s,g⟩ := jh
      obtain ⟨R,t⟩ := packet_product h g
      exact ⟨max k l,R,by omega,t⟩
    · obtain ⟨k,P,r,h⟩ := ih
      obtain ⟨l,Q,s,g⟩ := jh
      obtain ⟨R,t⟩ := paired_max h g
      exact ⟨max k l,R,by omega,t⟩
  | insert _ _ ih jh =>
    obtain ⟨k,P,r,h⟩ := ih
    obtain ⟨l,Q,s,g⟩ := jh
    obtain ⟨R,t⟩ := packet_insert h g
    exact ⟨k+l+2,R,by omega,t⟩
  | pair _ ih =>
    obtain ⟨k,P,r,h⟩ := ih
    obtain ⟨Q,t⟩ := h.copies
    exact ⟨k,Q,by omega,t⟩
  | forget _ ih =>
    obtain ⟨k,P,r,h⟩ := ih
    exact ⟨k+1,P,r,h.full⟩
  | step _ ih =>
    obtain ⟨k,P,r,h⟩ := ih
    obtain ⟨Q,t⟩ := paired_step P h
    exact ⟨k+1,Q,by omega,t⟩

theorem packet (D : Derives p u a) : ∃ P : Packet (u-1) a, P.Full := by
  cases p
  · obtain ⟨k,P,r,h⟩ := D.sound
    subst u; exact ⟨P,h⟩
  · obtain ⟨k,P,r,h⟩ := D.sound
    subst u; exact ⟨P,h.full⟩

theorem double (D : Derives false u a) : Derives false u (2*a) := by
  have t := D.product seed
  rwa [Nat.mul_one,Nat.max_eq_left D.positive.1] at t

theorem any_length (a : Nat) (e : 0 < a) : Derives false a a := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    rcases (show a = 1 ∨ a = 2 ∨ 2 < a by omega) with rfl|rfl|ha
    · exact seed
    · exact seed.double.widen (by decide)
    · have D := ih (a-2) (by omega) (by omega)
      simpa only [show 1+(a-2)+1 = a by omega,show 2*1+(a-2) = a by omega]
        using seed.insert D

end Derives

#print axioms Derives.sound
end Skew
