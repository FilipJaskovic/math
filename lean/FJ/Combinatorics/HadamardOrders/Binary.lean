import FJ.Combinatorics.HadamardOrders.Complement
import FJ.Combinatorics.HadamardOrders.Doubling

namespace Skew

/-- Number of ones in the base-two expansion, read from the low bit. -/
def popcount (h : Nat) : Nat :=
  if h = 0 then 0 else popcount (h/2) + h%2
termination_by h
decreasing_by omega

theorem pop_step (h : Nat) : popcount h = popcount (h/2) + h%2 := by
  by_cases e : h = 0
  · subst h; simp
  · rw [popcount,if_neg e]

namespace Words
variable {v n q : Nat}

def Covered (v n q : Nat) :=
  ∃ (α : Type) (_ : Index α) (_ : DecidableEq α) (S : Words v n q α), S.Balanced

theorem empty (v : Nat) : Covered v 0 0 := by
  refine ⟨_,_,_,start v,?_,?_⟩
  · change Square (0 : Mat (Fin v)) _
    unfold Square; ext; simp
  · change Square (1 : Mat (Fin v)) _
    simpa using (sq_one (α:=Fin v))

theorem Covered.unit (c : Covered v n q) (e : 2*(q+1) < v) : Covered v (n+1) (q+1) := by
  obtain ⟨α,ix,de,S,s⟩ := c
  have g : q+1 < v := by omega
  have t := oneRun g
  exact ⟨_,_,_,S.step t e,S.single s t e (by rw [shift_tr,shift_norm])⟩

theorem Covered.dyadic (c : Covered v n q) (j : Nat) (e : 2*(q+2^(j+1)) < v) :
    Covered v (n+2) (q+2^(j+1)) := by
  obtain ⟨α,ix,de,S,s⟩ := c
  obtain ⟨U,V,r,t,p⟩ := halves j q (v:=v) (by omega)
  rw [Int.pow_succ'] at p
  rw [Nat.pow_succ,show q+2^j*2 = q+2^j+2^j by omega] at e ⊢
  exact ⟨_,_,_,_,S.pair s r t e p⟩

theorem even (m j : Nat) (e : 2*(m*2^(j+1)) < v) :
    Covered v (2*popcount m) (m*2^(j+1)) := by
  induction m using Nat.strongRecOn generalizing j with
  | ind m ih =>
    by_cases z : m = 0
    · subst m
      rw [popcount,if_pos rfl,Nat.mul_zero,Nat.zero_mul]
      exact empty _
    have f : m*2^(j+1) = m/2 * 2^(j+1+1) + m%2 * 2^(j+1) := by
      conv => lhs; lhs; rw [← Nat.div_add_mod m 2]
      rw [Nat.add_mul,Nat.pow_succ _ (j+1)]
      grind
    rw [f] at e
    have d := ih (m/2) (by omega) (j+1) (by omega)
    rw [f,pop_step m]
    rcases (show m%2 = 0 ∨ m%2 = 1 by omega) with a|a
    · simpa only [a,Nat.add_zero,Nat.zero_mul] using d
    · rw [a,Nat.one_mul,Nat.mul_add,Nat.mul_one]
      rw [a,Nat.one_mul] at e
      exact d.dyadic j e

theorem binary (h : Nat) (e : 2*h < v) :
    Covered v (2*popcount h - h%2) h := by
  have s := even (h/2) 0 (v:=v) (by simp; omega)
  rw [pop_step h]
  rcases (show h%2 = 0 ∨ h%2 = 1 by omega) with a|a
  · rw [a,Nat.add_zero,Nat.sub_zero]
    rwa [show h/2 * 2^(0+1) = h by simp; omega] at s
  · have d : h/2 * 2^(0+1) + 1 = h := by simp; omega
    have c := s.unit (by rw [d]; exact e)
    rw [d] at c
    rw [a,show 2*(popcount (h/2)+1)-1 = 2*popcount (h/2)+1 by omega]
    exact c

end Words

/-- The binary upper bound, including h=0 and every larger exponent. -/
theorem binary_bound (h t : Nat) (e : 8*popcount h - 4*(h%2) ≤ t) :
    Amicable (2^t*(2*h+1)) := by
  obtain ⟨α,ix,de,S,s⟩ := Words.binary h (v:=2*h+1) (by omega)
  apply Amicable.raise (s:=4*(2*popcount h-h%2)) _ (by omega)
  rw [Nat.pow_mul]
  exact S.extract_pair s rfl

#print axioms binary_bound
end Skew
