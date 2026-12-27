import FJ.Combinatorics.MaximalDeterminants.FullFrame

/-! A sign vector almost in the span of two orthogonal sign vectors
is close to one of their four signed copies. -/

namespace FJ.MaxDet

variable {α β : Type} {J : List β} {x y z : β → Rat} {a b n : Rat}

theorem sign_orient (a : Rat) : ∃ s : Rat, Sign s ∧ 0 ≤ s*a := by
  by_cases v : 0 ≤ a
  · exact ⟨1,.inl rfl,by grind⟩
  exact ⟨-1,.inr rfl,by grind⟩

theorem joint_dot (p : ∀ j ∈ J, Sign (x j)) (q : ∀ j ∈ J, Sign (y j))
    (r : ∀ j ∈ J, Sign (z j)) :
    dot J x z + dot J y z ≤ J.length + dot J x y := by
  have t (j : β) (hj : j ∈ J) : x j*z j + y j*z j ≤ 1 + x j*y j := by
    rcases p j hj with u|u <;> rcases q j hj with v|v <;> rcases r j hj with w|w <;> rw [u,v,w] <;> grind
  have f := total_mono t
  rw [total_add,total_add,total_const,Rat.mul_one] at f
  exact f

theorem near_two (p : 1024 ≤ n) (u : 0 ≤ a) (v : 0 ≤ b) (w : a+b ≤ n)
    (e : n*n-9*n ≤ a*a+b*b) : n-6 < a ∨ n-6 < b := by
  have t (x y : Rat) (xp : 0 ≤ x) (yp : 0 ≤ y) (l : y ≤ x) (f : x+y ≤ n)
      (g : n*n-9*n ≤ x*x+y*y) : n-6 < x := by
    have r := Rat.mul_le_mul_of_nonneg_left f xp
    have s := Rat.mul_le_mul_of_nonneg_right l yp
    have q : n-9 ≤ x := Rat.le_of_mul_le_mul_right (by grind) (by grind : 0 < n)
    have h := mul_mono yp yp (show y ≤ 9 by grind) (show y ≤ 9 by grind)
    apply Rat.not_le.mp
    intro b
    have := mul_mono xp xp b b
    grind
  by_cases l : b ≤ a
  · exact .inl (t a b u v l w e)
  exact .inr (t b a v u (by grind) (by grind) (by grind))

theorem Sign.square_mul (s : Sign a) (b : Rat) : a*b*(a*b) = b*b := by
  have := s.square; grind

theorem pair_near_sign (p : ∀ j ∈ J, Sign (x j)) (q : ∀ j ∈ J, Sign (y j))
    (r : ∀ j ∈ J, Sign (z j)) (e : dot J x y = 0)
    (l : (J.length : Rat) = n) (m : 1024 ≤ n)
    (w : n*n-9*n ≤ dot J x z * dot J x z + dot J y z * dot J y z) :
    (∃ s : Rat, Sign s ∧ n-6 < s*dot J x z) ∨ ∃ t : Rat, Sign t ∧ n-6 < t*dot J y z := by
  obtain ⟨s,u,h⟩ := sign_orient (dot J x z)
  obtain ⟨t,v,k⟩ := sign_orient (dot J y z)
  have f := joint_dot (J := J) (x := fun j => s*x j) (y := fun j => t*y j)
    (fun j hj => u.mul (p j hj)) (fun j hj => v.mul (q j hj)) r
  rw [l,dot_smul,dot_smul,dot_smul,dot_comm J x (fun j => t*y j),dot_smul,dot_comm J y x,e] at f
  have d := near_two m h k (by grind) (by rwa [u.square_mul,v.square_mul])
  exact d.imp (fun a => ⟨s,u,a⟩) (fun b => ⟨t,v,b⟩)

theorem close_exact (p : ∀ j ∈ J, Sign (x j)) (q : ∀ j ∈ J, Sign (z j))
    (d : prod J x ≠ prod J z) (v : (J.length : Rat)-6 < dot J x z) :
    dot J x z = (J.length : Rat)-2 := by
  obtain ⟨k,w⟩ := dot_parity p q
  have f : prod J x * prod J z = -1 := by
    have := prod_sign p; have := prod_sign q
    unfold Sign at *; grind
  rw [f] at w
  have u : dot J x z ≤ J.length := by
    have b := total_mono (l := J) (fun j hj => ((p j hj).mul (q j hj)).absLe.2)
    rw [total_const,Rat.mul_one] at b; exact b
  have a : -1 < k := Rat.intCast_lt_intCast.mp (by rw [Rat.intCast_neg,Rat.intCast_one]; grind)
  have b : k < 1 := Rat.intCast_lt_intCast.mp (by rw [Rat.intCast_one]; grind)
  rw [show k = 0 by omega,Rat.intCast_zero] at w
  grind

variable [DecidableEq β]

def changeSign (z : β → Rat) (j : β) (k : β) := if j = k then -z k else z k

theorem one_difference (p : ∀ j ∈ J, Sign (x j)) (q : ∀ j ∈ J, Sign (z j))
    (d : dot J x z = (J.length : Rat)-2) :
    ∃ j ∈ J, ∀ k ∈ J, changeSign z j k = x k := by
  let f := fun j => decide (x j = z j)
  have v := (List.filter_append_perm f J).length_eq
  rw [List.length_append] at v
  have s : (J.filter f).length+1 = J.length := by
    apply Rat.natCast_inj.mp
    rw [Rat.natCast_add,Rat.natCast_ofNat]
    have t : dot J x z = 2*((J.filter f).length : Rat)-J.length := sign_count p q
    grind
  have a : (J.filter (fun i => ! f i)).length = 1 := by omega
  obtain ⟨j,h⟩ := List.length_eq_one_iff.mp a
  have u (k : β) (hk : k ∈ J) : k = j ↔ x k ≠ z k := by
    have g : k ∈ J.filter (fun i => ! f i) ↔ x k ≠ z k := by simp [hk,f]
    simpa [h] using g
  refine ⟨j,(List.mem_filter.mp (show j ∈ J.filter (fun i => ! f i) by simp [h])).1,?_⟩
  intro k hk
  have t := u k hk
  have a := p k hk
  have b := q k hk
  unfold changeSign
  unfold Sign at a b
  split <;> grind

end FJ.MaxDet
