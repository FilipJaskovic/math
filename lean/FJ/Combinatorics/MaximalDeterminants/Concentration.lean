import FJ.Combinatorics.MaximalDeterminants.Cube
import FJ.Combinatorics.MaximalDeterminants.Reversal

/-! Lower tails under reversal. We compare the event and its antipodal image,
without replacing the unknown mean by an integer. -/

namespace FJ.MaxDet

variable {L : List Nat} {f : Bits → Nat} {q : Rat}

theorem inv_power_shift (p : 1 ≤ q) {a b k : Nat} (h : b ≤ a+k) :
    (q^a)⁻¹ ≤ q^k * (q^b)⁻¹ := by
  have t := pow_index p h
  have qp : 0 < q := by grind
  have ap := Rat.pow_pos (n := a) qp
  have bp := Rat.pow_pos (n := b) qp
  apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos ap bp)
  rw [← Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt ap),Rat.one_mul,
    show q^k * (q^b)⁻¹ * (q^a*q^b) = q^a*q^k*((q^b)⁻¹*q^b) by grind,
    Rat.inv_mul_cancel _ (Rat.ne_of_gt bp),Rat.mul_one,← pow_sum]
  exact t

theorem Oscillation.moment (h : Oscillation L f) (p : 1 ≤ q) :
    cube L.length (fun x => q^(f x)) * cube L.length (fun x => (q^(f x))⁻¹) ≤
    prod L (fun k => momentFactor (q^k)) := by
  have pos : 0 < q := by grind
  induction L generalizing f with
  | nil =>
    rw [List.length_nil,cube,cube,prod_nil,Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.pow_pos pos))]
    exact Rat.le_refl
  | cons k L ih =>
    rw [Oscillation] at h
    have a (b c : Bool) : cube L.length (fun x => q^(f (b::x))) ≤
        q^k * cube L.length (fun x => q^(f (c::x))) := by
      rw [← bits_scaled]
      apply cube_mono
      intro x hx
      rw [Rat.mul_comm,← pow_sum]
      exact pow_index p (h.1 b c x hx)
    have r (b c : Bool) : cube L.length (fun x => (q^(f (b::x)))⁻¹) ≤
        q^k * cube L.length (fun x => (q^(f (c::x)))⁻¹) := by
      rw [← bits_scaled]
      exact cube_mono fun x hx => inv_power_shift p (h.1 c b x hx)
    rw [List.length_cons,cube,cube,prod_cons]
    exact split_moment (Rat.pow_pos pos) (ih (h.2 false)) (ih (h.2 true))
      (a _ _) (a _ _) (r _ _) (r _ _)

def lowerTail (n : Nat) (f : Bits → Nat) (m : Nat) :=
  cube n (fun x => if f x ≤ m then 1 else 0)

theorem tail_positive (f : Bits → Nat) (m n : Nat) : 0 ≤ lowerTail n f m :=
  cube_nonneg fun _ _ => by split <;> decide

theorem Oscillation.tail (h : Oscillation L f) (p : 1 ≤ q) (m g : Nat)
    (s : ∀ x : Bits, x.length = L.length → 2*m+g ≤ f x + f (reverseSigns x)) :
    q^g * (lowerTail L.length f m * lowerTail L.length f m) ≤
    prod L (fun k => momentFactor (q^k)) := by
  let n := L.length
  let u := lowerTail n f m
  have p' : 0 < q := by grind
  have a : q^(m+g) * u ≤ cube n (fun x => q^(f x)) := by
    unfold u lowerTail
    rw [← bits_scaled,← cube_reversal n (fun x => q^(f x))]
    apply cube_mono
    intro x hx
    by_cases b : f x ≤ m
    · rw [if_pos b,Rat.mul_one]
      have := s x hx
      exact pow_index p (by omega)
    rw [if_neg b,Rat.mul_zero]
    exact Rat.pow_nonneg (Rat.le_of_lt p')
  have b : (q^m)⁻¹ * u ≤ cube n (fun x => (q^(f x))⁻¹) := by
    unfold u lowerTail
    rw [← bits_scaled]
    apply cube_mono
    intro x _
    by_cases r : f x ≤ m
    · rw [if_pos r,Rat.mul_one]
      simpa only [Rat.pow_zero,Rat.one_mul] using inv_power_shift p (k := 0) r
    rw [if_neg r,Rat.mul_zero]
    exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos p'))
  have u' := tail_positive f m n
  have c := mul_mono (Rat.mul_nonneg (Rat.pow_nonneg (Rat.le_of_lt p')) u')
    (Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos p'))) u') a b
  rw [pow_sum,show q^m*q^g*u*((q^m)⁻¹*u) = q^m*(q^m)⁻¹*(q^g*(u*u)) by grind,
    Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.pow_pos p')),Rat.one_mul] at c
  exact Rat.le_trans c (h.moment p)

theorem cube_tail {n : Nat}
    (unit : ∀ (u v : Bits) (a b : Bool), u.length+1+v.length = n →
      f (u ++ a::v) ≤ f (u ++ b::v) + 1)
    (p : 1 ≤ q) (m g : Nat)
    (s : ∀ x : Bits, x.length = n → 2*m+g ≤ f x + f (reverseSigns x)) :
    q^g * (lowerTail n f m * lowerTail n f m) ≤ (momentFactor q)^n := by
  have a : Oscillation (List.replicate n 1) f := by
    clear s
    induction n generalizing f with
    | zero => trivial
    | succ n ih =>
      rw [List.replicate_succ,Oscillation]
      refine ⟨fun a b x h => unit [] x a b (by simp at h; simp [h,Nat.add_comm]),?_⟩
      intro c
      apply ih
      intro u v a b r
      exact unit (c::u) v a b (by simp; omega)
  have t := a.tail p m g (by simpa using s)
  rw [prod_congr (l := List.replicate n 1) (g := fun _ => momentFactor q) (fun k hk => by
    have e : k = 1 := (List.mem_replicate.mp hk).2; rw [e,Rat.pow_one])] at t
  simpa only [List.length_replicate,prod_const] using t

end FJ.MaxDet
