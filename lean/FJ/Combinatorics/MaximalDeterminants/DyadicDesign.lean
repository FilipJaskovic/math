import FJ.Combinatorics.MaximalDeterminants.DeletionCriterion
import FJ.Combinatorics.MaximalDeterminants.AffineBorder

/-! Regular Barba matrices from a skew core, in particular at all dyadic
parameters. This also supplies simultaneous deletions of exactly the admissible sizes. -/

namespace FJ.MaxDet

variable {α β : Type}

theorem enum_size {I : List α} {n : Nat} (h : I.length = n) :
    ∃ f : Fin n → α, (List.finRange n).map f = I := by
  subst n
  exact ⟨I.get,enumerate I⟩

theorem Signs.le_D2_of_size {I : List α} {J : List β} {A : Matrix α β} {n : Nat}
    (h : Signs A I J) (i : I.length = n) (j : J.length = n) :
    minor A I J * minor A I J ≤ D2 n := by
  obtain ⟨f,u⟩ := enum_size i
  obtain ⟨g,v⟩ := enum_size j
  let W : Square n := fun i j => A (f i) (g j)
  have p : SignSquare W := fun x hx y hy => h _ (u ▸ List.mem_map.mpr ⟨x,hx,rfl⟩)
    _ (v ▸ List.mem_map.mpr ⟨y,hy,rfl⟩)
  rw [← u,← v,minor_map]
  exact le_D2 p

namespace Design

theorem dyadic_core (t : Nat) :
    ∃ (α : Type) (_ : DecidableEq α) (I : List α) (B : Matrix α α),
      I.length + 1 = 2^t ∧ I.Nodup ∧ SkewCore I B := by
  induction t with
  | zero =>
    exact ⟨Unit,inferInstance,[],fun _ _ => 0,rfl,by simp,
      ⟨by simp,by simp,by simp,by simp⟩⟩
  | succ t ih =>
    obtain ⟨α,d,I,B,l,u,h⟩ := ih
    letI := d
    refine ⟨_,inferInstance,doubled I,doubleCore B,?_,double_unique u,doubled_skew h u⟩
    rw [double_size,Nat.pow_succ]; omega

theorem exact_at_core [DecidableEq α] {I : List α} {B : Matrix α α}
    (h : SkewCore I B) (d : I.Nodup) (p : 0 < I.length) :
    let a := 2*(I.length : Rat)*(I.length+1)
    let v := order I.length
    D2 v = a^v*(1+(v : Rat)/a) := by
  refine Rat.le_antisymm ?_ ?_
  · let q := I.length
    let v := order q
    have e : v = 2*(q*(q+1))+1 := by unfold v order; rw [Nat.mul_assoc]
    have w : 0 < q := p
    have b : q*(q+1)%2 = 0 := by rw [Nat.mul_mod]; rcases (show q%2 = 0 ∨ (q+1)%2 = 0 by omega) with z|z <;> simp [z]
    have f : v = 4*(v/4)+1 := by rw [e]; omega
    have g : 4 ≤ v := by
      have z : 1 ≤ q*q := Nat.mul_le_mul w w
      rw [e,Nat.mul_succ]; omega
    have t := D2_upper g
    rw [show v%4 = 1 by omega,correction,if_neg (by decide),if_pos rfl,ratio] at t
    have u := size_cast f
    rw [Rat.natCast_ofNat] at u
    have r : base (v/4) = 2*(I.length : Rat)*(I.length+1) := by
      rw [show v = 2*(I.length*(I.length+1))+1 from e,
        Rat.natCast_add,Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_add,
        Rat.natCast_ofNat,Rat.natCast_ofNat] at u
      unfold v q; grind
    rw [← u,r] at t
    exact t
  rw [← design_det h d p]
  exact (signs h).le_D2_of_size (row_count I) (col_count I)

theorem exact_dyadic (t : Nat) (p : 1 ≤ t) :
    let q := 2^t-1
    let v := order q
    let a := 2*(q : Rat)*(q+1)
    D2 v = a^v*(1+(v : Rat)/a) := by
  obtain ⟨α,k,I,B,l,d,h⟩ := dyadic_core t
  letI := k
  have g : 2 ≤ 2^t := Nat.pow_le_pow_right (show 0 < 2 by decide) p
  dsimp only
  rw [← l,Nat.add_sub_cancel]
  exact exact_at_core h d (by omega)

end Design
end FJ.MaxDet
