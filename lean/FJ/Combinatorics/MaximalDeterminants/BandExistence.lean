import FJ.Combinatorics.MaximalDeterminants.BandAttained

/-! Existence of the fourth value is exactly the complementary weighing pair problem. -/

namespace FJ.MaxDet.Band

variable {α β : Type} {I : List α} {J : List β} {H : Matrix α β}
  {v : Nat} {n x : Rat}

def HasPair (v : Nat) : Prop :=
  ∃ (α β : Type) (_ : DecidableEq α) (R : List α) (S : List β) (P T : Matrix α β),
    R.Nodup ∧ S.Nodup ∧ R.length = v/2 ∧ R.length = S.length ∧ Weighing R S P T (v/4)

def Attain (v : Nat) (x : Rat) := Occurs (List.finRange v) (List.finRange v) x

theorem attained_by_minor (h : Signs H I J) (i : I.length = v) (j : J.length = v)
    (e : ((v : Rat)⁻¹)^v * (minor H I J * minor H I J) = x*x) : Attain v x := by
  obtain ⟨f,u⟩ := enum_size i
  obtain ⟨g,w⟩ := enum_size j
  let A : Square v := fun i j => H (f i) (g j)
  have s : SignSquare A := fun _ hi _ hj =>
    h _ (u ▸ List.mem_map.mpr ⟨_,hi,rfl⟩) _ (w ▸ List.mem_map.mpr ⟨_,hj,rfl⟩)
  refine ⟨A,s,?_⟩
  rw [AtValue,normalized_det (List.nodup_finRange _) rfl,List.length_finRange,
    show minor A (List.finRange v) (List.finRange v) = minor H I J by
      exact (minor_map H f g _ _).symm.trans (by rw [u,w])]
  exact e

theorem value_formula (t : v%4 = 0) (p : 0 < v) :
    let n := (v : Rat)
    (n⁻¹)^v * (n*n-16)^(v/2) = matchingValue n (v/4)*matchingValue n (v/4) := by
  let n := (v : Rat)
  have z : 0 < n := Rat.natCast_pos.mpr p
  have y : (n⁻¹*n⁻¹)*(n*n-16) = 1-16/n^2 := by
    simp only [Rat.div_def,Rat.pow_succ,Rat.pow_zero,Rat.one_mul,Rat.inv_mul_rev]
    grind
  change (n⁻¹)^v * (n*n-16)^(v/2) = (1-16/n^2)^(v/4)*(1-16/n^2)^(v/4)
  rw [← pow_sum,show v/4+v/4 = v/2 by omega,← y,power_product,power_product,
    ← pow_sum,show v/2+v/2 = v by omega]

theorem fourth_value (t : v%4 = 0) (p : 1024 ≤ v) :
    Attain v (matchingValue v (v/4)) ↔ HasPair v := by
  constructor
  · rintro ⟨H,s,w⟩
    have g : Shape (List.finRange v) (List.finRange v) H v :=
      ⟨List.nodup_finRange _,List.nodup_finRange _,rfl,by simp,by simpa,
        by simpa using Rat.natCast_le_natCast.mpr p,s⟩
    obtain ⟨R,S,P,T,d,e,l,a,f,_⟩ := g.fourth_iff.mp (by simpa)
    exact ⟨_,_,inferInstance,R,S,P,T,d,e,by simpa using l,a,f⟩
  rintro ⟨α,β,c,R,S,P,T,d,e,l,a,f⟩
  letI := c
  apply attained_by_minor f.signs (by rw [length_tagged]; omega) (by rw [length_tagged]; omega)
  rw [f.det_sq d e a,show 16*((v : Rat)/4*(v/4)-1) = (v : Rat)*v-16 by grind,l]
  exact value_formula t (by omega)

theorem infinite_fourth (t : Nat) :
    let v := 4*2^t
    D2 v = (v : Rat)^v ∧ Attain v (matchingValue v (v/4)) := by
  let v := 4*2^t
  constructor
  · obtain ⟨α,k,J,B,l,d,h⟩ := Design.dyadic_core (t+2)
    letI := k
    have e := Design.extend_unique d
    have f := (Design.core_skew h).hadamard e
    have w : (Design.extend J).length = v := by
      rw [Design.length_extend,l,Nat.pow_add,Nat.mul_comm]
    have a := f.1.le_D2_of_size w w
    rw [f.2.det_sq e e rfl,w] at a
    exact Rat.le_antisymm (D2_hadamard v) a
  obtain ⟨α,k,I,H,l,_,s,_,a⟩ := dyadic_matching t
  apply attained_by_minor s l l
  have w : 0 < 2^t := Nat.pow_pos (by decide)
  have f : v%4 = 0 := by unfold v; omega
  have q : (v : Rat) = 4*((2^t : Nat) : Rat) := by rw [show v = 4*2^t from rfl,Rat.natCast_mul]; rfl
  change ((v : Rat)⁻¹)^v * (minor H I I * minor H I I) = matchingValue v (v/4)*matchingValue v (v/4)
  rw [← value_formula f (by unfold v; omega),a,show v/2 = 2*2^t by unfold v; omega,
    show 16*(((2^t : Nat) : Rat)*((2^t : Nat) : Rat)-1) = (v : Rat)*v-16 by rw [q]; grind]

end FJ.MaxDet.Band
