import FJ.Combinatorics.MaximalDeterminants.HadamardSum

/-! Matching line residues on the two sides at the same time. -/

namespace FJ.MaxDet

variable {α β : Type}

theorem Sign.even_pow {x : Rat} (h : Sign x) {n : Nat} (o : n%2 = 0) : x^n = 1 := by
  have e (k : Nat) : x ^ (2*k) = 1 := by
    induction k with
    | zero => simp [Rat.pow_zero]
    | succ k ih =>
      rw [show 2*(k+1) = 2*k+1+1 by omega,Rat.pow_succ,Rat.pow_succ,ih,Rat.one_mul,h.square]
  rw [show n = 2*(n/2) by omega]
  exact e _

theorem single_product [DecidableEq α] {I : List α} (d : I.Nodup)
    {i : α} (hi : i ∈ I) {a : Rat} (s : Sign a) :
    ∃ r : α → Rat, (∀ j ∈ I, Sign (r j)) ∧ prod I r = a := by
  let r := fun j => if i = j then a else 1
  refine ⟨r,fun _ _ => by unfold r; split; exact s; exact .inl rfl,?_⟩
  have z : ∀ j ∈ I.erase i, r j = 1 :=
    fun _ hj => if_neg (Ne.symm (d.mem_erase_iff.mp hj).1)
  have o : prod (I.erase i) (fun _ => 1) = 1 := prod_const _ _ |>.trans
    (by generalize (I.erase i).length = n; induction n <;> simp [Rat.pow_succ, *])
  rw [prod_perm (List.perm_cons_erase hi),prod_cons,prod_congr z,o,Rat.mul_one]
  exact if_pos rfl

def Uniform (I : List α) (J : List β) (W : Matrix α β) :=
  ∀ i ∈ I, ∀ k ∈ I, rowSign J W i = rowSign J W k

theorem same_product {I : List α} {x y : α → Rat} (m : I.length%4 = 0)
    (h : ∀ i ∈ I, Sign (x i)) (g : ∀ i ∈ I, Sign (y i)) (e : dot I x y = 0) :
    prod I x = prod I y := by
  obtain ⟨z,t⟩ := dot_parity h g
  have a := prod_sign h
  have b := prod_sign g
  let q := I.length/4
  have f : (I.length : Rat) = 4*((q : Int) : Rat) := by
    rw [Rat.intCast_natCast,← Rat.natCast_ofNat (a := 4),← Rat.natCast_mul]
    apply congrArg (fun n : Nat => (n : Rat)); change I.length = 4*(I.length/4); omega
  by_cases r : prod I x = prod I y
  · exact r
  have v : prod I x * prod I y = -1 := by unfold Sign at a b; grind
  rw [v,f,e] at t
  have u : (4 : Int)*(q+z) = 2 := by
    apply Rat.intCast_inj.mp
    rw [Rat.intCast_mul,Rat.intCast_add]
    simp only [Rat.intCast_ofNat]; grind
  omega

variable [DecidableEq α] {I : List α} {J : List β} {A W : Matrix α β}

theorem Hadamard.uniform (h : Hadamard I J A) (m : J.length%4 = 0) : Uniform I J A := by
  intro i hi k hk
  by_cases t : i = k
  · rw [t]
  have z := h.2 i hi k hk
  rw [δ_zero t,Rat.mul_zero] at z
  exact same_product m (h.1 i hi) (h.1 k hk) z

theorem Hadamard.align [DecidableEq β] (h : Hadamard I J A) (d : I.Nodup) (e : J.Nodup)
    (p : 0 < I.length) (l : I.length = J.length) (m : J.length%4 = 0)
    (s : Signs W I J) (u : Uniform I J W) (v : Uniform J I (transpose W)) :
    ∃ B, Hadamard I J B ∧ (∀ i ∈ I, rowSign J B i = rowSign J W i) ∧
       ∀ j ∈ J, rowSign I (transpose B) j = rowSign I (transpose W) j := by
  have q : 0 < J.length := by omega
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil I (by intro t; simp [t] at p)
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil J (by intro t; simp [t] at q)
  have x := h.uniform m
  have y := (h.transposed d e l q).uniform (by omega)
  obtain ⟨a,ha,ra⟩ := single_product d hi
    ((s.transposed.row hj).mul (h.1.transposed.row hj))
  obtain ⟨b,hb,rb⟩ := single_product e hj ((s.row hi).mul (h.1.row hi))
  refine ⟨_,h.signing ha hb,?_,?_⟩
  · intro k hk
    have r := (h.1.row hi).square
    rw [u k hk i hi]
    change prod J (fun j => a k*b j*A k j) = _
    rw [prod_times J (fun j => a k*b j) (A k),prod_times J (fun _ => a k) b,prod_const,
      (ha k hk).even_pow (by omega),rb]
    change 1 * _ * rowSign J A k = _
    rw [x k hk i hi]; grind
  · intro k hk
    have r := (h.1.transposed.row hj).square
    rw [v k hk j hj]
    change prod I (fun i => a i*b k*A i k) = _
    rw [prod_times I (fun i => a i*b k) (fun i => A i k),prod_times I a (fun _ => b k),prod_const,
      (hb k hk).even_pow (by omega),ra]
    change _ * 1 * rowSign I (transpose A) k = _
    rw [y k hk j hj]; grind

end FJ.MaxDet
