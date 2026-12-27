import FJ.Combinatorics.PartialHadamards.PathsSyndrome

/-!
# Which cyclic subgroups give an endpoint?

Fix a self-dual E and let x have order d modulo E. At odd modulus there is a
self-dual F with E + F = E + ⟨x⟩ exactly when m divides d times the squared
norm of x. The endpoint, if it exists, is unique. To keep the all-ones vector
one also needs the coordinate sum of x to be zero modulo m.
-/

namespace FJ.Combinatorics.PartialHadamards.ModCode

open FJ.Lattices.LongShadows

variable {m n : Nat} {C E F G : ModCode m n} {x y : IntVec n}

/-- Orthogonality to C ∩ ⟨x⟩ is one equation, with coefficient the order of x mod C. -/
theorem mem_perp_inter_line (hm : 0 < m) :
    y ∈ (C.inter (line m x)).perp ↔ (m : Int) ∣ (C.order x : Int) * dotI y x := by
  constructor
  · intro h
    rw [← dotI_smul_right]
    exact h ⟨(C.order_spec hm x).multiple, (line m x).smul_mem _ (mem_line _ _)⟩
  · intro h z hz
    obtain ⟨a, ha⟩ := mem_add_line.mp ((full m n).perp.le_add_right _ hz.2)
    have haC : subInt z (smulInt a x) ∈ C := by
      apply C.mem_of_dvd
      intro i
      have hh := ha (y := unitInt i) trivial
      rwa [dotI_unit_right] at hh
    have hc := C.sub_mem hz.1 haC
    rw [show subInt z (subInt z (smulInt a x)) = smulInt a x by
      funext i; simp only [subInt]; omega] at hc
    obtain ⟨b, hb⟩ := ((C.order_spec hm x).iff a).mp hc
    have hd := ha (y := y) trivial
    rw [dotI_comm, dotI_sub_right, dotI_smul_right] at hd
    have he : (m : Int) ∣ a * dotI y x := by
      rw [hb, Int.mul_comm (C.order x : Int) b, Int.mul_assoc]
      exact Int.dvd_mul_of_dvd_right h
    have hh := Int.dvd_add hd he
    rwa [Int.sub_add_cancel] at hh

/-- Two lifts in the same coset have the same cyclic image. -/
theorem add_line_eq_of_sub (h : subInt x y ∈ E) :
    E.add (line m x) = E.add (line m y) := by
  have hn := E.neg_mem h
  rw [show negInt (subInt x y) = subInt y x by
    funext i; simp only [negInt, subInt]; omega] at hn
  apply add_line_eq_iff.mpr
  rw [mem_add_line, mem_add_line]
  exact ⟨⟨1, by rwa [show smulInt 1 y = y by funext i; simp [smulInt]]⟩,
    ⟨1, by rwa [show smulInt 1 x = x by funext i; simp [smulInt]]⟩⟩

/-- If a lift is isotropic, the order annihilates the norm of every lift. -/
theorem order_norm_of_isotropic_lift (hm : 0 < m) (hE : E.IsIsotropic)
    (hy : (m : Int) ∣ dotI y y) (he : subInt x y ∈ E) :
    (m : Int) ∣ (E.order x : Int) * dotI x x := by
  let d : Int := E.order x
  have hdx : smulInt d x ∈ E := (E.order_spec hm x).multiple
  have hdy : smulInt d y ∈ E := by
    have hh := E.sub_mem hdx (E.smul_mem d he)
    rwa [show subInt (smulInt d x) (smulInt d (subInt x y)) = smulInt d y by
      funext i; simp only [subInt, smulInt, Int.mul_sub]; omega] at hh
  have hx' := hE.orth hdx he
  have hy' := hE.orth hdy he
  rw [dotI_sub_right, dotI_smul_left, dotI_smul_left] at hx'
  rw [dotI_sub_right, dotI_smul_left, dotI_smul_left, dotI_comm y x] at hy'
  have hh := Int.dvd_add hx' (Int.dvd_add hy' (Int.dvd_mul_of_dvd_right (b := d) hy))
  rwa [Int.sub_add_cancel, Int.sub_add_cancel] at hh

/-- An isotropic lift exists precisely when the order annihilates the norm.
For sufficiency write x = e + z with e in E and z orthogonal to x, then add
(m−1)/2 copies of e. -/
theorem exists_isotropic_lift_iff (hodd : m%2 = 1) (hE : E.IsSelfDual) :
    (∃ y, subInt x y ∈ E ∧ (m : Int) ∣ dotI y y) ↔
      (m : Int) ∣ (E.order x : Int) * dotI x x := by
  have hm : 0 < m := by omega
  constructor
  · rintro ⟨y, he, hy⟩
    exact order_norm_of_isotropic_lift hm hE.isIsotropic hy he
  · intro h
    have hx : x ∈ (E.inter (line m x)).perp := (mem_perp_inter_line hm).mpr h
    rw [perp_inter _ _ hm, show E.perp = E from hE] at hx
    obtain ⟨e, he, z, hz, hez⟩ := hx
    have hz' : z = subInt x e := by
      rw [← hez]
      funext i; simp only [addInt, subInt]; omega
    have ho := mem_perp_line.mp hz
    rw [hz', dotI_sub_left] at ho
    let a : Int := (m / 2 : Nat)
    have ha : 1 + 2 * a = (m : Int) := by unfold a; omega
    refine ⟨addInt x (smulInt a e), ?_, ?_⟩
    · rw [show subInt x (addInt x (smulInt a e)) = negInt (smulInt a e) by
        funext i; simp only [addInt, subInt, negInt]; omega]
      exact E.neg_mem (E.smul_mem a he)
    · have h₁ := Int.dvd_sub (Int.dvd_mul_right (m : Int) (dotI x x))
        (Int.dvd_mul_of_dvd_right (b := 2*a) ho)
      have h₂ := Int.dvd_add h₁ (Int.dvd_mul_of_dvd_right (b := a*a) (hE.orth he he))
      rw [dotI_add_left, dotI_add_right, dotI_add_right, dotI_smul_right, dotI_smul_left,
        dotI_smul_left, dotI_smul_right, dotI_comm x e]
      rwa [show (m : Int) * dotI x x - 2*a * (dotI x x - dotI e x) + a*a * dotI e e =
        dotI x x + a * dotI e x + (a * dotI e x + a * (a * dotI e e)) by grind] at h₂

/-- A generator of a projected code can be represented inside the code. -/
theorem exists_generator (he : E.add F = E.add (line m x)) :
    ∃ y ∈ F, subInt x y ∈ E ∧ E.add F = E.add (line m y) := by
  have hx : x ∈ E.add F := by rw [he]; exact E.le_add_right _ (mem_line _ _)
  obtain ⟨e, he', y, hy, hv⟩ := hx
  have hs : subInt x y ∈ E := by
    rw [← hv, show subInt (addInt e y) y = e by funext i; simp only [addInt, subInt]; omega]
    exact he'
  exact ⟨y, hy, hs, he.trans (add_line_eq_of_sub hs)⟩

theorem index_of_cyclic_image (hm : 0 < m) (he : E.add F = E.add (line m x)) :
    F.index E = E.order x := by
  rw [← F.index_add E hm, add_comm, he, index_add_line _ hm]

/-- Every isotropic generator of a cyclic image produces its unique endpoint. -/
theorem eq_adjoin_of_image (hodd : m%2 = 1) (hE : E.IsIsotropic) (hF : F.IsSelfDual)
    (he : E.add F = E.add (line m x)) (hx : (m : Int) ∣ dotI x x) :
    F = E.adjoin x := by
  have hm : 0 < m := by omega
  obtain ⟨y, hy, hs, hy'⟩ := exists_generator he
  have hf : F = E.adjoin y :=
    (eq_extend_iff hm hE hF (line_le hy)).mpr (index_of_cyclic_image hm hy')
  exact hf.trans ((adjoin_eq_iff hodd hE (hF.orth hy hy) hx).mpr (add_line_eq_of_sub hs).symm)

theorem cyclic_unique (hodd : m%2 = 1) (hE : E.IsIsotropic)
    (hF : F.IsSelfDual) (hG : G.IsSelfDual)
    (hf : E.add F = E.add (line m x)) (hg : E.add G = E.add (line m x)) : F = G := by
  obtain ⟨y, hy, _, he⟩ := exists_generator hf
  have h : E.add G = E.add (line m y) := hg.trans (hf.symm.trans he)
  exact (eq_adjoin_of_image hodd hE hF he (hF.orth hy hy)).trans
    (eq_adjoin_of_image hodd hE hG h (hF.orth hy hy)).symm

theorem add_adjoin (E : ModCode m n) (x : IntVec n) :
    E.add (E.adjoin x) = E.add (line m x) := by
  rw [add_comm, adjoin, extend_add, add_comm]

/-- Classification without an all-ones constraint. -/
theorem cyclic_selfDual_iff (hodd : m%2 = 1) (hE : E.IsSelfDual) :
    (∃ F : ModCode m n, F.IsSelfDual ∧ E.add F = E.add (line m x)) ↔
      (m : Int) ∣ (E.order x : Int) * dotI x x := by
  rw [← exists_isotropic_lift_iff hodd hE]
  constructor
  · rintro ⟨F, hF, he⟩
    obtain ⟨y, hy, hs, _⟩ := exists_generator he
    exact ⟨y, hs, hF.orth hy hy⟩
  · rintro ⟨y, hs, hy⟩
    exact ⟨E.adjoin y, E.extend_selfDual (by omega) hE (line_isIsotropic hy),
      (E.add_adjoin y).trans (add_line_eq_of_sub hs).symm⟩

/-- Classification of cyclic images with the all-ones constraint. -/
theorem cyclic_code_iff (hodd : m%2 = 1) (hE : E.IsCode) :
    (∃ F : ModCode m n, F.IsCode ∧ E.add F = E.add (line m x)) ↔
      (m : Int) ∣ sumFinInt x ∧ (m : Int) ∣ (E.order x : Int) * dotI x x := by
  have hm : 0 < m := by omega
  constructor
  · rintro ⟨F, hF, he⟩
    obtain ⟨y, hy, hs, _⟩ := exists_generator he
    refine ⟨?_, order_norm_of_isotropic_lift hm hE.isIsotropic (hF.orth hy hy) hs⟩
    have hh := hE.orth hs hE.ones_mem
    rw [dotI_sub_left] at hh
    have ht := Int.dvd_add hh (hF.orth hy hF.ones_mem)
    rwa [Int.sub_add_cancel, dotI_ones_right] at ht
  · rintro ⟨h₁, h₂⟩
    obtain ⟨y, hs, hy⟩ := (exists_isotropic_lift_iff hodd hE.selfDual).mpr h₂
    have hh := hE.orth hs hE.ones_mem
    rw [dotI_sub_left, dotI_ones_right, dotI_ones_right] at hh
    have ht := Int.dvd_sub h₁ hh
    rw [Int.sub_sub_self] at ht
    exact ⟨E.adjoin y, adjoin_isCode hm hE hy ht,
      (E.add_adjoin y).trans (add_line_eq_of_sub hs).symm⟩

/-- At squarefree modulus the norm obstruction is automatic. It suffices that
the order be coprime to its complementary divisor. -/
theorem order_norm_of_coprime (hm : 0 < m) (hE : E.IsIsotropic)
    (hc : Nat.Coprime (E.order x) (m / E.order x)) :
    (m : Int) ∣ (E.order x : Int) * dotI x x := by
  have hd := E.order_pos hm x
  have he := Int.natCast_mul (E.order x) (m / E.order x)
  rw [Nat.mul_div_cancel' (E.order_dvd hm x)] at he
  have hdx := (E.order_spec hm x).multiple
  have h := hE.orth hdx hdx
  rw [he, dotI_smul_left, dotI_smul_right] at h
  have hp := Int.dvd_of_mul_dvd_mul_left (by omega) h
  rw [Int.ofNat_dvd_left, Int.natAbs_mul, Int.natAbs_natCast] at hp
  rw [he]
  exact Int.mul_dvd_mul_left _ (Int.ofNat_dvd_left.mpr (hc.symm.dvd_of_dvd_mul_left hp))

end FJ.Combinatorics.PartialHadamards.ModCode
