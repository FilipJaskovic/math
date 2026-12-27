import FJ.Combinatorics.PartialHadamards.ProductResidual

/-!
# The product criterion without a normalization hypothesis

A constant product on a nonempty even number of orthogonal signs forces
that number to be divisible by four. This is a certificate of maximality
among all signs, independent of a code and of the row orientations.
-/

namespace FJ.Combinatorics.PartialHadamards
open FJ.Lattices.LongShadows

variable {m n : Nat} {F : List (IntVec n)} {E : ModCode m n}

/-- No additional sign of this width can be orthogonal to every row. -/
def MaximalRows (F : List (IntVec n)) : Prop :=
  ∀ z, IsSign z → ¬ ∀ x ∈ F, dotI x z = 0

namespace RowProduct

private theorem prod_ones {α : Type} {v : List α} {w : α → Int}
    (h : ∀ y ∈ v, w y = 1) : (v.map w).prod = 1 := by
  induction v with
  | nil => rfl
  | cons y v ih =>
    rw [List.map_cons, List.prod_cons, h y (by simp), Int.one_mul]
    exact ih fun z hz => h z (by simp [hz])

private theorem exists_weights (hnd : F.Nodup) (hne : F ≠ [])
    {s : Int} (hs : s = 1 ∨ s = -1) :
    ∃ w : IntVec n → Int, (∀ x ∈ F, w x = 1 ∨ w x = -1) ∧ (F.map w).prod = s := by
  classical
  cases F with
  | nil => contradiction
  | cons x F =>
    let w := fun y => if y = x then s else 1
    refine ⟨w, fun y _ => by unfold w; split; exact hs; exact Or.inl rfl, ?_⟩
    have h : ∀ y ∈ F, w y = 1 := by
      intro y hy
      unfold w
      exact if_neg (fun he : y = x => (List.nodup_cons.mp hnd).1 (he ▸ hy))
    rw [List.map_cons, List.prod_cons, prod_ones h, Int.mul_one]
    exact if_pos rfl

/-- Choose the product of the row signs to handle either even class
of the number of rows modulo four. -/
theorem signed_sum (hs : ∀ x ∈ F, IsSign x) (hnd : F.Nodup)
    (hn : 0 < n) (hne : F ≠ []) (heven : 2 ∣ F.length) (hp : ConstantProduct F) :
    ∃ w : IntVec n → Int, (∀ x ∈ F, w x = 1 ∨ w x = -1) ∧
      ∃ a : IntVec n, smulInt 4 a = rowSum F w := by
  let i : Fin n := ⟨0, hn⟩
  let s : Int := if 4 ∣ F.length then 1 else -1
  have hs' : s = 1 ∨ s = -1 := by unfold s; split <;> simp
  have hmod : ((F.length : Int) - 1 + s) % 4 = 0 := by unfold s; split <;> omega
  obtain ⟨w, hw, hprod⟩ := exists_weights hnd hne (sign_mul hs' (sign hs i))
  refine ⟨w, hw, fun j => rowSum F w j / 4, ?_⟩
  funext j
  apply Int.mul_ediv_cancel'
  rw [Int.dvd_iff_emod_eq_zero, rowSum_mod_four hs hw j, hprod, hp j i,
    Int.mul_assoc, sign_sq (sign hs i), Int.mul_one]
  exact hmod

theorem constant_of_signed_sum (hs : ∀ x ∈ F, IsSign x)
    {w : IntVec n → Int} (hw : ∀ x ∈ F, w x = 1 ∨ w x = -1)
    {a : IntVec n} (ha : smulInt 4 a = rowSum F w) : ConstantProduct F := by
  have h : ∀ i, ((F.length : Int) - 1 + (F.map w).prod * rowProduct F i) % 4 = 0 := by
    intro i
    rw [← rowSum_mod_four hs hw, ← ha]
    unfold smulInt
    omega
  intro i j
  have hi := h i
  have hj := h j
  have hsign := sign hs
  have hprod := sign_weight_prod hw
  apply Int.eq_of_mul_eq_mul_left (show (F.map w).prod ≠ 0 by omega)
  have := sign_mul hprod (hsign i)
  have := sign_mul hprod (hsign j)
  omega

end RowProduct

namespace IsPartialHadamard

/-- A quarter of a signed row sum is an odd lift of squared length `tm/4`. -/
theorem product_witness (hF : IsPartialHadamard F) (hn : n = 4*m)
    (hodd : m%2=1) (hne : F ≠ []) (heven : 2 ∣ F.length) (hp : ConstantProduct F) :
    ∃ w : IntVec n → Int, (∀ x ∈ F, w x = 1 ∨ w x = -1) ∧
      ∃ a, smulInt 4 a = rowSum F w ∧ sumFinInt a % 2 = 1 ∧
        4 * dotI a a = (m : Int) * F.length := by
  obtain ⟨w, hw, a, ha⟩ :=
    RowProduct.signed_sum hF.sign (hF.nodup (by omega)) (by omega) hne heven hp
  refine ⟨w, hw, a, ha, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil F hne
    have hdot := hF.dot_rowSum (by omega) hx w
    rw [← ha, dotI_smul_right] at hdot
    rw [← (hF.sign x hx).dot_mod_two]
    rcases hw x hx with h | h <;> rw [h] at hdot <;> simp at hdot <;> omega
  · have hsq := hF.rowSum_sign_sq (by omega) hw
    rw [← ha, dotI_smul_left, dotI_smul_right, show (n : Int) = 4*m by omega,
      Int.mul_assoc] at hsq
    omega

/-- The excluded case `|F| = 2 mod 4` would give a half-integral square. -/
theorem four_dvd_length_of_product (hF : IsPartialHadamard F) (hn : n = 4*m)
    (hodd : m%2=1) (hne : F ≠ []) (heven : 2 ∣ F.length) (hp : ConstantProduct F) :
    4 ∣ F.length := by
  obtain ⟨_, _, a, _, _, hsq⟩ := hF.product_witness hn hodd hne heven hp
  have h : ((m : Int) * F.length) % 4 = 0 := by rw [← hsq]; omega
  rw [Int.mul_emod] at h
  rcases show (m : Int) % 4 = 1 ∨ (m : Int) % 4 = 3 by omega with he | he <;>
    rw [he] at h <;> omega

/-- The product criterion excludes even a sign outside any containing code. -/
theorem maximal_of_product (hF : IsPartialHadamard F) (hn : n = 4*m)
    (hodd : m%2=1) (hne : F ≠ []) (heven : 2 ∣ F.length) (hp : ConstantProduct F) :
    MaximalRows F := by
  obtain ⟨w, _, a, ha, hodd', _⟩ := hF.product_witness hn hodd hne heven hp
  intro z hz horth
  have hzero : dotI (rowSum F w) z = 0 := by
    rw [dotI_rowSum_left]
    exact sumListInt_map_zero F _ fun _ hx => by rw [horth _ hx, Int.mul_zero]
  rw [← ha, dotI_smul_left, dotI_comm] at hzero
  have := hz.dot_mod_two a
  omega

/-- Bessel equality for a prescribed nonempty family, with no restriction
on whether the code counts those signs as rows. -/
theorem length_add_deficit_eq_iff (hF : IsPartialHadamard F) (hn : n = 4*m)
    (hm : 3 ≤ m) (hodd : m%2=1) (hE : E.IsCode) (hmem : ∀ x ∈ F, x ∈ E)
    (hne : F ≠ []) :
    F.length + 8*E.d = n ↔ 4 ∣ F.length ∧ ConstantProduct F := by
  constructor
  · intro h
    obtain ⟨a, ha, hmu⟩ := (E.mu_spec hn hm hodd).1
    obtain ⟨w, hw, _, _, _, hpar, hz⟩ := hF.shortest_residual hn hm hodd hE hmem ha hmu
    rw [show (n : Int) - 8*E.d - F.length = 0 by omega, Int.mul_zero, dotI_std] at hz
    have hzero := ((IntLattice.stdLattice n).normI_eq_zero_iff _).mp hz
    have he : smulInt 4 a = rowSum F w := by
      funext i
      have hi := congrFun hzero i
      unfold rowResidual subInt zeroInt at hi
      omega
    have hp := RowProduct.constant_of_signed_sum hF.sign hw he
    exact ⟨hF.four_dvd_length_of_product hn hodd hne (by omega) hp, hp⟩
  · rintro ⟨hfour, hp⟩
    obtain ⟨w, _, a, ha, hap, hsq⟩ := hF.product_witness hn hodd hne (by omega) hp
    have hmem' : a ∈ E := E.cancel_four hodd (ha.symm ▸ rowSum_mem hmem w)
    have hmin := (E.mu_spec hn hm hodd).2 a ⟨hmem', hap⟩
    have hle : (m : Int) * ((n : Int) - 8*E.d) ≤ (m : Int) * F.length := by
      rw [← hE.scaled_mu_eq hn hm hodd, ← hsq]
      omega
    have := Int.le_of_mul_le_mul_left hle (by omega)
    have := hF.length_add_deficit_le hn hm hodd hE hmem
    omega

end IsPartialHadamard
end FJ.Combinatorics.PartialHadamards
