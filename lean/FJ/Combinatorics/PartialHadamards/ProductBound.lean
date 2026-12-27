import FJ.Combinatorics.PartialHadamards.ProductCriterion
import FJ.Combinatorics.PartialHadamards.SignsRows

/-!
# The lower endpoint for a fixed code

The product criterion gives both directions of equality and excludes
any additional orthogonal sign at equality. One step short of equality,
the product itself supplies a missing sign inside the code.
-/

namespace FJ.Combinatorics.PartialHadamards
open FJ.Lattices.LongShadows

variable {m n : Nat} {E : ModCode m n} {F : List (IntVec n)}

/-- If an orthogonal family falls short of its code's Bessel bound by one,
its column products form another orthogonal sign in that same code. -/
theorem IsPartialHadamard.product_of_gap_one (hF : IsPartialHadamard F) (hn : n = 4*m)
    (hm : 3 ≤ m) (hodd : m%2=1) (hE : E.IsCode) (hmem : ∀ x ∈ F, x ∈ E)
    (hgap : F.length + 8*E.d + 1 = n) :
    rowProduct F ∈ E ∧ IsSign (rowProduct F) ∧ ∀ x ∈ F, dotI x (rowProduct F) = 0 := by
  obtain ⟨a, ha, hmu⟩ := (E.mu_spec hn hm hodd).1
  obtain ⟨w, hw, _, hz, ho, hpar, hsq⟩ := hF.shortest_residual hn hm hodd hE hmem ha hmu
  rw [show (n : Int) - 8*E.d - F.length = 1 by omega, Int.mul_one] at hsq
  have hs := isSign_of_odd_of_dot_self (fun i => (hpar i).trans (by omega)) hsq
  have hp := RowProduct.sign hF.sign
  have hc := RowProduct.sign_weight_prod hw
  have he : rowResidual F a w = smulInt (F.map w).prod (rowProduct F) := by
    funext i
    have hi := hs i
    have hj := RowProduct.sign_mul hc (hp i)
    have hmod := RowProduct.rowSum_mod_four hF.sign hw i
    unfold rowResidual subInt smulInt at hi ⊢
    omega
  rw [he] at hz ho
  refine ⟨?_, hp, ?_⟩
  · have h := E.smul_mem (F.map w).prod hz
    rwa [show smulInt (F.map w).prod (smulInt (F.map w).prod (rowProduct F)) = rowProduct F by
      funext i; simp only [smulInt, ← Int.mul_assoc, RowProduct.sign_sq hc, Int.one_mul]] at h
  · intro x hx
    have h := ho x hx
    rw [dotI_smul_right] at h
    exact (Int.mul_eq_zero.mp h).resolve_left (by omega)

namespace ModCode.IsCode

theorem partial_rows (hE : E.IsCode) (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2=1) :
    IsPartialHadamard (rows E) := by
  refine ⟨fun _ hx => (mem_rows.mp hx).1.2.1, ?_⟩
  exact List.Pairwise.imp_of_mem (fun hx hy hne => hE.rows_orth hn hm hodd hx hy hne)
    (rows_nodup E)

private theorem all_mem (E : ModCode m n) : ∀ x ∈ rows E, x ∈ E :=
  fun _ hx => (mem_rows.mp hx).1.1

/-- The lower row bound requires no theta-series theorem. -/
theorem lower_row_bound (hE : E.IsCode) (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2=1) :
    8*E.d ≤ E.r := by
  have h := (hE.partial_rows hn hm hodd).length_add_deficit_le hn hm hodd hE (all_mem E)
  unfold ModCode.r ModCode.t
  omega

/-- First assertion of Theorem A, including the divisibility condition. -/
theorem lower_row_eq_iff (hE : E.IsCode) (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2=1) :
    E.r = 8*E.d ↔ 4 ∣ E.t ∧ ConstantProduct (rows E) := by
  have he := (hE.partial_rows hn hm hodd).length_add_deficit_eq_iff hn hm hodd hE (all_mem E)
    (List.ne_nil_of_mem hE.ones_mem_rows)
  change E.r = 8*E.d ↔ 4 ∣ (rows E).length ∧ _
  rw [← he]
  have h := hE.t_add_r hn hm hodd
  unfold ModCode.t at h
  omega

theorem maximal_of_lower_row_eq (hE : E.IsCode) (hn : n = 4*m)
    (hm : 3 ≤ m) (hodd : m%2=1) (he : E.r = 8*E.d) : MaximalRows (rows E) := by
  obtain ⟨ht, hp⟩ := (hE.lower_row_eq_iff hn hm hodd).mp he
  unfold ModCode.t at ht
  exact (hE.partial_rows hn hm hodd).maximal_of_product hn hodd
    (List.ne_nil_of_mem hE.ones_mem_rows) (by omega) hp

/-- The lower bound cannot be missed by exactly one row. -/
theorem ne_lower_add_one (hE : E.IsCode) (hn : n = 4*m)
    (hm : 3 ≤ m) (hodd : m%2=1) : E.r ≠ 8*E.d + 1 := by
  intro h
  have ht := hE.t_add_r hn hm hodd
  unfold ModCode.t at ht
  obtain ⟨hp, hs, ho⟩ := (hE.partial_rows hn hm hodd).product_of_gap_one hn hm hodd hE
    (all_mem E) (by omega)
  have hr : IsRow E (rowProduct (rows E)) :=
    ⟨hp, hs, Or.inl ((dotI_ones_left _).symm.trans (ho _ hE.ones_mem_rows))⟩
  rcases hr.mem_rows_or_neg with hz | hz
  · have := ho _ hz
    rw [hs.dot_self] at this
    omega
  · have := ho _ hz
    rw [dotI_neg_left, hs.dot_self] at this
    omega

end ModCode.IsCode
end FJ.Combinatorics.PartialHadamards
