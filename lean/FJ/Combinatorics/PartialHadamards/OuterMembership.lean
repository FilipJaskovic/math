import FJ.Combinatorics.PartialHadamards.OuterDual

/-!
# Membership in outer sums modulo the enlarged modulus

Multiplication by four converts code membership to scaled lattice
membership. Oddness makes the conversion reversible. In particular
there is no cancellation of `q*u` modulo the local modulus.
-/
namespace FJ.Combinatorics.PartialHadamards.OuterDesign.Valid

open FJ.Lattices.LongShadows

private theorem four_mem {m n : Nat} {C : ModCode m n} (hC : C.IsCode)
    (hn : n = 4*m) (hodd : m%2 = 1) (x : IntVec n) :
    C.L (smulInt 4 x) ↔ x ∈ C := by
  refine ⟨fun h => ?_, hC.four_mem_L hn⟩
  apply C.cancel_two hodd
  apply C.cancel_two hodd
  rw [show smulInt 2 (smulInt 2 x) = smulInt 4 x by funext i; simp only [smulInt]; omega]
  exact h.1

variable {p q u N : Nat} {D : OuterDesign q u N} {δ : IntVec (N*q)}
variable {B : Fin N → ModCode p (q+1)} (hB : D.Valid δ B)
include hB

theorem combine_mem_code_iff {f : Fin N → IntVec (q+1)} (hf : ∀ i, sumFinInt (f i) = 0) :
    D.combine δ f ∈ D.code δ B ↔ ∀ i, f i ∈ B i := by
  have h := hB.sizes
  have hs : ∀ i, sumFinInt (smulInt 4 (f i)) = 0 := by
    intro i; unfold smulInt; rw [sumFinInt_mul_left, hf, Int.mul_zero]
  rw [← four_mem hB.isCode h.global_width h.m_odd, ← D.combine_smul, hB.combine_mem_iff hs]
  apply forall_congr'
  intro i
  rw [ModCode.K_iff, four_mem (hB.localCode i) h.width h.p_odd, and_iff_left (hs i)]

theorem embed_mem_code_iff (i : Fin N) {f : IntVec (q+1)} (hf : sumFinInt f = 0) :
    D.embed δ i f ∈ D.code δ B ↔ f ∈ B i := by
  have h := hB.sizes
  have hs : sumFinInt (smulInt 4 f) = 0 := by
    unfold smulInt; rw [sumFinInt_mul_left, hf, Int.mul_zero]
  rw [← four_mem hB.isCode h.global_width h.m_odd, ← D.embed_smul, hB.embed_mem_iff i hs,
    ModCode.K_iff, four_mem (hB.localCode i) h.width h.p_odd, and_iff_left hs]

end FJ.Combinatorics.PartialHadamards.OuterDesign.Valid
