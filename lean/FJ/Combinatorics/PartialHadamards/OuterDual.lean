import FJ.Combinatorics.PartialHadamards.OuterComponents
import FJ.Combinatorics.PartialHadamards.SignsKernel

/-!
# Recognition of the outer sum

Integral pairings with the sum force each component to belong to its
local kernel. Reconstruction in the fixed ambient coordinates then proves
self-duality and identifies the lattice of the reduced code.
-/
namespace FJ.Combinatorics.PartialHadamards.OuterDesign

open FJ.Lattices.LongShadows

variable {p q u N : Nat} {D : OuterDesign q u N} {δ : IntVec (N*q)}
variable {B : Fin N → ModCode p (q+1)}

theorem sum_divisible {d : Int} {f : Fin N → Int} (h : ∀ i, d ∣ f i) :
    d ∣ sumFinInt f := by
  refine ⟨sumFinInt fun i => f i / d, ?_⟩
  rw [← sumFinInt_mul_left]
  exact sumFinInt_congr fun i => (Int.mul_ediv_cancel' (h i)).symm

namespace Valid

variable (hB : D.Valid δ B)
include hB

theorem integral {x y : IntVec (N*q)} (hx : D.image δ B x) (hy : D.image δ B y) :
    ((N*q : Nat) : Int) ∣ dotI x y := by
  obtain ⟨f, hf, rfl⟩ := hx
  obtain ⟨g, hg, rfl⟩ := hy
  have h := hB.sizes
  rw [D.dot_combine hB.sign (fun i => (hf i).2.1) (fun i => (hg i).2.1),
    h.size_int, Int.mul_comm ((q+1 : Nat) : Int),
    Int.mul_dvd_mul_iff_left (by have := h.b_pos; omega)]
  exact sum_divisible fun i => (hB.localCode i).L_integral h.width h.p_ge h.p_odd
    (ModCode.K_iff.mp (hf i)).1 (ModCode.K_iff.mp (hg i)).1

/-- An integral pairing on the entire image is equivalent to membership. -/
theorem dual (x : IntVec (N*q)) :
    D.image δ B x ↔ ∀ y, D.image δ B y → ((N*q : Nat) : Int) ∣ dotI x y := by
  refine ⟨fun hx _ hy => hB.integral hx hy, fun hx => ?_⟩
  have h := hB.sizes
  have hn : ((N*q : Nat) : Int) ≠ 0 := by have := h.n_pos; omega
  have hc : ∀ i, ∃ f, (B i).K f ∧ D.component δ x i = smulInt ((N*q : Nat) : Int) f := by
    intro i
    apply (hB.localCode i).K_dual h.width h.p_ge h.p_odd hn (D.component_sum δ x i)
    intro y hy
    rw [D.dot_component δ x i hy.2.1, Int.mul_comm ((N*q : Nat) : Int)]
    exact Int.mul_dvd_mul_left _ (hx _ (D.embed_mem δ hy))
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice hc
  refine ⟨f, fun i => (hf i).1, ?_⟩
  have he := D.combine_component h hB.sign x
  have hf' : D.component δ x = fun i => smulInt ((N*q : Nat) : Int) (f i) :=
    funext fun i => (hf i).2
  rw [hf', D.combine_smul] at he
  funext k
  exact Int.eq_of_mul_eq_mul_left hn (congrFun he k)

/-- Equations (direct) and (ortho). -/
theorem recognize : (D.code δ B).IsCode ∧ (D.code δ B).L = D.image δ B := by
  have h := hB.sizes
  apply PartialHadamards.recognize h.global_width h.m_ge h.m_odd hB.dual hB.ones
  rintro _ ⟨f, hf, rfl⟩
  exact D.combine_parity hB.sign (fun i => (hf i).2.2)

theorem isCode : (D.code δ B).IsCode := hB.recognize.1

theorem L_eq : (D.code δ B).L = D.image δ B := hB.recognize.2

theorem combine_mem_iff {f : Fin N → IntVec (q+1)} (hf : ∀ i, sumFinInt (f i) = 0) :
    (D.code δ B).L (D.combine δ f) ↔ ∀ i, (B i).K (f i) := by
  rw [hB.L_eq]
  exact D.combine_mem_lattice hB.sizes hB.sign (fun _ _ h => h.2.1) hf

theorem embed_mem_iff (i : Fin N) {f : IntVec (q+1)} (hf : sumFinInt f = 0) :
    (D.code δ B).L (D.embed δ i f) ↔ (B i).K f := by
  constructor
  · intro hm
    rw [← D.combine_single] at hm
    have hs : ∀ j : Fin N, sumFinInt (if j = i then f else zeroInt _) = 0 := by
      intro j
      split
      · exact hf
      · exact sumFinInt_zero _ (fun _ => rfl)
    simpa using (hB.combine_mem_iff hs).mp hm i
  · intro h
    rw [hB.L_eq]
    exact D.embed_mem δ h

end Valid
end FJ.Combinatorics.PartialHadamards.OuterDesign
