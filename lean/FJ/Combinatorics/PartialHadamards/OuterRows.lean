import FJ.Combinatorics.PartialHadamards.OuterMembership

/-!
# Signs in the orthogonal sum

A nonzero component of a unit already uses its full norm. Removing it
leaves a vector of norm zero. Thus every counted row is a single local
balanced row, and every such row gives a global row.
-/
namespace FJ.Combinatorics.PartialHadamards.OuterDesign.Valid

open FJ.Lattices.LongShadows

variable {p q u N : Nat} {D : OuterDesign q u N} {δ : IntVec (N*q)}
variable {B : Fin N → ModCode p (q+1)} (hB : D.Valid δ B)

private theorem norm_nonneg {n : Nat} (x : IntVec n) : 0 ≤ dotI x x := by
  rw [dotI_std]
  exact (IntLattice.stdLattice _).normI_nonneg x

private theorem norm_zero {n : Nat} {x : IntVec n} (hx : dotI x x = 0) : x = zeroInt n := by
  rw [dotI_std] at hx
  exact ((IntLattice.stdLattice _).normI_eq_zero_iff x).mp hx

include hB

theorem row_embed (i : Fin N) {f : IntVec (q+1)} (hf : (B i).K f) (hs : IsSign f) :
    IsRow (D.code δ B) (D.embed δ i f) := by
  have h := hB.sizes
  let M := hB.isCode.model h.global_width h.m_ge h.m_odd
  obtain ⟨v, hv⟩ := M.onto ((hB.embed_mem_iff i hf.2.1).mpr hf)
  rw [← hv, M.row_iff hB.isCode h.global_width h.m_ge h.m_odd, M.isUnit_iff h.n_pos, hv]
  exact (D.embed_sign hB.sign i hs).dot_self

theorem embed_row_iff (i : Fin N) {f : IntVec (q+1)} (hf : sumFinInt f = 0) :
    IsRow (D.code δ B) (D.embed δ i f) ↔ (B i).K f ∧ IsSign f := by
  refine ⟨fun hx => ?_, fun h => hB.row_embed i h.1 h.2⟩
  have h := hB.sizes
  have hk := (hB.embed_mem_iff i hf).mp hx.mem_L
  refine ⟨hk, ((hB.localCode i).K_unit_iff h.width h.p_ge h.p_odd hk).mp ?_⟩
  have he := hx.2.1.dot_self
  rw [D.dot_embed_self hB.sign i hf hf, h.size_int, Int.mul_comm ((q+1 : Nat) : Int)] at he
  exact Int.eq_of_mul_eq_mul_left (by have := h.b_pos; omega) he

private theorem single_component {f : Fin N → IntVec (q+1)}
    (hf : ∀ i, (B i).K (f i)) (hx : IsSign (D.combine δ f)) :
    ∃ i, D.embed δ i (f i) = D.combine δ f := by
  have h := hB.sizes
  have hp : ∃ i, f i ≠ zeroInt _ := by
    apply Classical.byContradiction
    intro hn
    have hz : D.combine δ f = zeroInt _ := by
      funext k
      apply sumFinInt_zero
      intro i
      have he : f i = zeroInt _ := Classical.byContradiction fun hi => hn ⟨i, hi⟩
      rw [he, D.embed_zero]
      rfl
    have hs := hx.dot_self
    rw [hz, dotI_zero_left] at hs
    have := h.n_pos
    omega
  obtain ⟨i, hi⟩ := hp
  have hl := (ModCode.K_iff.mp (hf i)).1
  have hd := (hB.localCode i).L_integral h.width h.p_ge h.p_odd hl hl
  have hn : 0 < dotI (f i) (f i) := by
    have := norm_nonneg (f i)
    have : dotI (f i) (f i) ≠ 0 := fun e => hi (norm_zero e)
    omega
  have hle : ((N*q : Nat) : Int) ≤ ((q*u : Nat) : Int) * dotI (f i) (f i) := by
    rw [h.size_int, Int.mul_comm ((q+1 : Nat) : Int)]
    exact Int.mul_le_mul_of_nonneg_left (Int.le_of_dvd hn hd) (by omega)
  let r := subInt (D.combine δ f) (D.embed δ i (f i))
  have hr : dotI r r = 0 := by
    have := norm_nonneg r
    have hs := (hf i).2.1
    have he := D.dot_combine_embed hB.sign i (fun j => (hf j).2.1) hs
    have hu := D.dot_embed_self hB.sign i hs hs
    unfold r at this ⊢
    rw [dotI_sub_left, dotI_sub_right, dotI_sub_right, hx.dot_self, he,
      dotI_comm (D.embed δ i (f i)) (D.combine δ f), he, hu] at this ⊢
    omega
  refine ⟨i, ?_⟩
  funext k
  have he : D.combine δ f k - D.embed δ i (f i) k = 0 := congrFun (norm_zero hr) k
  omega

/-- All global signs counted by the code, before choosing one orientation on each line. -/
theorem row_iff {x : IntVec (N*q)} :
    IsRow (D.code δ B) x ↔ ∃ i f, (B i).K f ∧ IsSign f ∧ D.embed δ i f = x := by
  constructor
  · intro hx
    have hm := hx.mem_L
    rw [hB.L_eq] at hm
    obtain ⟨f, hf, rfl⟩ := hm
    obtain ⟨i, hi⟩ := hB.single_component hf hx.2.1
    have hs := (hB.embed_row_iff i (hf i).2.1).mp (hi.symm ▸ hx)
    exact ⟨i, f i, hs.1, hs.2, hi⟩
  · rintro ⟨i, f, hf, hs, rfl⟩
    exact hB.row_embed i hf hs

end FJ.Combinatorics.PartialHadamards.OuterDesign.Valid
