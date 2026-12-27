import FJ.Lattices.LongShadows.AxisChoice
import FJ.Lattices.LongShadows.CyclesChain

/-!
# Section 8. The group along a path

Every abstract label path beginning at the leading list can be realized by
actual winning projections. Balanced pivots can be prescribed independently.
For a terminal path the deficit account determines the number of singleton
steps, and the final character is defined on the whole group.
-/
namespace FJ.Lattices.LongShadows.IntLattice

variable {m : Nat} {H J : IntVec m → Prop} {I B : List (Fin m)}

namespace Axis.State

/-- Summing the changes in the deficit counts exactly the singleton steps
in excess of the number of positions removed. -/
theorem walk (R : State H) (hC : TwoPartBound) (hE : EligiblePivot)
    (p : LabelPath H J I B) (f : Fin m → Bool) :
    ∃ S : State J, S.loss = R.loss ∧
      2 * S.deficit + R.r + I.length = 2 * R.deficit + S.r ∧
      (∀ x, H x → S.sign x = R.sign x) ∧
      (∀ i ∈ I, S.sign (unitInt i) = -1) ∧
      (∀ i ∈ B, S.sign (unitInt i) = if f i then -1 else 1) := by
  induction p with
  | start => exact ⟨R, rfl, rfl, fun _ _ => rfl, by simp, by simp⟩
  | @single J I B i p hi hd hone ih =>
    obtain ⟨U, hu, hc, hr, hs, hb⟩ := ih
    obtain ⟨S, h⟩ := U.single hC hE hi hd hone
    refine ⟨S, h.loss.trans hu, ?_, fun x hx => (h.extend (p.contains hx)).trans (hr x hx),
      ?_, fun j hj => (h.extend (p.pivot R.A.subgroup (.inr hj))).trans (hb j hj)⟩
    · have := h.progress
      rw [List.length_cons]
      omega
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hm
      · exact h.value
      · exact (h.extend (p.pivot R.A.subgroup (.inl hm))).trans (hs j hm)
  | @balanced J I B i p hi hd hmany ih =>
    obtain ⟨U, hu, hc, hr, hs, hb⟩ := ih
    obtain ⟨S, h⟩ := U.balanced hC hE hi hd hmany (f i)
    refine ⟨S, h.loss.trans hu, ?_, fun x hx => (h.extend (p.contains hx)).trans (hr x hx),
      fun j hj => (h.extend (p.pivot R.A.subgroup (.inl hj))).trans (hs j hj), ?_⟩
    · have := h.progress
      omega
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hm
      · exact h.value
      · exact (h.extend (p.pivot R.A.subgroup (.inr hm))).trans (hb j hm)

theorem signs (R : State H) (hC : TwoPartBound) (hE : EligiblePivot)
    (hpos : ∀ x, R.sign x = 1) (p : LabelPath H J I B)
    (hf : ∀ i, J (unitInt i)) (f : Fin m → Bool) :
    ∃ χ : IntVec m → Bool, LabelSign H χ ∧
      (∀ i ∈ I, χ (unitInt i) = true) ∧ (∀ i ∈ B, χ (unitInt i) = f i) := by
  obtain ⟨S, _, _, hr, hs, hb⟩ := R.walk hC hE p f
  have full := p.full R.A.subgroup hf
  refine ⟨fun x => decide (S.sign x = -1), ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x y
    unfold sign
    rw [S.A.sign_add S.ξ (full x) (full y)]
    rcases S.A.pm S.ξ x with hx | hx <;>
      rcases S.A.pm S.ξ y with hy | hy <;> rw [hx, hy] <;> decide
  · intro x hx
    rw [hr x hx, hpos]
    rfl
  · intro i hi
    exact decide_eq_true (hs i hi)
  · intro i hi
    change decide (S.sign (unitInt i) = -1) = f i
    rw [hb i hi]
    cases f i <;> rfl

theorem count (R : State H) (hC : TwoPartBound) (hE : EligiblePivot)
    (hT : TerminalBalance) (p : LabelPath H J I B) (hf : ∀ i, J (unitInt i)) :
    2 * R.loss + R.r + I.length = 2 * R.deficit := by
  obtain ⟨S, hsl, hc, _⟩ := R.walk hC hE p (fun _ => false)
  have he := S.tracks.empty_iff.mpr hf
  have hs : S.deficit = S.loss := (hT S.T S.ξ he S.balance).1
  rw [hs, hsl, he, Nat.add_zero] at hc
  exact hc

end Axis.State

namespace LeadingList

/-- Realizability, distinctness of the doubled labels, and the restrictions
on every possible path of the original leading list. -/
theorem labelPaths_of {n : Nat} {L : IntLattice n} {a b w : IntVec n}
    (T : L.LeadingList a b w m) (hC : TwoPartBound) (hE : EligiblePivot)
    (hT : TerminalBalance) (hno : L.NoUnitPart w)
    (hA : L.loss a = L.loss w) (hB : L.loss b = L.loss w)
    {k : Nat} (hr : L.loss w = 2 * k) (hm : m = 3 * k) :
    LabelPaths T.H k := by
  have ho := T.orthonormal_of hC hE hno hA hB hr hm
  let R := Axis.State.initial T hno ho hB hr hm
  have hpos : ∀ x, R.sign x = 1 := AxisMap.sign_trivial T ho
  refine ⟨T.H_subgroup, T.H_not_unit hno, ?_, ?_, ?_, R.signs hC hE hpos⟩
  · intro i j hd hj
    exact R.distinct hC hE (T.H_not_unit hno i) hd hpos j hj
  · intro J I B p hf
    obtain ⟨S, _⟩ := R.walk hC hE p (fun _ => false)
    obtain ⟨i, hi, hd, _⟩ := S.next hE hf
    exact ⟨i, hi, hd⟩
  · intro J I B p hf
    have hc := R.count hC hE hT p hf
    change 2 * L.loss w + m + I.length = 2 * L.twistedDeficit (SignChar.trivial n) w at hc
    rw [T.initial_deficit hr] at hc
    omega

end LeadingList
end FJ.Lattices.LongShadows.IntLattice
