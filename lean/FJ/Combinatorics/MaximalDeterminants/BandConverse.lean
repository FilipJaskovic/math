import FJ.Combinatorics.MaximalDeterminants.SwitchBounds
import FJ.Combinatorics.MaximalDeterminants.SingletonRepair

/-! Converse to the two-change classification at the sharp energy threshold. -/

namespace FJ.MaxDet.Band

variable {α β : Type} [DecidableEq α] [DecidableEq β] {I : List α} {J : List β}
  {H R : Matrix α β} {n : Rat}

theorem WithinTwo.witness (w : WithinTwo I J H) (g : Shape I J H n) :
    ∃ R, Hadamard I J R ∧ (switches I J R H).length ≤ 2 := by
  cases w with
  | exactH h =>
    refine ⟨H,h,?_⟩
    have t : switches I J H H = [] := List.eq_nil_iff_forall_not_mem.mpr fun p hp => (mem_switches.mp hp).2.2 rfl
    simp [t]
  | one hi hj h =>
    refine ⟨_,h,?_⟩
    rename_i i j
    have sub : switches I J (flip H i j) H ⊆ [(i,j)] := by
      intro p hp; have e := (mem_switches.mp hp).2.2
      rw [flip_at] at e; simp; grind
    exact Nat.le_trans (subset_length sub ((pairs_nodup g.rows g.cols).filter _)) (by simp)
  | two hi hk hj hl ne h =>
    rename_i i k j l
    refine ⟨_,h,?_⟩
    have sub : switches I J (flip (flip H i j) k l) H ⊆ [(i,j),(k,l)] := by
      intro p hp; have e := (mem_switches.mp hp).2.2
      rw [flip_at,flip_at] at e; simp; grind
    exact subset_length sub ((pairs_nodup g.rows g.cols).filter _)

theorem Shape.near (g : Shape I J H n) (h : Hadamard I J R)
    (t : (switches I J R H).length ≤ 2) : Q I J H n ≤ 16*n := by
  let k := (switches I J R H).length
  have b : (k : Rat) ≤ 2 := by simpa using Rat.natCast_le_natCast.mpr t
  have s : 0 ≤ (k : Rat) := Rat.natCast_nonneg
  have v := Rat.mul_le_mul_of_nonneg_right b s
  have f := Rat.mul_le_mul_of_nonneg_right b (Rat.le_of_lt g.pos)
  have a := (switch_bounds g.rows g.cols g.equal g.width_pos h g.signs).2
  rw [g.size] at a
  change Q I J H n ≤ 8*(k : Rat)*(n+k-2) at a
  grind

omit [DecidableEq β] in
theorem Tight.error (g : Tight I J H n) : Q I J H n = 16*n := by
  rw [quarter_energy,g.tight]

theorem Shape.low_error (g : Shape I J H n) :
    Q I J H n ≤ 16*n ↔ WithinTwo I J H ∨ Tight I J H n := by
  constructor
  · intro t; exact g.classify (.inr (by grind))
  rintro (w|v)
  · obtain ⟨_,h,t⟩ := w.witness g; exact g.near h t
  rw [v.error]; exact Rat.le_refl

end FJ.MaxDet.Band
