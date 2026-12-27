import FJ.Combinatorics.MaximalDeterminants.BandEquality

/-! Edges can be read from the common product Y = AH = HB. -/

namespace FJ.MaxDet.Band

variable {α β : Type} [DecidableEq α] [DecidableEq β] {I : List α} {J : List β}
  {H : Matrix α β} {n a : Rat} {i k l : α} {j : β}

theorem Tight.edge_zero (g : Tight I J H n) (hi : i ∈ I) (hk : k ∈ I)
    (e : quarter J H n i k ≠ 0) : gram I (quarter J H n) i k = 0 := by
  rw [gram_at,dot,total_congr (g := fun _ => 0) (by
    intro l hl
    have r := g.triangle_free g.window g.positive hi hk hl
    rw [quarter_symm J H n i l,quarter_symm J H n k l]
    dsimp only at r
    rw [Rat.mul_assoc] at r
    exact (Rat.mul_eq_zero.mp r).resolve_left e)]
  simp

theorem Tight.coupled (g : Tight I J H n) (hi : i ∈ I) (hk : k ∈ I)
    (e : quarter J H n i k ≠ 0) :
    coupling I J H n i k = n*quarter J H n i k := by
  rw [coupling_eq g.toShape i hk,g.edge_zero hi hk e]
  grind

theorem Tight.align (g : Tight I J H n) (hi : i ∈ I) (hk : k ∈ I)
    (e : quarter J H n i k ≠ 0) (hj : j ∈ J) :
    transport I J H n i j =
      quarter J H n i k*H k j*rowCost J (quarter I (transpose H) n) j := by
  let A := quarter J H n
  let Y := transport I J H n
  let c := rowCost J (quarter I (transpose H) n)
  have w := g.edge hi hk e
  have b (l : β) (hl : l ∈ J) : A i k*(Y i l*H k l) ≤ c l := by
    have v := ((g.entry_dual hi hl).mul (w.mul (g.signs k hk l hl)).absLe).2
    unfold c Y A; grind
  have q : total J (fun l => A i k*(Y i l*H k l)) = total J c := by
    rw [mul_total]
    change A i k * coupling I J H n i k = energy J J (quarter I (transpose H) n)
    rw [g.coupled hi hk e,g.transposed.tight]
    have := w.square; unfold A; grind
  have p := pointwise_eq b q j hj
  change Y i j = A i k * H k j * c j
  rw [← p]
  have z : A i k*A i k = 1 := w.square
  have := (g.signs k hk j hj).square
  grind

theorem Valency.row_le (g : Valency I J H n a) (hi : i ∈ I) :
    rowCost I (quarter J H n) i ≤ a := by
  have := g.aPos
  rcases g.rCost i hi with h|h <;> grind

theorem Valency.same_coupling (g : Valency I J H n a) (hi : i ∈ I) (hk : k ∈ I) (hl : l ∈ I)
    (e : quarter J H n i k ≠ 0) (f : quarter J H n i l ≠ 0) {u : α} (hu : u ∈ I) :
    let A := quarter J H n
    A i k * coupling I J H n u k = A i l * coupling I J H n u l := by
  dsimp only
  unfold coupling mm
  rw [← mul_total,← mul_total]
  apply total_congr
  intro j hj
  have p := (g.align hi hk e hj).symm.trans (g.align hi hl f hj)
  by_cases z : rowCost J (quarter I (transpose H) n) j = 0
  · have t := g.entry_dual hu hj
    rw [z] at t
    have : transport I J H n u j = 0 := by unfold AbsLe at t; grind
    rw [this]; grind
  have c : quarter J H n i k * H k j = quarter J H n i l * H l j := by grind
  unfold transpose
  grind

theorem Valency.detect (g : Valency I J H n a) (hi : i ∈ I) (hk : k ∈ I) :
    quarter J H n i k ≠ 0 ↔ ¬ AbsLe (coupling I J H n i k) (4*a) := by
  constructor
  · intro e u
    rw [g.coupled hi hk e] at u
    have v := g.edge hi hk e
    have := g.aSmall
    have := g.pos
    unfold AbsLe at u; rcases v with v|v <;> rw [v] at u <;> grind
  intro d e
  have v := (gram_control I (quarter J H n) i k).mono (show _ ≤ a by
    have := g.row_le hi
    have := g.row_le hk
    grind)
  apply d
  rw [coupling_eq g.toShape i hk,e,Rat.mul_zero,Rat.zero_add]
  exact (AbsLe.self (by decide : (0 : Rat) ≤ 4)).mul v

theorem Valency.same_neighbors (g : Valency I J H n a) (hi : i ∈ I) (hk : k ∈ I) (hl : l ∈ I)
    (e : quarter J H n i k ≠ 0) (f : quarter J H n i l ≠ 0) {u : α} (hu : u ∈ I)
    (r : quarter J H n u k ≠ 0) : quarter J H n u l ≠ 0 := by
  have h := g.same_coupling hi hk hl e f hu
  dsimp only at h
  rw [g.detect hu hl]
  intro d
  have v := (g.edge hi hl f).absLe.mul d
  rw [← h,Rat.one_mul] at v
  have q := (g.edge hi hk e).absLe.mul v
  rw [← Rat.mul_assoc,(g.edge hi hk e).square,Rat.one_mul,Rat.one_mul] at q
  exact (g.detect hu hk).mp r q

end FJ.MaxDet.Band
