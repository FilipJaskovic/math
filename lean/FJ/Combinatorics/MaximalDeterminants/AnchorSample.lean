import FJ.Combinatorics.MaximalDeterminants.AnchorTail

/-! A logarithmic sample separates every signed pair and sees at most
four times its expected share of the discrepancies. -/

namespace FJ.MaxDet.Recovery

variable {α β : Type} {I : List α} {J : List β} {H S T : Matrix α β}
  {n b u : Rat} {k : Nat}

def Enough (n : Nat) (k : Nat) := 0 < k ∧ 4*(n : Rat)*n*(2048/2187 : Rat)^k ≤ 1/2

def Distinguishes (I : List α) (H : Matrix α β) {J : List β} (v : Relabel J)
    (L : List β) (k : Nat) : Prop :=
  ∀ p ∈ signed I, ∀ q ∈ signed I, p ≠ q → (k : Rat) ≤ dist L (imageRows H v p) (imageRows H v q)

theorem Ambient.samples [DecidableEq α] (g : Ambient I J H n b) (a : 3*b ≤ n)
    (v : Relabel J) (z : Enough I.length k) (p : 0 < J.length) :
    ((Draw.uniform J p).iid (4*k)).avg (fun L => tick (¬ Distinguishes I H v L k)) ≤ 1/2 := by
  let P := (Draw.uniform J p).iid (4*k)
  let f (L : List β) (x : (α × Rat) × (α × Rat)) :=
    x.1 ≠ x.2 ∧ dist L (imageRows H v x.1) (imageRows H v x.2) < k
  refine Rat.le_trans (P.union (pairs (signed I) (signed I)) f
    (b := (2048/2187 : Rat)^k) ?_ ?_) ?_
  · intro L _ e
    apply Classical.byContradiction
    intro c
    apply e
    intro x hx y hy d
    have := show ¬dist L (imageRows H v x) (imageRows H v y) < k from fun h =>
      c ⟨(x,y),mem_pairs.mpr ⟨hx,hy⟩,d,h⟩
    grind
  · intro x hx
    obtain ⟨i,j⟩ := mem_pairs.mp hx
    by_cases q : x.1 = x.2
    · have h (L) : tick (f L x) = 0 := tick_no (fun r => r.1 q)
      simp only [h,Draw.const]; exact Rat.pow_nonneg (by grind)
    refine Rat.le_trans (P.mono ?_) (sample_tail p (g.separated_image a v i j q) k)
    intro L _
    unfold f; rw [and_iff_right q]
    exact Rat.le_refl
  rw [length_pairs,length_signed,Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_ofNat]
  have := z.2; grind

theorem sample_cost (p : 0 < J.length) (k : Nat) (H S : Matrix α β) (I : List α) :
    ((Draw.uniform J p).iid (4*k)).avg (fun L => hamming I L H S) =
      4*k*(J.length : Rat)⁻¹*hamming I J H S := by
  let f := fun j => dist I (transpose H j) (transpose S j)
  have e (L : List β) : hamming I L H S = total L f := (hamming_transpose I L H S).symm
  simp only [e,Draw.iid_sum,Rat.natCast_mul,Rat.natCast_ofNat]
  change 4*k*((J.length : Rat)⁻¹*total J f) = _
  grind

theorem Ambient.anchors [DecidableEq α] (g : Ambient I J H n b) (a : 3*b ≤ n)
    (v : Relabel J) (z : Enough I.length k) (c : 0 < u) (d : hamming I J S T ≤ n*u) :
    ∃ L ∈ words J (4*k), Distinguishes I H v L k ∧ hamming I L S T ≤ 16*k*u := by
  have y := g.pos
  have p := Rat.natCast_pos.mp (show 0 < (J.length : Rat) by rw [g.col_size]; exact y)
  let P := (Draw.uniform J p).iid (4*k)
  let cost := fun L => hamming I L S T
  let miss := fun L => tick (¬Distinguishes I H v L k)
  have l : P.avg miss ≤ 1/2 := g.samples a v z p
  have o := Rat.natCast_pos.mpr z.1
  have b : 0 < 16*(k : Rat)*u := Rat.mul_pos (by grind) c
  have e : P.avg cost ≤ 4*k*u := by
    unfold cost P; rw [sample_cost,g.col_size]
    have h := Rat.mul_le_mul_of_nonneg_left d
      (Rat.mul_nonneg (show 0 ≤ 4*(k : Rat) by grind) (Rat.le_of_lt (Rat.inv_pos.mpr y)))
    rwa [show 4*(k : Rat)*n⁻¹*(n*u) = 4*k*u by grind] at h
  have t := Rat.mul_le_mul_of_nonneg_left l (Rat.le_of_lt b)
  have f : P.avg (fun L => 16*k*u*miss L+cost L) < 16*k*u := by
    rw [Draw.add,Draw.scale]; grind
  obtain ⟨L,hL,r⟩ := P.witness f
  obtain ⟨h,s⟩ := ((Draw.uniform J p).iid_possible (m := 4*k) (l := L)).mp hL
  have nn : 0 ≤ cost L := hamming_nn _ _ _ _
  have g : Distinguishes I H v L k := Classical.byContradiction fun q => by
    unfold miss at r; rw [tick_yes q] at r; grind
  have := Rat.mul_nonneg (Rat.le_of_lt b) (show 0 ≤ miss L from tick_nn)
  exact ⟨L,mem_words.mpr ⟨h,fun _ e => s _ e⟩,g,by change cost L ≤ _; grind⟩

end FJ.MaxDet.Recovery
