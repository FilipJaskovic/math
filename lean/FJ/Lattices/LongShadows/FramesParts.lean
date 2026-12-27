import FJ.Lattices.LongShadows.FramesLines
import FJ.Lattices.LongShadows.LayerRestriction
import FJ.Lattices.LongShadows.ProjectMap

/-!
# Small parts and complementary fours

A part of norm three or four lives in a single block. For a choice of one
line in each block, every part of the complementary vector has even norm.
These are the two consequences of the code used to change the partition.
-/

namespace FJ.Lattices.LongShadows.IntLattice

namespace Frames

variable {n k : Nat} {L : IntLattice n}

theorem dot_total (L : IntLattice n) (x : RatVec n) (y : Fin k → RatVec n) :
    L.dotQ x (total y) = sumFinRat (fun i => L.dotQ x (y i)) :=
  L.bilin.dot_fin_sum_right _ _

theorem total_dot (L : IntLattice n) (x : Fin k → RatVec n) (y : RatVec n) :
    L.dotQ (total x) y = sumFinRat (fun i => L.dotQ (x i) y) :=
  L.bilin.dot_fin_sum_left _ _

def totalI (x : Fin k → IntVec n) : IntVec n :=
  fun j => sumFinInt fun i => x i j

theorem ofInt_totalI (x : Fin k → IntVec n) :
    ofInt (totalI x) = total fun i => ofInt (x i) := by
  funext j
  exact sumFinInt_cast_rat (fun i => x i j)

theorem dot_totalI (L : IntLattice n) (x : IntVec n) (y : Fin k → IntVec n) :
    L.dotI x (totalI y) = sumFinInt (fun i => L.dotI x (y i)) := by
  apply Rat.intCast_inj.mp
  rw [← L.dotQ_ofInt, ofInt_totalI, dot_total, sumFinInt_cast_rat]
  exact sumFinRat_congr fun i => L.dotQ_ofInt _ _

theorem totalI_dot (L : IntLattice n) (x : Fin k → IntVec n) (y : IntVec n) :
    L.dotI (totalI x) y = sumFinInt (fun i => L.dotI (x i) y) := by
  rw [L.dotI_comm, dot_totalI]
  exact sumFinInt_congr fun i => L.dotI_comm _ _

theorem sum_const (k : Nat) (c : Int) :
    sumFinInt (fun _ : Fin k => c) = (k : Int) * c := by
  apply Rat.intCast_inj.mp
  rw [sumFinInt_cast_rat, Rat.intCast_mul, Rat.intCast_natCast, sumFinRat,
    sumListRat_map_const, List.length_finRange]

theorem sum_le {f g : Fin k → Int} (h : ∀ i, f i ≤ g i) :
    sumFinInt f ≤ sumFinInt g := by
  have hn := sumFinRat_nonneg (fun i => (g i : Rat) - (f i : Rat)) (fun i => by
    have hi := Rat.intCast_le_intCast.mpr (h i)
    grind)
  rw [sumFinRat_sub, ← sumFinInt_cast_rat, ← sumFinInt_cast_rat] at hn
  apply Rat.intCast_le_intCast.mp
  grind

theorem sum_even {f : Fin k → Int} (h : ∀ i, f i % 2 = 0) : sumFinInt f % 2 = 0 := by
  rw [sumFinInt_congr (g := fun i => 2 * (f i / 2)) (fun i => by have := h i; omega),
    sumFinInt_mul_left]
  omega

theorem mask_dot (L : IntLattice n) (v : Fin 7 → RatVec n) (s : Fin 7 → Bool) (x : RatVec n) :
    L.dotQ (mask v s) x = sumFinRat (fun g => if s g then L.dotQ (v g) x else 0) := by
  have he : mask v s = total (fun g => if s g then v g else zeroRat n) := by
    funext j
    apply sumFinRat_congr
    intro g
    cases h : s g <;> simp [h, zeroRat]
  rw [he, total_dot]
  apply sumFinRat_congr
  intro g
  cases h : s g
  · exact L.bilin.dot_zero_left _
  · rfl

theorem eq_of_dot_self {x y : RatVec n}
    (hxx : L.dotQ x x = L.dotQ x y) (hyy : L.dotQ y y = L.dotQ x y) : x = y := by
  have h : subRat x y = zeroRat n := by
    apply (L.bilin.qform_eq_zero_iff _).mp
    change L.dotQ (subRat x y) (subRat x y) = 0
    rw [L.dotQ_sub_left, L.dotQ_sub_right, L.dotQ_sub_right,
      L.dotQ_comm y x, hxx, hyy]
    grind
  funext j
  have he : x j - y j = 0 := congrFun h j
  grind

theorem eq_unit {x y : RatVec n}
    (hxx : L.dotQ x x = 1) (hyy : L.dotQ y y = 1) (hxy : L.dotQ x y = 1) : x = y :=
  eq_of_dot_self (L := L) (hxx.trans hxy.symm) (hyy.trans hxy.symm)

end Frames

open Frames

namespace HammingFrame

variable {n k : Nat} {L : IntLattice n} {a b w : IntVec n}
variable (H : L.HammingFrame a b w k)

/-- Interchange the two external families without changing the axes. -/
def swap : L.HammingFrame b a w k where
  v := H.v
  orth := H.orth
  double := H.double
  layerA := H.layerB
  layerB := H.layerA
  part := H.part
  integral := H.integral

theorem mem (i : Fin k) (g : Fin 7) : L.U w (H.v i g) := by
  obtain ⟨p, _, hp⟩ := H.layerA.hit i g
  rw [← hp]
  exact L.projU_mem _ _

theorem self (i : Fin k) (g : Fin 7) : L.dotQ (H.v i g) (H.v i g) = 1 := by
  rw [H.orth, if_pos ⟨rfl, rfl⟩]

theorem dot_w (i : Fin k) (g : Fin 7) : L.dotQ (H.v i g) (ofInt w) = 1 := by
  obtain ⟨p, hp, he⟩ := H.layerA.hit i g
  rw [← he, L.projU_dot _ (L.U_self _), L.dotQ_ofInt, hp.2]
  rfl

theorem proj_eq {p : IntVec n} (hp : L.FirstLayer a w p) {i : Fin k} {g : Fin 7}
    (h : L.dotQ (ofInt p) (H.v i g) = 1) : L.projU w (ofInt p) = H.v i g := by
  obtain ⟨j, h', e⟩ := H.layerA.cover p hp
  apply eq_unit (L := L) (by rw [e, H.self]) (H.self _ _)
  rw [L.projU_dot _ (H.mem i g), h]

theorem mask_axis (i : Fin k) (s : Fin 7 → Bool) (j : Fin k) (g : Fin 7) :
    L.dotQ (mask (H.v i) s) (H.v j g) = if i = j ∧ s g = true then 1 else 0 := by
  rw [mask_dot]
  apply Eq.trans _ (sumFinRat_single g (fun h => if i = j ∧ s h = true then 1 else 0))
  apply sumFinRat_congr
  intro h
  rw [H.orth]
  by_cases hh : h = g <;> by_cases hi : i = j <;> simp [hh, hi]

theorem axis_mask (i : Fin k) (g : Fin 7) (j : Fin k) (s : Fin 7 → Bool) :
    L.dotQ (H.v i g) (mask (H.v j) s) = if i = j ∧ s g = true then 1 else 0 := by
  rw [L.dotQ_comm, H.mask_axis]
  by_cases hi : i = j
  · simp [hi]
  · simp [hi, Ne.symm hi]

theorem masks (i : Fin k) (s : Fin 7 → Bool) (j : Fin k) (t : Fin 7 → Bool) :
    L.dotQ (mask (H.v i) s) (mask (H.v j) t) =
      ((if i = j then meet s t else 0 : Int) : Rat) := by
  rw [mask_dot]
  by_cases hi : i = j
  · subst j
    rw [if_pos rfl, meet, wt, sumFinInt_cast_rat]
    apply sumFinRat_congr
    intro g
    rw [H.axis_mask]
    cases s g <;> cases t g <;> simp
  · rw [if_neg hi, Rat.intCast_zero]
    apply sumFinRat_zero
    intro g
    rw [H.axis_mask]
    simp [hi]

theorem mask_w (i : Fin k) (s : Fin 7 → Bool) :
    L.dotQ (mask (H.v i) s) (ofInt w) = (wt s : Rat) := by
  rw [mask_dot, wt, sumFinInt_cast_rat]
  apply sumFinRat_congr
  intro g
  rw [H.dot_w]
  cases s g <;> simp

theorem mask_part {i : Fin k} {s : Fin 7 → Bool} {p : IntVec n}
    (he : ofInt p = mask (H.v i) s) : L.IsPart w p ∧ L.normI p = wt s := by
  have hw : L.dotI p w = wt s := by
    apply Rat.intCast_inj.mp
    rw [← L.dotQ_ofInt, he, H.mask_w]
  have hn : L.normI p = wt s := by
    apply Rat.intCast_inj.mp
    rw [← L.dotQ_ofInt, he, H.masks, if_pos rfl]
    simp [meet]
  refine ⟨?_, hn⟩
  unfold IsPart
  rw [L.dotI_comm, hw, hn]

/-- The three axes of a line, as a lattice vector. -/
noncomputable def trio (i : Fin k) (p : Fin 7) : IntVec n :=
  Classical.choose (H.integral i _ (hamming_line p))

/-- The complementary four, as a lattice vector. -/
noncomputable def four (i : Fin k) (p : Fin 7) : IntVec n :=
  Classical.choose (H.integral i _ (hamming_outside p))

theorem ofInt_trio (i : Fin k) (p : Fin 7) :
    ofInt (H.trio i p) = mask (H.v i) (line p) :=
  Classical.choose_spec (H.integral i _ (hamming_line p))

theorem ofInt_four (i : Fin k) (p : Fin 7) :
    ofInt (H.four i p) = mask (H.v i) (outside p) :=
  Classical.choose_spec (H.integral i _ (hamming_outside p))

theorem trio_part (i : Fin k) (p : Fin 7) : L.IsPart w (H.trio i p) :=
  (H.mask_part (H.ofInt_trio _ _)).1

theorem four_part (i : Fin k) (p : Fin 7) : L.IsPart w (H.four i p) :=
  (H.mask_part (H.ofInt_four _ _)).1

theorem trio_norm (i : Fin k) (p : Fin 7) : L.normI (H.trio i p) = 3 :=
  (H.mask_part (H.ofInt_trio _ _)).2.trans (wt_line _)

theorem four_norm (i : Fin k) (p : Fin 7) : L.normI (H.four i p) = 4 :=
  (H.mask_part (H.ofInt_four _ _)).2.trans (wt_outside _)

theorem axis_trio (i : Fin k) (g : Fin 7) (j : Fin k) (p : Fin 7) :
    L.dotQ (H.v i g) (ofInt (H.trio j p)) = if i = j ∧ line p g = true then 1 else 0 := by
  rw [H.ofInt_trio, H.axis_mask]

theorem axis_four (i : Fin k) (g : Fin 7) (j : Fin k) (p : Fin 7) :
    L.dotQ (H.v i g) (ofInt (H.four j p)) = if i = j ∧ line p g = false then 1 else 0 := by
  rw [H.ofInt_four, H.axis_mask]
  simp [line]

theorem trio_dot (i : Fin k) (p : Fin 7) (j : Fin k) (q : Fin 7) :
    L.dotI (H.trio i p) (H.trio j q) = if i = j then if p = q then 3 else 1 else 0 := by
  apply Rat.intCast_inj.mp
  rw [← L.dotQ_ofInt, H.ofInt_trio, H.ofInt_trio, H.masks, meet_line]

theorem four_dot_trio (i : Fin k) (p : Fin 7) (j : Fin k) (q : Fin 7) :
    L.dotI (H.four i p) (H.trio j q) = if i = j then if p = q then 0 else 2 else 0 := by
  apply Rat.intCast_inj.mp
  rw [← L.dotQ_ofInt, H.ofInt_four, H.ofInt_trio, H.masks, meet_outside]

theorem four_other {i j : Fin k} (h : i ≠ j) (p q : Fin 7) :
    L.dotI (H.four i p) (H.four j q) = 0 := by
  apply Rat.intCast_inj.mp
  rw [← L.dotQ_ofInt, H.ofInt_four, H.ofInt_four, H.masks, if_neg h]

theorem masks_w (s : Fin k → Fin 7 → Bool) :
    L.dotQ (total (fun i => mask (H.v i) (s i))) (ofInt w) =
      (sumFinInt (fun i => wt (s i)) : Rat) := by
  rw [total_dot, sumFinInt_cast_rat]
  exact sumFinRat_congr fun i => H.mask_w i (s i)

theorem masks_trio (s : Fin k → Fin 7 → Bool) (i : Fin k) (p : Fin 7) :
    L.dotQ (total (fun j => mask (H.v j) (s j))) (ofInt (H.trio i p)) =
      (meet (s i) (line p) : Rat) := by
  rw [total_dot, H.ofInt_trio]
  apply Eq.trans _ (sumFinRat_single i (fun j => (meet (s j) (line p) : Rat)))
  apply sumFinRat_congr
  intro j
  rw [H.masks]
  by_cases h : j = i <;> simp [h]

private theorem single_block (s : Fin k → Fin 7 → Bool) (hs : ∀ i, Hamming (s i))
    (hpos : 0 < sumFinInt (fun i => wt (s i))) (hlt : sumFinInt (fun i => wt (s i)) < 6) :
    ∃ i, ∀ j, j ≠ i → s j = (fun _ => false) := by
  have hex : ∃ i, wt (s i) ≠ 0 := Classical.byContradiction fun h => by
    have hz := sumFinInt_zero (fun i => wt (s i)) (fun i => Classical.byContradiction
      (fun hi => h ⟨i, hi⟩))
    omega
  obtain ⟨i, hi⟩ := hex
  have hi' : 3 ≤ wt (s i) := (wt_range (hs i)).resolve_left fun h => hi h.1
  refine ⟨i, ?_⟩
  intro j hne
  rcases wt_range (hs j) with hj | hj
  · exact hj.2
  have hle : sumFinInt (fun r => (if r = i then 3 else 0) + (if r = j then 3 else 0)) ≤
      sumFinInt (fun r => wt (s r)) := by
    apply sum_le
    intro r
    have hr := wt_range (hs r)
    by_cases hri : r = i
    · subst r
      simp only [if_neg (Ne.symm hne)]
      omega
    by_cases hrj : r = j
    · subst r
      simp only [if_neg hne]
      omega
    rw [if_neg hri, if_neg hrj]
    omega
  rw [sumFinInt_add, sumFinInt_single i (fun _ => 3), sumFinInt_single j (fun _ => 3)] at hle
  omega

include H in
theorem small {x : IntVec n} (hx : L.IsPart w x) (hpos : 0 < L.normI x) (hlt : L.normI x < 6) :
    ∃ (i : Fin k) (s : Fin 7 → Bool), Hamming s ∧ ofInt x = mask (H.v i) s ∧ wt s = L.normI x := by
  obtain ⟨s, hs, he⟩ := H.part _ hx
  have hw : L.normI x = sumFinInt (fun i => wt (s i)) := by
    apply Rat.intCast_inj.mp
    rw [← show L.dotI w x = L.normI x from hx, L.dotI_comm, ← L.dotQ_ofInt, he, H.masks_w]
  obtain ⟨i, hi⟩ := single_block s hs (hw ▸ hpos) (hw ▸ hlt)
  have he' : ofInt x = mask (H.v i) (s i) := by
    rw [he]
    funext j
    apply Eq.trans _ (sumFinRat_single i (fun r => mask (H.v r) (s r) j))
    apply sumFinRat_congr
    intro r
    by_cases hr : r = i
    · rw [if_pos hr]
    rw [if_neg hr]
    change mask (H.v r) (s r) j = 0
    rw [hi r hr]
    exact sumFinRat_zero _ (fun _ => rfl)
  exact ⟨i, s i, hs i, he', (H.mask_part he').2.symm⟩

theorem norm_three {x : IntVec n} (hx : L.IsPart w x) (hn : L.normI x = 3) :
    ∃ i p, x = H.trio i p := by
  obtain ⟨i, s, hs, he, hwt⟩ := H.small hx (by omega) (by omega)
  obtain ⟨p, rfl⟩ := wt_three hs (hwt.trans hn)
  exact ⟨i, p, ofInt_inj (he.trans (H.ofInt_trio i p).symm)⟩

theorem norm_four {x : IntVec n} (hx : L.IsPart w x) (hn : L.normI x = 4) :
    ∃ i p, x = H.four i p := by
  obtain ⟨i, s, hs, he, hwt⟩ := H.small hx (by omega) (by omega)
  obtain ⟨p, rfl⟩ := wt_four hs (hwt.trans hn)
  exact ⟨i, p, ofInt_inj (he.trans (H.ofInt_four i p).symm)⟩

/-- Sum of the selected lines. -/
noncomputable def e (P : Fin k → Fin 7) : IntVec n :=
  totalI fun i => H.trio i (P i)

/-- The complementary fours in all blocks. -/
noncomputable def c (P : Fin k → Fin 7) : IntVec n :=
  subInt w (H.e P)

variable (P : Fin k → Fin 7)

theorem e_add_c : addInt (H.e P) (H.c P) = w := by
  funext j
  simp only [c, addInt, subInt]
  omega

theorem axis_e (i : Fin k) (g : Fin 7) :
    L.dotQ (H.v i g) (ofInt (H.e P)) = if line (P i) g then 1 else 0 := by
  rw [e, ofInt_totalI, dot_total]
  apply Eq.trans _ (sumFinRat_single_eq i (fun j => if line (P j) g then 1 else 0))
  apply sumFinRat_congr
  intro j
  rw [H.axis_trio]
  by_cases hij : i = j <;> simp [hij]

theorem trio_e (i : Fin k) (p : Fin 7) :
    L.dotI (H.trio i p) (H.e P) = if p = P i then 3 else 1 := by
  rw [e, dot_totalI]
  apply Eq.trans _ (sumFinInt_single i (fun j => if p = P j then 3 else 1))
  apply sumFinInt_congr
  intro j
  rw [H.trio_dot]
  by_cases hij : i = j
  · subst j; simp
  · simp [hij, Ne.symm hij]

theorem trio_part_e (i : Fin k) : L.IsPart (H.e P) (H.trio i (P i)) := by
  unfold IsPart
  rw [L.dotI_comm, H.trio_e, if_pos rfl, H.trio_norm]

theorem e_norm : L.normI (H.e P) = (k : Int) * 3 := by
  change L.dotI (totalI fun i => H.trio i (P i)) (H.e P) = _
  rw [totalI_dot, ← sum_const]
  apply sumFinInt_congr
  intro i
  rw [H.trio_e, if_pos rfl]

theorem e_part : L.IsPart w (H.e P) := by
  unfold IsPart
  rw [H.e_norm, e, dot_totalI, ← sum_const]
  apply sumFinInt_congr
  intro i
  exact (H.trio_part i (P i)).trans (H.trio_norm _ _)

theorem c_part : L.IsPart w (H.c P) :=
  L.isPart_complement (H.e_part P)

theorem e_orth_c : L.dotI (H.e P) (H.c P) = 0 :=
  (L.isPart_iff_orth _ _).mp (H.e_part P)

theorem c_norm (hw : L.normNat w = 7 * k) : L.normNat (H.c P) = 4 * k := by
  have he := H.e_norm P
  have h := L.normI_add (H.e P) (H.c P)
  rw [H.e_add_c, H.e_orth_c] at h
  have := L.normNat_cast w
  have := L.normNat_cast (H.c P)
  omega

theorem c_even (hw : L.IsShortest w) {x : IntVec n} (hx : L.IsPart (H.c P) x) :
    L.normI x % 2 = 0 := by
  have hs : L.IsShortest (addInt (H.e P) (H.c P)) := by rw [H.e_add_c]; exact hw
  have hp := L.part_lift_right hs (H.e_orth_c P) hx
  rw [H.e_add_c] at hp
  obtain ⟨s, hs', hxs⟩ := H.part x hp
  have hwt : L.normI x = sumFinInt (fun i => wt (s i)) := by
    apply Rat.intCast_inj.mp
    rw [← show L.dotI w x = L.normI x from hp, L.dotI_comm, ← L.dotQ_ofInt, hxs, H.masks_w]
  rw [hwt]
  apply sum_even
  intro i
  apply even_off_line (hs' i) (p := P i)
  have he := L.parts_orth hs (H.e_orth_c P) (H.trio_part_e P i) hx
  apply Rat.intCast_inj.mp
  rw [← H.masks_trio, ← hxs, L.dotQ_ofInt, L.dotI_comm, he]

private theorem minus_one_even {r : Nat} (h : r % 2 = 0) : (-1 : Rat) ^ r = 1 := by
  have go : ∀ t : Nat, (-1 : Rat) ^ (2*t) = 1 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [show 2*(t+1) = 2*t+2 by omega, rat_pow_add_exp, ih]
      grind
  exact (show 2*(r/2) = r by omega) ▸ go (r/2)

theorem c_sigma (hw : L.IsShortest w) : L.sigma (H.c P) = 0 := by
  have hs : L.IsShortest (addInt (H.e P) (H.c P)) := by rw [H.e_add_c]; exact hw
  have hc := L.partition_sub_shortest_right hs (H.e_orth_c P)
  apply Nat.eq_zero_of_le_zero
  apply L.twistedOrder_le_of_nonzero hc (SignChar.trivial n) (PolyFun.const 0 1)
  have hsign : ∀ x ∈ L.shortestLifts (H.c P),
      L.twistedSign (SignChar.trivial n) (H.c P) x * 1 = 1 := by
    intro x hx
    obtain ⟨⟨p,rfl⟩,hp⟩ := L.mem_shortestLifts.mp hx
    have he := H.c_even P hw (L.part_to_lift_iff.mpr hp)
    have hnat := L.normNat_cast p
    rw [L.twistedSign_part, minus_one_even (by omega)]
    simp [SignChar.trivial]
  rw [sumListRat_map_congr _ hsign, sumListRat_map_const, Rat.mul_one]
  exact rat_natCast_ne_zero (Nat.pos_iff_ne_zero.mp
    (List.length_pos_of_mem (L.self_mem_shortestLifts (H.c P))))

end HammingFrame

end FJ.Lattices.LongShadows.IntLattice
