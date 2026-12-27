import FJ.Lattices.LongShadows.FramesParts

/-!
# Changing a partition while retaining a line

Each chart is an equality partition equipped with the Hamming axes of
its last part. A bridge records a line present in both charts and the
effect of the change on the two incident blocks. Keeping the two indices
separate avoids choosing a global renumbering.
-/

namespace FJ.Lattices.LongShadows.IntLattice.Frames

variable {n k : Nat} {L : IntLattice n} {W : IntVec n}

/-- Orthogonal equality partition with a fixed shortest representative. -/
structure Partition (L : IntLattice n) (W : IntVec n) (k : Nat) where
  a : IntVec n
  b : IntVec n
  w : IntVec n
  sum : addInt (addInt a b) w = W
  short : L.IsShortest W
  noUnit : L.NoUnitPart W
  ab : L.dotI a b = 0
  aw : L.dotI a w = 0
  bw : L.dotI b w = 0
  na : L.normNat a = 4*k
  nb : L.normNat b = 4*k
  nw : L.normNat w = 7*k
  rW : L.loss W = 2*k
  ra : L.loss a = 2*k
  rb : L.loss b = 2*k
  rw : L.loss w = 2*k

structure Chart (L : IntLattice n) (W : IntVec n) (k : Nat) extends Partition L W k where
  recovery : L.HammingRecovery
  H : L.HammingFrame a b w k

namespace Partition

variable (D : Partition L W k)

def swap : Partition L W k where
  a := D.b
  b := D.a
  w := D.w
  sum := by
    apply Eq.trans _ D.sum
    funext j
    simp only [addInt]
    omega
  short := D.short
  noUnit := D.noUnit
  ab := by rw [L.dotI_comm, D.ab]
  aw := D.bw
  bw := D.aw
  na := D.nb
  nb := D.na
  nw := D.nw
  rW := D.rW
  ra := D.rb
  rb := D.ra
  rw := D.rw

theorem sum_aw : addInt (addInt D.a D.w) D.b = W := by
  apply Eq.trans _ D.sum
  funext j
  simp only [addInt]
  omega

theorem aw_b : L.dotI (addInt D.a D.w) D.b = 0 := by
  rw [L.dotI_add_left, D.ab, L.dotI_comm D.w, D.bw]
  rfl

theorem ab_w : L.dotI (addInt D.a D.b) D.w = 0 := by
  rw [L.dotI_add_left, D.aw, D.bw]
  rfl

theorem short_aw_b : L.IsShortest (addInt (addInt D.a D.w) D.b) := by
  rw [D.sum_aw]
  exact D.short

theorem short_ab_w : L.IsShortest (addInt (addInt D.a D.b) D.w) := by
  rw [D.sum]
  exact D.short

theorem short_aw : L.IsShortest (addInt D.a D.w) :=
  L.partition_sub_shortest_left D.short_aw_b D.aw_b

theorem short_w : L.IsShortest D.w :=
  L.partition_sub_shortest_right D.short_aw D.aw

theorem short_ab : L.IsShortest (addInt D.a D.b) :=
  L.partition_sub_shortest_left D.short_ab_w D.ab_w

theorem extA : L.ExternalFor D.a D.w := by
  refine ⟨D.short_aw, D.aw, Nat.le_antisymm ?_ (L.loss_mono D.short_aw D.aw)⟩
  have hm := L.loss_mono D.short_aw_b D.aw_b
  rw [D.sum_aw, D.rW] at hm
  rw [D.ra]
  exact hm

theorem extB : L.ExternalFor D.b D.w := D.swap.extA

theorem part_aw {p : IntVec n} (hp : L.IsPart (addInt D.a D.w) p) : L.IsPart W p := by
  rw [← D.sum_aw]
  exact L.part_lift_left D.short_aw_b D.aw_b hp

theorem part_w {p : IntVec n} (hp : L.IsPart D.w p) : L.IsPart W p :=
  D.part_aw (L.part_lift_right D.short_aw D.aw hp)

theorem part_a {p : IntVec n} (hp : L.IsPart D.a p) : L.IsPart W p :=
  D.part_aw (L.part_lift_left D.short_aw D.aw hp)

theorem part_ab_iff {p : IntVec n} :
    L.IsPart W p ∧ L.dotI p D.w = 0 ↔ L.IsPart (addInt D.a D.b) p := by
  simpa only [D.sum] using L.part_zero_layer_iff (p := p) D.short_ab_w D.ab_w

theorem part_aw_iff {p : IntVec n} :
    L.IsPart W p ∧ L.dotI p D.b = 0 ↔ L.IsPart (addInt D.a D.w) p := by
  simpa only [D.sum_aw] using L.part_zero_layer_iff (p := p) D.short_aw_b D.aw_b

theorem noUnit_w : L.NoUnitPart D.w :=
  fun _ hp => D.noUnit _ (D.part_w hp)

include D in
theorem norm_W : L.normNat W = 15*k := by
  have hn := L.normI_add (addInt D.a D.b) D.w
  rw [D.sum, D.ab_w, L.normI_add, D.ab] at hn
  have := L.normNat_cast D.a
  have := L.normNat_cast D.b
  have := L.normNat_cast D.w
  have := L.normNat_cast W
  have := D.na
  have := D.nb
  have := D.nw
  omega

noncomputable def chart (R : L.HammingRecovery) : Chart L W k where
  toPartition := D
  recovery := R
  H := Classical.choice (R D.a D.b D.w D.extA D.extB D.ab D.short_ab_w D.noUnit_w
    (D.ra.trans D.rw.symm) (D.rb.trans D.rw.symm) D.rw D.nw D.nb)

end Partition

namespace Chart

variable (F : Chart L W k)

def swap : Chart L W k where
  toPartition := F.toPartition.swap
  recovery := F.recovery
  H := F.H.swap

theorem axis_a (i : Fin k) (g : Fin 7) :
    L.dotQ (F.H.v i g) (ofInt F.a) = 0 := by
  rw [L.dotQ_comm]
  exact L.U_orth F.short_aw F.aw (L.U_self F.a) (F.H.mem i g)

theorem axis_b (i : Fin k) (g : Fin 7) :
    L.dotQ (F.H.v i g) (ofInt F.b) = 0 := F.swap.axis_a i g

theorem axis_W (i : Fin k) (g : Fin 7) :
    L.dotQ (F.H.v i g) (ofInt W) = 1 := by
  apply Eq.trans (congrArg (fun x => L.dotQ (F.H.v i g) (ofInt x)) F.sum.symm)
  rw [ofInt_add, ofInt_add, L.dotQ_add_right, L.dotQ_add_right, F.axis_a,
    F.axis_b, F.H.dot_w]
  grind

/-- Exchange the complementary fours for the first external part. -/
noncomputable def exchangePartition (P : Fin k → Fin 7) : Partition L W k where
  a := F.H.c P
  b := F.b
  w := addInt F.a (F.H.e P)
  sum := by
    apply Eq.trans _ F.sum
    funext j
    simp only [HammingFrame.c, addInt, subInt]
    omega
  short := F.short
  noUnit := F.noUnit
  ab := by
    rw [L.dotI_comm]
    exact L.dotI_orth_part F.extB.1 F.bw (F.H.c_part P)
  aw := by
    rw [L.dotI_comm]
    exact (L.restrict_partition F.short_aw F.aw (F.H.e_part P)).2
  bw := by
    rw [L.dotI_add_right, L.dotI_comm F.b F.a, F.ab,
        L.dotI_orth_part F.extB.1 F.bw (F.H.e_part P)]
    rfl
  na := F.H.c_norm P F.nw
  nb := F.nb
  nw := by
    have hn := L.normI_add F.a (F.H.e P)
    rw [L.dotI_orth_part F.short_aw F.aw (F.H.e_part P), F.H.e_norm] at hn
    have := F.na
    have := L.normNat_cast F.a
    have := L.normNat_cast (addInt F.a (F.H.e P))
    omega
  rW := F.rW
  ra := by
    rw [loss, F.H.c_norm P F.nw, F.H.c_sigma P F.short_w]
    omega
  rb := F.rb
  rw := (F.extA.of_part (F.H.e_part P)).2.2.trans F.ra

noncomputable def exchange (P : Fin k → Fin 7) : Chart L W k :=
  (F.exchangePartition P).chart F.recovery

end Chart

/-- A common line in two realizations. The cuts specify exactly which
positions of the block remain in the new seven. -/
structure Bridge (F G : Chart L W k) (i : Fin k) (p : Fin 7) (j : Fin k) (q : Fin 7) : Prop where
  b : F.b = G.b
  a_part : L.IsPart G.w F.a
  other_part : L.IsPart F.w G.a
  common : F.H.trio i p = G.H.trio j q
  cut : ∀ g, L.dotQ (F.H.v i g) (ofInt G.w) = if line p g then 1 else 0
  other_cut : ∀ h, L.dotQ (G.H.v j h) (ofInt F.w) = if line q h then 1 else 0

namespace Bridge

variable {F G : Chart L W k} {i j : Fin k} {p q : Fin 7} (D : Bridge F G i p j q)

include D in
theorem symm : Bridge G F j q i p :=
  ⟨D.b.symm, D.other_part, D.a_part, D.common.symm, D.other_cut, D.cut⟩

include D

theorem same_sum : addInt F.a F.w = addInt G.a G.w := by
  have he := F.sum_aw.trans G.sum_aw.symm
  rw [D.b] at he
  funext t
  have := congrFun he t
  simp only [addInt] at this ⊢
  omega

theorem axis_other {g : Fin 7} (hg : line p g = true) :
    L.dotQ (F.H.v i g) (ofInt G.a) = 0 := by
  have he := congrArg (fun x => L.dotQ (F.H.v i g) (ofInt x)) D.same_sum
  simp only [ofInt_add, L.dotQ_add_right, F.axis_a, F.H.dot_w, D.cut, hg, ↓reduceIte] at he
  grind

theorem mask_cut (s : Fin 7 → Bool) :
    L.dotQ (mask (F.H.v i) s) (ofInt G.w) = (meet s (line p) : Rat) := by
  rw [mask_dot, meet, wt, sumFinInt_cast_rat]
  apply sumFinRat_congr
  intro g
  rw [D.cut]
  cases s g <;> cases line p g <;> simp

theorem four_part : L.IsPart G.a (F.H.four i p) := by
  have hp := L.part_lift_right F.short_aw F.aw (F.H.four_part i p)
  rw [D.same_sum] at hp
  refine (L.part_zero_layer_iff G.short_aw G.aw).mp ⟨hp, ?_⟩
  apply Rat.intCast_inj.mp
  rw [← L.dotQ_ofInt, F.H.ofInt_four, D.mask_cut, meet_outside, if_pos rfl]

theorem transverse {r : Fin 7} (hr : r ≠ p) :
    L.FirstLayer G.a G.w (F.H.trio i r) := by
  have hp := L.part_lift_right F.short_aw F.aw (F.H.trio_part i r)
  rw [D.same_sum] at hp
  refine ⟨hp, ?_⟩
  apply Rat.intCast_inj.mp
  rw [← L.dotQ_ofInt, F.H.ofInt_trio, D.mask_cut, meet_line, if_neg hr]

/-- Disjoint line sums cannot be lines from the same block. -/
theorem different {i' j' : Fin k} {p' q' : Fin 7} (D' : Bridge F G i' p' j' q')
    (hi : i ≠ i') : j ≠ j' := by
  intro he
  have hn := F.H.trio_dot i p i' p'
  rw [if_neg hi, D.common, D'.common, G.H.trio_dot, if_pos he] at hn
  split at hn <;> contradiction

end Bridge

namespace Chart

variable (F : Chart L W k)

private theorem other_cut (P : Fin k → Fin 7) {G : Chart L W k}
    (ha : G.a = F.H.c P)
    (hall : ∀ r, ∃ u v, F.H.trio r (P r) = G.H.trio u v)
    {i j : Fin k} {q : Fin 7} (he : F.H.trio i (P i) = G.H.trio j q) (h : Fin 7) :
    L.dotQ (G.H.v j h) (ofInt F.w) = if line q h then 1 else 0 := by
  rw [← F.H.e_add_c P, ofInt_add, L.dotQ_add_right, ← ha, G.axis_a, Rat.add_zero,
      HammingFrame.e, ofInt_totalI, dot_total]
  apply Eq.trans _ (sumFinRat_single i (fun _ => if line q h then 1 else 0))
  apply sumFinRat_congr
  intro r
  by_cases hr : r = i
  · subst r
    rw [he, G.H.axis_trio]
    simp
  rw [if_neg hr]
  obtain ⟨u, v, hu⟩ := hall r
  have hne : j ≠ u := by
    intro hj
    have hn := F.H.trio_dot r (P r) i (P i)
    rw [if_neg hr, he, hu, G.H.trio_dot, if_pos hj.symm] at hn
    split at hn <;> contradiction
  rw [hu, G.H.axis_trio, if_neg (fun h => hne h.1)]

/-- One change works simultaneously for the selected lines in all blocks. -/
theorem bridges (P : Fin k → Fin 7) :
    ∃ G : Chart L W k, ∀ i, ∃ j q, Bridge F G i (P i) j q := by
  let G := F.exchange P
  have ha := F.extA.of_part (F.H.e_part P)
  have hall : ∀ i, ∃ j q, F.H.trio i (P i) = G.H.trio j q := by
    intro i
    exact G.H.norm_three (L.part_lift_right ha.1 ha.2.1 (F.H.trio_part_e P i))
      (F.H.trio_norm i (P i))
  refine ⟨G, ?_⟩
  intro i
  obtain ⟨j, q, he⟩ := hall i
  refine ⟨j, q, rfl, L.part_lift_left ha.1 ha.2.1 rfl, F.H.c_part P, he, ?_,
    F.other_cut P (G := G) rfl hall he⟩
  intro g
  change L.dotQ _ (ofInt (addInt F.a (F.H.e P))) = _
  rw [ofInt_add, L.dotQ_add_right, F.axis_a, Rat.zero_add, F.H.axis_e]

theorem bridge (i : Fin k) (p : Fin 7) :
    ∃ G : Chart L W k, ∃ j q, Bridge F G i p j q := by
  obtain ⟨G, hG⟩ := F.bridges (fun _ => p)
  exact ⟨G, hG i⟩

theorem bridge_point (i : Fin k) (g : Fin 7) :
    ∃ G : Chart L W k, ∃ p j q, Bridge F G i p j q ∧ line p g = true := by
  obtain ⟨p, hp, _⟩ := line_through g g
  obtain ⟨G, j, q, hG⟩ := F.bridge i p
  exact ⟨G, p, j, q, hG, hp⟩

theorem bridge_pair (i : Fin k) (g : Fin 7) (i' : Fin k) (g' : Fin 7) :
    ∃ G : Chart L W k, ∃ p j q j' q',
      Bridge F G i p j q ∧ Bridge F G i' p j' q' ∧ line p g = true ∧ line p g' = true := by
  obtain ⟨p, hg, hg'⟩ := line_through g g'
  obtain ⟨G, hG⟩ := F.bridges (fun _ => p)
  obtain ⟨j, q, h⟩ := hG i
  obtain ⟨j', q', h'⟩ := hG i'
  exact ⟨G, p, j, q, j', q', h, h', hg, hg'⟩

end Chart

end FJ.Lattices.LongShadows.IntLattice.Frames
