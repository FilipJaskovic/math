import FJ.Lattices.LongShadows.FramesChange

/-!
# Common axes and the intrinsic norm-four parts

A first-layer point and its companion put the shared axis in the new
span. A transversal line identifies it with a single new axis. It is
enough to use the norm-three points in each fiber to recognize the
affected norm-four part.
-/

namespace FJ.Lattices.LongShadows.IntLattice.Frames

variable {n k : Nat} {L : IntLattice n} {W : IntVec n}
variable {F G : Chart L W k} {i j : Fin k} {p q g h : Fin 7} {x : IntVec n}

namespace Chart

/-- A first-layer point with specified projection. -/
structure Point (F : Chart L W k) (i : Fin k) (g : Fin 7) (x : IntVec n) : Prop where
  first : L.FirstLayer F.a F.w x
  proj : L.projU F.w (ofInt x) = F.H.v i g

/-- The two norm-three points in a fiber determine the new direction up to sign. -/
structure Twin (F : Chart L W k) (i : Fin k) (g : Fin 7) (x : IntVec n) : Prop
    extends F.Point i g x where
  norm : L.normI x = 3

theorem point (F : Chart L W k) (i : Fin k) (g : Fin 7) : ∃ x, F.Point i g x := by
  obtain ⟨x, h, e⟩ := F.H.layerA.hit i g
  exact ⟨x, h, e⟩

namespace Point

variable (X : F.Point i g x)

include X

theorem part : L.IsPart W x := F.part_aw X.first.1

theorem dot_b : L.dotI x F.b = 0 :=
  (F.part_aw_iff.mpr X.first.1).2

theorem dot_a : L.dotI x F.a = L.normI x - 1 := by
  rw [L.dotI_comm]
  have := X.first.norm
  omega

theorem dot {z : RatVec n} (hz : L.U F.w z) :
    L.dotQ (ofInt x) z = L.dotQ (F.H.v i g) z := by
  rw [← X.proj, L.projU_dot _ hz]

theorem dot_v (j : Fin k) (h : Fin 7) :
    L.dotQ (ofInt x) (F.H.v j h) = if i = j ∧ g = h then 1 else 0 := by
  rw [X.dot (F.H.mem j h), F.H.orth]

theorem own : L.dotQ (ofInt x) (F.H.v i g) = 1 := by
  rw [X.dot (F.H.mem _ _), F.H.self]

theorem on_bridge (D : Bridge F G i p j q) (hg : line p g = true) :
    L.IsPart G.w x := by
  have ha : L.dotI x G.a = 0 := by
    apply Rat.intCast_inj.mp
    rw [← L.dotQ_ofInt, X.dot (L.U_of_part D.other_part), D.axis_other hg, Rat.intCast_zero]
  have hp := X.first.1
  unfold IsPart at hp
  rw [D.same_sum, L.dotI_add_left, L.dotI_comm G.a, ha, Int.zero_add] at hp
  exact hp

/-- The companion has the same projection, independently of its norm. -/
theorem companion : ∃ y, F.Point i g y ∧
    addRat (ofInt x) (ofInt y) = addRat (ofInt F.a) (smulRat 2 (F.H.v i g)) := by
  obtain ⟨t, ht⟩ := F.H.double i g
  have ht2 : L.normI t = 4 := by
    apply Rat.intCast_inj.mp
    rw [← L.dotQ_ofInt, ht, L.dotQ_smul_left, L.dotQ_smul_right, F.H.self, Rat.intCast_ofNat]
    grind
  have hta : L.dotI F.a t = 0 := by
    apply Rat.intCast_inj.mp
    rw [L.dotI_comm, ← L.dotQ_ofInt, ht, L.dotQ_smul_left, F.axis_a, Rat.mul_zero,
      Rat.intCast_zero]
  have htw : L.dotI t F.w = 2 := by
    apply Rat.intCast_inj.mp
    rw [← L.dotQ_ofInt, ht, L.dotQ_smul_left, F.H.dot_w, Rat.mul_one, Rat.intCast_ofNat]
  have htx : L.dotI t x = 2 := by
    apply Rat.intCast_inj.mp
    rw [L.dotI_comm, ← L.dotQ_ofInt, ht, L.dotQ_smul_right, X.own, Rat.mul_one,
      Rat.intCast_ofNat]
  let y := subInt (addInt F.a t) x
  have hy : L.dotI y F.w = 1 := by
    unfold y
    rw [L.dotI_sub_left, L.dotI_add_left, F.aw, htw, X.first.2]
    omega
  have hpart : L.IsPart (addInt F.a F.w) y := by
    unfold IsPart
    rw [L.dotI_add_left, L.dotI_comm F.w, hy]
    unfold y
    rw [L.dotI_sub_right, L.dotI_add_right, L.normI_sub, L.normI_add, L.dotI_add_left,
      hta, ht2, htx, L.dotI_comm F.a x, X.dot_a]
    change L.normI F.a + 0 - _ + 1 = _
    omega
  have hvec : ofInt y = subRat (addRat (ofInt F.a) (smulRat 2 (F.H.v i g))) (ofInt x) := by
    unfold y
    rw [ofInt_sub, ofInt_add, ht]
  refine ⟨y, ⟨⟨hpart, hy⟩, ?_⟩, ?_⟩
  · apply L.U_ext (L.projU_mem _ _) (F.H.mem i g)
    intro z hz
    rw [L.projU_dot _ hz, hvec, L.dotQ_sub_left, L.dotQ_add_left, L.dotQ_smul_left,
      L.U_orth F.short_aw F.aw (L.U_self F.a) hz, X.dot hz]
    grind
  · rw [hvec]
    funext j
    simp only [addRat, subRat]
    grind

end Point

end Chart

namespace Bridge

variable (D : Bridge F G i p j q)

include D

/-- The companion identity places the old axis in the new span. -/
theorem axis_mem (hg : line p g = true) : L.U G.w (F.H.v i g) := by
  obtain ⟨x, X⟩ := F.point i g
  obtain ⟨y, Y, he⟩ := X.companion
  have hU := L.isSubspace_U G.w
  have hx := L.U_of_part (X.on_bridge D hg)
  have hy := L.U_of_part (Y.on_bridge D hg)
  have hz := hU.add_mem hx hy
  rw [he] at hz
  have he' : smulRat (1/2) (subRat (addRat (ofInt F.a) (smulRat 2 (F.H.v i g)))
      (ofInt F.a)) = F.H.v i g := by
    funext r
    simp only [smulRat, subRat, addRat]
    grind
  rw [← he']
  exact hU.smul_mem _ (hU.sub_mem hz (L.U_of_part D.a_part))

/-- A second line through the point projects to a unit vector pairing to one
with the old axis. This identifies the individual axes along the common line. -/
theorem common_axis (hg : line p g = true) :
    ∃ h, line q h = true ∧ F.H.v i g = G.H.v j h := by
  obtain ⟨r, hr, hrg⟩ := crossing p g
  obtain ⟨u, h, hu⟩ := G.H.layerA.cover _ (D.transverse hr)
  have hv : F.H.v i g = G.H.v u h := by
    apply eq_unit (L := L) (F.H.self _ _) (G.H.self _ _)
    rw [L.dotQ_comm, ← hu, L.projU_dot _ (D.axis_mem hg), L.dotQ_comm, F.H.axis_trio,
      if_pos ⟨rfl, hrg⟩]
  have hline := F.H.axis_trio i g i p
  rw [if_pos ⟨rfl, hg⟩, hv, D.common, G.H.axis_trio] at hline
  split at hline
  · next he =>
      obtain ⟨rfl, hh⟩ := he
      exact ⟨h, hh, hv⟩
  · contradiction

/-- A point of the unchanged external family remains a point when its
axis is shared. -/
theorem transfer (hg : line p g = true) (hv : F.H.v i g = G.H.v j h)
    (X : F.swap.Twin i g x) : G.swap.Twin j h x := by
  have ha : L.dotI x G.a = 0 := by
    apply Rat.intCast_inj.mp
    rw [← L.dotQ_ofInt]
    have he := X.dot (z := ofInt G.a) (L.U_of_part D.other_part)
    change L.dotQ (ofInt x) (ofInt G.a) = L.dotQ (F.H.v i g) (ofInt G.a) at he
    rw [he, D.axis_other hg, Rat.intCast_zero]
  have hw : L.dotI x G.w = 1 := by
    have he := congrArg (L.dotI x) D.same_sum
    have hx : L.dotI x F.w = 1 := X.first.2
    have hz : L.dotI x F.a = 0 := X.dot_b
    rw [L.dotI_add_right, L.dotI_add_right, hx, hz, ha] at he
    omega
  have hp : L.FirstLayer G.swap.a G.swap.w x :=
    ⟨G.swap.part_aw_iff.mp ⟨X.part, ha⟩, hw⟩
  refine ⟨⟨hp, G.swap.H.proj_eq hp ?_⟩, X.norm⟩
  change L.dotQ (ofInt x) (G.H.v j h) = 1
  rw [← hv]
  exact X.own

theorem twin_exists (hg : line p g = true) : ∃ x, F.Twin i g x := by
  obtain ⟨h, _, hv⟩ := D.common_axis hg
  obtain ⟨r, hr, hrg⟩ := crossing q h
  have hp := D.symm.transverse hr
  refine ⟨G.H.trio j r, ⟨hp, F.H.proj_eq hp ?_⟩, G.H.trio_norm _ _⟩
  rw [hv, L.dotQ_comm, G.H.axis_trio, if_pos ⟨rfl, hrg⟩]

theorem twin_line (hg : line p g = true) (X : F.Twin i g x) :
    ∃ r, r ≠ q ∧ x = G.H.trio j r := by
  obtain ⟨u, r, he⟩ := G.H.norm_three (X.on_bridge D hg) X.norm
  have hdot : L.dotI x (F.H.trio i p) = 1 := by
    apply Rat.intCast_inj.mp
    rw [← L.dotQ_ofInt, X.dot (L.U_of_part (F.H.trio_part i p)), F.H.axis_trio,
      if_pos ⟨rfl, hg⟩, Rat.intCast_one]
  rw [D.common, he, G.H.trio_dot] at hdot
  by_cases hu : u = j
  · subst u
    exact ⟨r, fun h => by rw [if_pos rfl, if_pos h] at hdot; contradiction, he⟩
  · rw [if_neg hu] at hdot
    contradiction

theorem twin_four_dot (hg : line p g = true) (X : F.Twin i g x) :
    L.dotI x (G.H.four j q) = 2 := by
  obtain ⟨r, hr, he⟩ := D.twin_line hg X
  rw [he, L.dotI_comm, G.H.four_dot_trio, if_pos rfl, if_neg (Ne.symm hr)]

/-- Product two with the prescribed point singles out the complementary
four among all norm-four parts of the external vector. -/
theorem four_unique (hg : line p g = true) (X : F.Twin i g x) {y : IntVec n}
    (hy : L.IsPart F.a y) (hn : L.normI y = 4) (hd : L.dotI x y = 2) :
    y = G.H.four j q := by
  have hyw : L.IsPart G.w y := by
    have hsum : addInt F.a (subInt G.w F.a) = G.w := by
      funext t
      simp only [addInt, subInt]
      omega
    have hs : L.IsShortest (addInt F.a (subInt G.w F.a)) := by
      rw [hsum]
      exact G.short_w
    have h := L.part_lift_left hs ((L.isPart_iff_orth _ _).mp D.a_part) hy
    rwa [hsum] at h
  have hz : L.dotI y (G.H.trio j q) = 0 := by
    rw [← D.common]
    exact L.parts_orth F.short_aw F.aw hy (F.H.trio_part _ _)
  obtain ⟨u, t, e⟩ := G.H.norm_four hyw hn
  obtain ⟨r, _, ex⟩ := D.twin_line hg X
  rw [L.dotI_comm, ex, e, G.H.four_dot_trio] at hd
  by_cases hu : u = j
  · subst u
    rw [e, G.H.four_dot_trio, if_pos rfl] at hz
    by_cases ht : t = q
    · rwa [ht] at e
    · rw [if_neg ht] at hz
      contradiction
  · rw [if_neg hu] at hd
    contradiction

end Bridge

namespace Chart

theorem twin_exists (F : Chart L W k) (i : Fin k) (g : Fin 7) :
    ∃ x, F.Twin i g x := by
  obtain ⟨G, _, _, _, D, hg⟩ := F.bridge_point i g
  exact D.twin_exists hg

private theorem base_exists (F : Chart L W k) (i : Fin k) :
    ∃ y, ∀ (G : Chart L W k) p j q, Bridge F G i p j q → y = G.H.four j q := by
  obtain ⟨G, j, q, D⟩ := F.bridge i 0
  refine ⟨G.H.four j q, ?_⟩
  intro G' p' j' q' D'
  obtain ⟨g, hg, hg'⟩ := common_point 0 p'
  obtain ⟨x, X⟩ := D.twin_exists hg
  exact D'.four_unique hg' X D.symm.four_part (G.H.four_norm j q) (D.twin_four_dot hg X)

/-- The affected norm-four part is independent of every choice of lines. -/
noncomputable def base (F : Chart L W k) (i : Fin k) : IntVec n :=
  Classical.choose (F.base_exists i)

end Chart

theorem Bridge.base (D : Bridge F G i p j q) : F.base i = G.H.four j q :=
  Classical.choose_spec (F.base_exists i) G p j q D

namespace Chart

theorem base_part (F : Chart L W k) (i : Fin k) : L.IsPart F.a (F.base i) := by
  obtain ⟨G, _, _, D⟩ := F.bridge i 0
  rw [D.base]
  exact D.symm.four_part

theorem base_norm (F : Chart L W k) (i : Fin k) : L.normI (F.base i) = 4 := by
  obtain ⟨G, _, _, D⟩ := F.bridge i 0
  rw [D.base, G.H.four_norm]

theorem base_dot (F : Chart L W k) (i j : Fin k) :
    L.dotI (F.base i) (F.base j) = if i = j then 4 else 0 := by
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl]
    exact F.base_norm i
  obtain ⟨G, hG⟩ := F.bridges (fun _ => 0)
  obtain ⟨u, p, D⟩ := hG i
  obtain ⟨v, q, D'⟩ := hG j
  rw [if_neg hij, D.base, D'.base, G.H.four_other (D.different D' hij)]

theorem base_other (F : Chart L W k) (i j : Fin k) :
    L.dotI (F.base i) (F.swap.base j) = 0 :=
  L.parts_orth F.short_ab F.ab (F.base_part i) (F.swap.base_part j)

namespace Twin

open Classical

variable (X : F.Twin i g x)

include X

theorem own_base : L.dotI x (F.base i) = 2 := by
  obtain ⟨G, _, _, _, D, hg⟩ := F.bridge_point i g
  rw [D.base, D.twin_four_dot hg X]

theorem base_unique {y : IntVec n} (hy : L.IsPart F.a y) (hn : L.normI y = 4)
    (hd : L.dotI x y = 2) : y = F.base i := by
  obtain ⟨G, _, _, _, D, hg⟩ := F.bridge_point i g
  rw [D.base]
  exact D.four_unique hg X hy hn hd

theorem base_dot (j : Fin k) : L.dotI x (F.base j) = if i = j then 2 else 0 := by
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl, X.own_base]
  obtain ⟨G, _, _, _, _, _, D, D', hg, _⟩ := F.bridge_pair i g j g
  obtain ⟨_, _, he⟩ := D.twin_line hg X
  rw [if_neg hij, D'.base, he, L.dotI_comm, G.H.four_dot_trio,
    if_neg (Ne.symm (D.different D' hij))]

theorem base_other (j : Fin k) : L.dotI x (F.swap.base j) = 0 :=
  L.parts_orth F.short_aw_b F.aw_b X.first.1 (F.swap.base_part j)

/-- Simultaneous changes of partition compute the products of any two twins. -/
theorem dot_twin {y : IntVec n} (Y : F.Twin j h y) :
    L.dotI x y = if i = j then if x = y then 3 else 1 else 0 := by
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl]
    by_cases hxy : x = y
    · subst y
      rw [if_pos rfl]
      exact X.norm
    obtain ⟨p, hg, hh⟩ := line_through g h
    obtain ⟨G, u, q, D⟩ := F.bridge i p
    obtain ⟨r, _, ex⟩ := D.twin_line hg X
    obtain ⟨s, _, ey⟩ := D.twin_line hh Y
    have hrs : r ≠ s := fun hrs => hxy (ex.trans ((congrArg (G.H.trio u) hrs).trans ey.symm))
    rw [if_neg hxy, ex, ey, G.H.trio_dot, if_pos rfl, if_neg hrs]
  obtain ⟨G, _, _, _, _, _, D, D', hg, hh⟩ := F.bridge_pair i g j h
  obtain ⟨_, _, ex⟩ := D.twin_line hg X
  obtain ⟨_, _, ey⟩ := D'.twin_line hh Y
  rw [if_neg hij, ex, ey, G.H.trio_dot, if_neg (D.different D' hij)]

/-- In a chart retaining both positions, the first point is a part of the
new seven and the second still projects to its old axis. -/
theorem dot_cross {y : IntVec n} (Y : F.swap.Twin j h y) :
    L.dotI x y = if i = j ∧ g = h then 1 else 0 := by
  obtain ⟨G, _, _, _, u, _, D, D', hg, hh⟩ := F.bridge_pair i g j h
  obtain ⟨r, _, hv⟩ := D'.common_axis hh
  have Y' := D'.transfer hh hv Y
  have hmem := L.U_of_part (X.on_bridge D hg)
  have he : L.dotQ (ofInt y) (ofInt x) = L.dotQ (G.H.v u r) (ofInt x) :=
    Y'.dot hmem
  apply Rat.intCast_inj.mp
  rw [L.dotI_comm, ← L.dotQ_ofInt, he, ← hv, L.dotQ_comm, X.dot_v]
  split <;> rfl

end Twin

end Chart

/-- The unchanged external family assigns the same norm-four part to the
common line in both charts. -/
theorem Bridge.other_base (D : Bridge F G i p j q) : F.swap.base i = G.swap.base j := by
  obtain ⟨g, hg⟩ := line_point p
  obtain ⟨h, _, hv⟩ := D.common_axis hg
  obtain ⟨x, X⟩ := F.swap.twin_exists i g
  have Y := D.transfer hg hv X
  apply Y.base_unique _ (F.swap.base_norm i) X.own_base
  change L.IsPart G.b (F.swap.base i)
  rw [← D.b]
  exact F.swap.base_part i

end FJ.Lattices.LongShadows.IntLattice.Frames
