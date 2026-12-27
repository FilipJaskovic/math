import FJ.Lattices.LongShadows.FramesSpan

/-!
# Lifting a pure half mask

Hold one new norm-three point fixed while changing all the original
lines through its block. Repeated first-layer tests determine its
absolute coordinates on every direction of the eight.
-/

namespace FJ.Lattices.LongShadows.IntLattice.Frames

variable {n k : Nat} {L : IntLattice n} {W : IntVec n}
variable {F G : Chart L W k} {i j : Fin k} {p q g h : Fin 7} {x : IntVec n}

namespace Chart

/-- A pure half mask, with the indicated central coordinate on the other eight. -/
structure Half (F : Chart L W k) (i : Fin k) (x : IntVec n) : Prop where
  part : L.IsPart W x
  center : L.dotQ (ofInt x) (F.center i) = 1/2
  dir : ∀ g, SignedHalf (L.dotQ (ofInt x) (F.d i g))
  other : L.dotQ (ofInt x) (F.swap.center i) = 1
  residual : F.InEight i (subRat (ofInt x) (F.swap.center i))

namespace Half

variable (X : F.Half i x)

include X

theorem exterior : F.Exterior i (ofInt x) := by
  intro U hU h0 hd h0' _
  exact of_sub_mem hU (X.residual U hU h0 hd) h0'

theorem axis (g : Fin 7) : L.dotQ (ofInt x) (F.H.v i g) = 0 := X.exterior.axis g

theorem other_dir (g : Fin 7) : L.dotQ (ofInt x) (F.swap.d i g) = 0 := by
  have hc : L.dotQ (F.center i) (F.swap.d i g) = 0 := by
    rw [L.dotQ_comm]
    exact F.swap.d_other i g i
  have hz := X.residual.orth hc (fun h => F.d_cross i h i g)
  rw [L.dotQ_sub_left, L.dotQ_comm (F.swap.center i), F.swap.d_center] at hz
  grind

end Half

end Chart

namespace Bridge

variable (D : Bridge F G i p j q)

include D

theorem center : F.center i = smulRat (1/2) (ofInt (G.H.four j q)) := by
  rw [Chart.center, D.base]

theorem other_center : F.swap.center i = G.swap.center j := by
  rw [Chart.center, Chart.center, D.other_base]

theorem center_mem : L.U G.w (F.center i) := by
  rw [D.center]
  exact (L.isSubspace_U G.w).smul_mem _ (L.U_of_part (G.H.four_part j q))

theorem d_mem (hg : line p g = true) : L.U G.w (F.d i g) := by
  have hU := L.isSubspace_U G.w
  have hx := (F.twin_spec i g).on_bridge D hg
  exact hU.sub_mem (hU.sub_mem (L.U_of_part hx) (D.axis_mem hg)) D.center_mem

/-- Any part supported on the original two external pieces and pairing
to one with the first piece survives every change of line. -/
theorem retest (hp : L.IsPart W x) (hw : L.dotI x F.w = 0) (ha : L.dotI x F.a = 1) :
    L.FirstLayer G.b G.w x := by
  have hx := F.part_ab_iff.mp ⟨hp, hw⟩
  have hxa := L.parts_orth F.short_ab_w F.ab_w hx D.other_part
  refine ⟨G.swap.part_aw_iff.mp ⟨hp, hxa⟩, ?_⟩
  have he := congrArg (L.dotI x) D.same_sum
  rw [L.dotI_add_right, L.dotI_add_right, ha, hw, hxa] at he
  omega

theorem outside_center (hh : line q h = false) :
    L.dotQ (G.H.v j h) (F.center i) = 1/2 := by
  rw [D.center, L.dotQ_smul_right, G.H.axis_four, if_pos ⟨rfl, hh⟩, Rat.mul_one]

theorem outside_a (hh : line q h = false) :
    L.dotQ (G.H.v j h) (ofInt F.a) = 1 := by
  have he := congrArg (fun z => L.dotQ (G.H.v j h) (ofInt z)) D.same_sum
  simp only [ofInt_add, L.dotQ_add_right, D.other_cut, hh, G.axis_a, G.H.dot_w,
    Bool.false_eq_true, ↓reduceIte] at he
  grind

theorem outside_point (hh : line q h = false) (X : G.swap.Twin j h x) :
    L.dotI x F.a = 1 ∧ L.dotI x F.w = 0 := by
  have he : L.dotQ (ofInt x) (ofInt F.a) = L.dotQ (G.H.v j h) (ofInt F.a) := by
    have hu := L.U_of_part D.a_part
    exact X.dot hu
  rw [D.outside_a hh, L.dotQ_ofInt] at he
  have ha : L.dotI x F.a = 1 := Rat.intCast_inj.mp he
  have hw : L.dotI x G.w = 1 := X.first.2
  have hg : L.dotI x G.a = 0 := X.dot_b
  have hsum := congrArg (L.dotI x) D.same_sum
  rw [L.dotI_add_right, L.dotI_add_right, ha, hw, hg] at hsum
  exact ⟨ha, by omega⟩

end Bridge

namespace Chart

/-- For each direction use a chart whose common line contains that point. -/
theorem retest_all (F : Chart L W k) (i : Fin k) {x : IntVec n} (hp : L.IsPart W x)
    (hw : L.dotI x F.w = 0) (ha : L.dotI x F.a = 1)
    (hc : L.dotQ (ofInt x) (F.center i) = 1/2) (g : Fin 7) :
    SignedHalf (L.dotQ (ofInt x) (F.d i g)) := by
  obtain ⟨G, _, _, _, D, hg⟩ := F.bridge_point i g
  have hy := (F.twin_spec i g).on_bridge D hg
  have ht := (D.retest hp hw ha).part_dot G.extB hy
  have hv := L.U_orth F.short_ab_w F.ab_w (L.U_of_part (F.part_ab_iff.mp ⟨hp, hw⟩))
    (F.H.mem i g)
  rw [d, offset, L.dotQ_sub_right, L.dotQ_sub_right, L.dotQ_ofInt, hc, hv]
  rcases ht with ht | ht
  · right
    rw [ht, Rat.intCast_zero]
    grind
  · left
    rw [ht, Rat.intCast_one]
    grind

theorem half_of_coordinates (F : Chart L W k) (i : Fin k) (x : IntVec n)
    (hp : L.IsPart W x) (hn : L.normI x = 3)
    (hc : L.dotQ (ofInt x) (F.center i) = 1/2)
    (hd : ∀ g, SignedHalf (L.dotQ (ofInt x) (F.d i g)))
    (hb : L.dotQ (ofInt x) (F.swap.center i) = 1) : F.Half i x := by
  refine ⟨hp, hc, hd, hb, F.inEight_of_half i (fun _ => true) _ ?_ ?_ ?_⟩
  · rw [L.dotQ_sub_left, L.dotQ_sub_right, L.dotQ_sub_right, L.dotQ_ofInt, show L.dotI x x = 3 from hn,
      hb, F.swap.center_dot, if_pos rfl, L.dotQ_comm (F.swap.center i), hb,
      show wt (fun _ => true) = 7 by decide]
    simp only [Rat.intCast_ofNat]
    grind
  · rw [L.dotQ_sub_left, hc, L.dotQ_comm, F.center_other]
    grind
  · intro g _
    rw [L.dotQ_sub_left, L.dotQ_comm (F.swap.center i), F.d_other]
    have := hd g
    unfold SignedHalf at *
    grind

end Chart

namespace Bridge

variable (D : Bridge F G i p j q)

include D

/-- Each new axis off the line supplies a pure half mask in the old block. -/
theorem half (hh : line q h = false) (X : G.swap.Twin j h x) : F.Half i x := by
  obtain ⟨ha, hw⟩ := D.outside_point hh X
  have hc : L.dotQ (ofInt x) (F.center i) = 1/2 := by
    have he : L.dotQ (ofInt x) (F.center i) = L.dotQ (G.H.v j h) (F.center i) :=
      X.dot D.center_mem
    exact he.trans (D.outside_center hh)
  have hc' : L.dotQ (ofInt x) (F.swap.center i) = 1 := by
    rw [D.other_center, X.center_dot, if_pos rfl]
  exact F.half_of_coordinates i x X.part X.norm hc (F.retest_all i X.part hw ha hc) hc'

/-- The four coordinates indexed by zero and the old line already
exhaust the norm of the new axis. -/
theorem outside_span (hh : line q h = false) : F.InEight i (G.H.v j h) := by
  apply F.inEight_of_half i (line p)
  · rw [G.H.self, wt_line, Rat.intCast_ofNat]
    grind
  · exact D.outside_center hh
  intro g hg
  have X := G.swap.twin_spec j h
  have he : L.dotQ (ofInt (G.swap.twin j h)) (F.d i g) = L.dotQ (G.H.v j h) (F.d i g) :=
    X.dot (D.d_mem hg)
  rw [← he]
  exact (D.half hh X).dir g

/-- The second eight in the changed chart lies entirely in the original
two eights. On the common line its directions agree up to sign. -/
theorem other_dir (h : Fin 7) : F.Exterior i (G.swap.d j h) := by
  have X := G.swap.twin_spec j h
  cases hh : line q h with
  | false =>
    have hsub := (D.half hh X).residual.sub (D.outside_span hh)
    have he : G.swap.d j h = subRat
        (subRat (ofInt (G.swap.twin j h)) (F.swap.center i)) (G.H.v j h) := by
      rw [D.other_center]
      change subRat (subRat (ofInt (G.swap.twin j h)) (G.H.v j h)) (G.swap.center j) = _
      funext t
      simp only [subRat]
      grind
    rw [he]
    exact hsub.exterior
  | true =>
    obtain ⟨g, _, hv⟩ := D.symm.common_axis hh
    have Y := D.symm.transfer hh hv X
    have he : G.swap.d j h = F.swap.offset i g (G.swap.twin j h) := by
      change subRat (subRat (ofInt (G.swap.twin j h)) (G.H.v j h)) (G.swap.center j) =
        subRat (subRat (ofInt (G.swap.twin j h)) (F.H.v i g)) (F.swap.center i)
      rw [D.other_center, hv]
    intro U hU _ _ _ hd
    rw [he]
    rcases Y.offset_sign with hs | hs
    · rw [hs]
      exact hd g
    · rw [hs]
      exact hU.smul_mem _ (hd g)

theorem other_span {z : RatVec n} (hz : G.swap.InEight j z) : F.Exterior i z := by
  intro U hU h0 hd h0' hd'
  apply hz U hU
  · rwa [← D.other_center]
  · exact fun g => D.other_dir g U hU h0 hd h0' hd'

end Bridge

theorem Chart.half (F : Chart L W k) (i : Fin k) : ∃ x, F.Half i x := by
  obtain ⟨G, j, q, D⟩ := F.bridge i 0
  obtain ⟨h, hh⟩ := outside_point q
  exact ⟨_, D.half hh (G.swap.twin_spec j h)⟩

namespace Chart

/-- A mask with prescribed first parameter. Its projection to the old
seven is half the sum of the four positions off the chosen line. -/
structure Plane (F : Chart L W k) (i : Fin k) (p : Fin 7) (x : IntVec n) : Prop where
  part : L.IsPart W x
  residual : F.Exterior i (subRat (ofInt x) (smulRat (1/2) (ofInt (F.H.four i p))))

theorem Plane.axis (X : F.Plane i p x) (g : Fin 7) :
    L.dotQ (ofInt x) (F.H.v i g) = if line p g then 0 else 1/2 := by
  have he := X.residual.axis g
  rw [L.dotQ_sub_left, L.dotQ_smul_left, L.dotQ_comm (ofInt (F.H.four i p)),
    F.H.axis_four] at he
  cases hg : line p g <;> simp [hg] at he <;> grind

/-- Apply the pure half-mask construction again with the two external
pieces interchanged in the new partition. -/
theorem plane (F : Chart L W k) (i : Fin k) (p : Fin 7) : ∃ x, F.Plane i p x := by
  obtain ⟨G, j, q, D⟩ := F.bridge i p
  obtain ⟨x, X⟩ := G.swap.half j
  refine ⟨x, X.part, ?_⟩
  have he : F.Exterior i (subRat (ofInt x) (G.center j)) := D.other_span X.residual
  rw [D.symm.center] at he
  exact he

end Chart

end FJ.Lattices.LongShadows.IntLattice.Frames
