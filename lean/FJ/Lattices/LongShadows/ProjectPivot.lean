import FJ.Lattices.LongShadows.ProjectMap
import FJ.Lattices.LongShadows.FacesDefs
import FJ.Lattices.LongShadows.LayerRestriction

/-!
# Coordinates of an eligible axis

A relation on twice one generator forces unit length and orthogonality
to the other forms. A second first-layer point bounds coordinates on
the larger classes, where half-integral parts may occur.
-/

namespace FJ.Lattices.LongShadows.IntLattice

variable {n m : Nat} {L : IntLattice n} {v : RatVec n}
variable {a b w p q t : IntVec n}

/-- Allowed coordinates on the parts of a larger class. -/
def AxisRange (L : IntLattice n) (z : IntVec n) (v : RatVec n) : Prop :=
  ∀ p, L.IsPart z p →
    L.dotQ (ofInt p) v = 0 ∨ L.dotQ (ofInt p) v = 1 / 2 ∨ L.dotQ (ofInt p) v = 1

/-- On the smaller class all parts have integral coordinates. -/
def AxisBits (L : IntLattice n) (z : IntVec n) (v : RatVec n) : Prop :=
  ∀ p, L.IsPart z p → L.dotQ (ofInt p) v = 0 ∨ L.dotQ (ofInt p) v = 1

theorem AxisBits.range (h : L.AxisBits w v) : L.AxisRange w v :=
  fun p hp => (h p hp).imp_right Or.inr

namespace LeadingList

variable (T : L.LeadingList a b w m) {i : Fin m}

theorem pivot_twice (h : T.H (smulInt 2 (unitInt i))) :
    ofInt (T.lift (smulInt 2 (unitInt i))) = smulRat 2 (T.f i) := by
  rw [T.lift_spec h, T.F_smul, T.F_unit]
  rfl

theorem pivot_dot (h : T.H (smulInt 2 (unitInt i))) (j : Fin m) :
    L.dotQ (T.f j) (T.f i) = if j = i then 1 else 0 := by
  have he := h.2 j
  rw [T.F_smul, T.F_unit, L.dotQ_smul_right, smulInt, unitInt] at he
  by_cases hj : j = i <;> simp [hj] at he ⊢ <;> grind

theorem pivot_unit (h : T.H (smulInt 2 (unitInt i))) : L.dotQ (T.f i) (T.f i) = 1 := by
  rw [T.pivot_dot h, if_pos rfl]

theorem pivot_nonintegral (h : T.H (smulInt 2 (unitInt i))) (hno : L.NoUnitPart w) :
    ¬ ∃ x, ofInt x = T.f i := by
  rintro ⟨x, hx⟩
  apply T.H_not_unit hno i
  refine ⟨⟨x, by rw [hx, T.F_unit]⟩, fun j => ?_⟩
  rw [T.F_unit, T.pivot_dot h, unitInt]
  by_cases hj : j = i <;> simp [hj]

theorem axis_bits (i : Fin m) : L.AxisBits w (T.f i) := by
  intro p hp
  rw [L.dotQ_comm, ← T.p_dot i (L.U_of_part hp), L.dotQ_ofInt]
  rcases (T.p_first i).part_dot T.ha hp with h | h <;> simp [h]

end LeadingList

/-- The extra point needed to control the half-integral coordinates. -/
theorem FirstLayer.companion (hq : L.FirstLayer b w q) (hb : L.ExternalFor b w)
    (hproj : L.projU w (ofInt q) = v) (hv : L.dotQ v v = 1)
    (ht : ofInt t = smulRat 2 v) :
    L.FirstLayer b w (subInt (addInt b t) q) := by
  have hm : L.U w v := hproj ▸ L.projU_mem _ _
  have hbv := L.U_orth hb.1 hb.2.1 (L.U_self b) hm
  have hvw := L.projU_dot (ofInt q) (L.U_self w)
  rw [hproj, L.dotQ_ofInt, hq.2] at hvw
  have hqv := L.projU_dot (ofInt q) hm
  rw [hproj, hv] at hqv
  have hbt : L.dotI b t = 0 := by
    apply Rat.intCast_inj.mp
    rw [← L.dotQ_ofInt, ht, L.dotQ_smul_right, hbv]
    grind
  have htw : L.dotI t w = 2 := by
    apply Rat.intCast_inj.mp
    rw [← L.dotQ_ofInt, ht, L.dotQ_smul_left, hvw]
    grind
  have htq : L.dotI t q = 2 := by
    apply Rat.intCast_inj.mp
    rw [L.dotI_comm, ← L.dotQ_ofInt, ht, L.dotQ_smul_right, ← hqv]
    grind
  have htt : L.normI t = 4 := by
    apply Rat.intCast_inj.mp
    rw [← L.dotQ_ofInt, ht, L.dotQ_smul_left, L.dotQ_smul_right, hv]
    grind
  have hh : L.dotI (subInt (addInt b t) q) w = 1 := by
    rw [L.dotI_sub_left, L.dotI_add_left, hb.2.1, htw, hq.2]
    rfl
  refine ⟨?_, hh⟩
  unfold IsPart
  rw [L.dotI_add_left, L.dotI_comm w _, hh, L.dotI_sub_right, L.dotI_add_right,
    L.normI_sub, L.normI_add, L.dotI_add_left, hbt, htq, htt, hq.norm]
  change L.normI b + 0 - L.dotI b q + 1 = _
  omega

/-- Each of the two first-layer points contributes a bit to twice the
coordinate of an arbitrary part. -/
theorem axis_range (L : IntLattice n) (hs : L.IsShortest (addInt (addInt a b) w))
    (hab : L.dotI a b = 0) (ha : L.ExternalFor a w) (hb : L.ExternalFor b w)
    (hq : L.FirstLayer b w q) (hproj : L.projU w (ofInt q) = v)
    (hv : L.dotQ v v = 1) (ht : ofInt t = smulRat 2 v) :
    L.AxisRange (addInt a w) v := by
  intro p hp
  have hs₁ : L.IsShortest (addInt (addInt a w) b) := by
    rw [show addInt (addInt a w) b = addInt (addInt a b) w by
      funext j; simp only [addInt]; omega]
    exact hs
  have hs₂ : L.IsShortest (addInt a (addInt b w)) := by
    rw [show addInt a (addInt b w) = addInt (addInt a b) w by
      funext j; simp only [addInt]; omega]
    exact hs
  have h₁ : L.dotI (addInt a w) b = 0 := by
    rw [L.dotI_add_left, hab, L.dotI_comm w b, hb.2.1]
    rfl
  have h₂ : L.dotI a (addInt b w) = 0 := by
    rw [L.dotI_add_right, hab, ha.2.1]
    rfl
  have hpb := L.dotI_part_orth hs₁ h₁ hp
  have hbit : ∀ r, L.FirstLayer b w r → L.dotI p r = 0 ∨ L.dotI p r = 1 := by
    intro r hr
    have har := L.dotI_orth_part hs₂ h₂ hr.1
    have hr' := L.part_lift_right hs₂ h₂ hr.1
    rw [show addInt a (addInt b w) = addInt (addInt a w) b by
      funext j; simp only [addInt]; omega] at hr'
    have hpos := L.parts_dot_nonneg hs₁ (L.part_lift_left hs₁ h₁ hp) hr'
    have hneg := L.parts_dot_nonneg hs₁
      (L.part_lift_left hs₁ h₁ (L.isPart_complement hp)) hr'
    rw [L.dotI_sub_left, L.dotI_add_left, har, L.dotI_comm w r, hr.2] at hneg
    omega
  have hq' := hbit _ (hq.companion hb hproj hv ht)
  rw [L.dotI_sub_right, L.dotI_add_right, hpb] at hq'
  have := hbit q hq
  have hcoords : L.dotI p t = 0 ∨ L.dotI p t = 1 ∨ L.dotI p t = 2 := by omega
  have he : 2 * L.dotQ (ofInt p) v = (L.dotI p t : Rat) := by
    rw [← L.dotQ_ofInt, ht, L.dotQ_smul_right]
  rcases hcoords with h | h | h <;> rw [h] at he <;> grind

namespace LeadingList

variable (T : L.LeadingList a b w m) {i : Fin m}

theorem pivot_range_a (h : T.H (smulInt 2 (unitInt i))) : L.AxisRange (addInt a w) (T.f i) :=
  L.axis_range T.hshort T.hab T.ha T.hb (T.q_first i) (T.q_proj i)
    (T.pivot_unit h) (T.pivot_twice h)

theorem pivot_range_b (h : T.H (smulInt 2 (unitInt i))) : L.AxisRange (addInt b w) (T.f i) := by
  have hs : L.IsShortest (addInt (addInt b a) w) := by
    rw [show addInt b a = addInt a b by funext j; simp only [addInt]; omega]
    exact T.hshort
  exact L.axis_range hs ((L.dotI_comm b a).trans T.hab) T.hb T.ha (T.p_first i) (T.p_proj i)
    (T.pivot_unit h) (T.pivot_twice h)

end LeadingList

end FJ.Lattices.LongShadows.IntLattice
