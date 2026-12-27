import FJ.Lattices.LongShadows.ProjectExternal
import FJ.Lattices.LongShadows.ProjectLattice

/-!
# Single projection and the two character estimates of §5

An eligible leading form gives a genuine projected integral lattice and
both character branches. The construction also works for a nonintegral
pivot in the presence of other unit parts, as needed for repeated
projections. Only the sign flip on new unit parts uses their prior absence.
-/

namespace FJ.Lattices.LongShadows.IntLattice

variable {n m : Nat} {L : IntLattice n} {v : RatVec n} {a b w : IntVec n}

namespace AxisProjection

variable (P : L.AxisProjection v)

theorem exists_fixed (ha : L.dotQ (ofInt a) v = 0) : ∃ A, P.emb (ofInt A) = ofInt a := by
  refine (P.image _).mpr ⟨ha, a, 0, ?_⟩
  funext j
  simp [addRat, smulRat, Rat.add_zero]

theorem exists_ref (hw : L.dotQ (ofInt w) v = 1) :
    ∃ W, P.emb (ofInt W) = subRat (ofInt w) v := by
  refine (P.image _).mpr ⟨?_, w, 1, ?_⟩
  · rw [L.dotQ_sub_left, hw, P.unit, Rat.sub_self]
  · funext j
    simp only [addRat, subRat, smulRat]
    grind

/-- All conclusions of a step for any choice of projected basis. -/
theorem step (ξ : SignChar n) (ht : ξ.val P.twice = 1)
    (ha : L.ExternalFor a w) (hb : L.ExternalFor b w)
    (hab : L.dotI a b = 0) (hs : L.IsShortest (addInt (addInt a b) w))
    (hv : L.U w v) (hw : L.dotQ (ofInt w) v = 1)
    (hbits : L.AxisBits w v) (hra : L.AxisRange (addInt a w) v)
    (hrb : L.AxisRange (addInt b w) v) :
    ∃ S : L.ProjectStep a b w v ξ, S.toAxisProjection = P := by
  obtain ⟨A, hA⟩ := P.exists_fixed (L.U_orth ha.1 ha.2.1 (L.U_self a) hv)
  obtain ⟨B, hB⟩ := P.exists_fixed (L.U_orth hb.1 hb.2.1 (L.U_self b) hv)
  obtain ⟨W, hW⟩ := P.exists_ref hw
  obtain ⟨ha', hla⟩ := P.external ha hv hra hA hW
  obtain ⟨hb', hlb⟩ := P.external hb hv hrb hB hW
  have hAB : P.emb (ofInt (addInt A B)) = ofInt (addInt a b) := by
    rw [ofInt_add, ofInt_add, P.emb_add, hA, hB]
  have ho : P.M.dotI A B = 0 := by
    apply Rat.intCast_inj.mp
    rw [← P.M.dotQ_ofInt, ← P.emb_dot, hA, hB, L.dotQ_ofInt, hab]
  have hBW := P.fixed_add_ref hB hW
  exact ⟨{
    toAxisProjection := P
    A := A
    B := B
    W := W
    emb_A := hA
    emb_B := hB
    emb_W := hW
    ha := ha'
    hb := hb'
    hab := ho
    hshort := P.shortest_ref (P.fixed_add_ref hAB hW) hs
    norm := P.ref_norm hW
    loss_a := hla
    loss_b := hlb
    w_sigma := P.ordinary_order hW ha.right_shortest hbits.range
    w_bij := P.proj_lifts hW hbits
    w_surj := P.proj_surj hW hbits
    w_sum := P.ordinary_sum hW hbits.range
    χ₀ := P.descend ξ ht
    χ₁ := P.switch ξ ht
    compat := P.compatible ξ ht
    flip := P.new_unit_flip hW ξ ht
    R₀ := P.descend_deficit ξ ht hW ha.right_shortest hbits.range
    B₀ := P.descend_deficit ξ ht hBW hb.1 hrb
    R₁ := P.switch_deficit_bits ξ ht hW ha.right_shortest hbits
    B₁ := P.switch_deficit_square ξ ht hBW hb.1 hrb
  }, rfl⟩

end AxisProjection

namespace LeadingList

variable (T : L.LeadingList a b w m)

/-- Project any nonintegral eligible form, even with other unit parts present. -/
theorem project_of_nonintegral (i : Fin m) (ξ : SignChar n)
    (h₁ : T.H (smulInt 2 (unitInt i))) (h₂ : ξ.val (T.lift (smulInt 2 (unitInt i))) = 1)
    (hni : ¬ ∃ x, ofInt x = T.f i) :
    Nonempty (L.ProjectStep a b w (T.f i) ξ) := by
  obtain ⟨P⟩ := L.exists_axisProjection (T.pivot_unit h₁) (T.pivot_twice h₁) hni
  have ht : ξ.val P.twice = 1 := by
    rw [ofInt_inj (P.twice_spec.trans (T.pivot_twice h₁).symm), h₂]
  obtain ⟨S, _⟩ := P.step ξ ht T.ha T.hb T.hab T.hshort (T.f_mem i)
    ((L.dotQ_comm _ _).trans (T.f_dot_w i)) (T.axis_bits i)
    (T.pivot_range_a h₁) (T.pivot_range_b h₁)
  exact ⟨S⟩

/-- Projection and both branch estimates at an eligible index of a leading
list for a class without a unit part. -/
theorem project (i : Fin m) (ξ : SignChar n)
    (h₁ : T.H (smulInt 2 (unitInt i))) (h₂ : ξ.val (T.lift (smulInt 2 (unitInt i))) = 1)
    (hno : L.NoUnitPart w) :
    Nonempty (L.ProjectStep a b w (T.f i) ξ) :=
  T.project_of_nonintegral i ξ h₁ h₂ (T.pivot_nonintegral h₁ hno)

end LeadingList

end FJ.Lattices.LongShadows.IntLattice
