import FJ.Lattices.LongShadows.AxisExtend

/-!
# Surviving positions and newly integral axes

A current leading list is indexed independently of the original positions.
The tracking relation relates the two sets of positions by equality of
the corresponding vectors. Its two directions are inverse by injectivity.
-/
namespace FJ.Lattices.LongShadows.IntLattice.AxisMap

variable {m n r s : Nat} {L : IntLattice n} {J : IntVec m → Prop}
  {a b w : IntVec n} {ξ : SignChar n}

/-- Exactly the positions outside the current subgroup remain on the list. -/
structure Tracks (A : AxisMap L J) (T : L.LeadingList a b w r) : Prop where
  locate : ∀ i, ¬J (unitInt i) → ∃ j, T.f j = A.F (unitInt i)
  source : ∀ j, ∃ i, ¬J (unitInt i) ∧ T.f j = A.F (unitInt i)

namespace Tracks

theorem initial (T : L.LeadingList a b w m) (hno : L.NoUnitPart w)
    (ho : T.Orthonormal) : (T.initialMap ho).Tracks T where
  locate := fun i _ => ⟨i, (T.F_unit i).symm⟩
  source := fun i => ⟨i, T.H_not_unit hno i, (T.F_unit i).symm⟩

variable {T : L.LeadingList a b w r} {A : AxisMap L J} (h : A.Tracks T)

include h in
theorem ortho : T.Orthonormal := by
  intro j k
  obtain ⟨i, hi, he⟩ := h.source j
  obtain ⟨l, hl, hf⟩ := h.source k
  by_cases hjk : j = k
  · rw [if_pos hjk, hjk, hf, A.norm hl]
  · have hne : i ≠ l := by
      intro hil
      rw [hil] at he
      exact hjk (T.f_inj (he.trans hf.symm))
    rw [if_neg hjk, he, hf, A.orth hl hne]

include h in
theorem empty_iff : r = 0 ↔ ∀ i, J (unitInt i) := by
  constructor
  · intro hr i
    apply Classical.byContradiction
    intro hi
    obtain ⟨j, _⟩ := h.locate _ hi
    have := j.isLt
    omega
  · intro hf
    by_cases hr : r = 0
    · exact hr
    obtain ⟨i, hi, _⟩ := h.source ⟨0, by omega⟩
    exact (hi (hf i)).elim

variable {i : Fin m} {p : Fin r} (hi : ¬J (unitInt i)) (he : T.f p = A.F (unitInt i))

include h he in
theorem double_iff :
    T.H (smulInt 2 (unitInt p)) ↔ J (smulInt 2 (unitInt i)) := by
  rw [T.H_iff_integral h.ortho, A.integral, T.F_smul, A.smul, T.F_unit, he]

include he in
theorem double_sign (ξ : SignChar n) (ht : T.H (smulInt 2 (unitInt p))) :
    A.sign ξ (smulInt 2 (unitInt i)) = ξ.val (T.lift (smulInt 2 (unitInt p))) :=
  A.sign_at_double ξ (by rw [T.pivot_twice ht, he])

variable (P : L.ProjectStep a b w (T.f p) ξ)
  {S : P.M.LeadingList P.A P.B P.residual s}

include h hi he

/-- After the winning step, the new list is indexed by the complement
of the enlarged subgroup. -/
theorem after (rem : T.Removal p P S) : (A.after hi he P).Tracks S where
  locate := by
    intro j hj
    have hj₀ : ¬J (unitInt j) := fun hmem => hj (Or.inl hmem)
    obtain ⟨q, hq⟩ := h.locate j hj₀
    have hne : q ≠ p := by
      intro hqp
      rw [hqp] at hq
      have hji := A.inj hj₀ (hq.symm.trans he)
      exact hj (hji.symm ▸ labelJoin_pivot A.subgroup i)
    apply (rem.forms _).mpr
    refine ⟨⟨q, hne, by rw [hq, A.after_F]⟩, ?_⟩
    rintro ⟨u, _, hu⟩
    exact hj (((A.after hi he P).integral _).mpr ⟨u, hu⟩)
  source := by
    intro q
    obtain ⟨⟨l, hlp, hl⟩, _⟩ := (rem.forms _).mp ⟨q, rfl⟩
    obtain ⟨j, hj, hjl⟩ := h.source l
    have hne : j ≠ i := by
      intro hji
      rw [hji] at hjl
      exact hlp (T.f_inj (hjl.trans he.symm))
    rw [hjl] at hl
    refine ⟨j, ?_, hl.symm⟩
    intro hmem
    obtain ⟨u, hu⟩ := ((A.after hi he P).integral _).mp hmem
    have heq : ofInt u = S.f q := hu.trans hl
    have hn : P.M.dotQ (S.f q) (S.f q) = 1 := by
      rw [← hl, P.proj_dot_emb, A.emb_proj_other hi he P.toAxisProjection hne]
      exact A.norm hj
    have hu' := S.integral_active hn heq
    obtain ⟨hp, ht⟩ := P.M.mem_activeUnits.mp hu'
    exact P.residual_noUnit u hp ht

/-- Every new unit comes from another member of the pivot coset. -/
theorem unit_source (rem : T.Removal p P S) {t : IntVec P.r} (ht : t ∈ P.M.activeUnits P.W) :
    ∃ j, J (subInt (unitInt j) (unitInt i)) ∧ j ≠ i ∧ P.proj (A.F (unitInt j)) = ofInt t := by
  obtain ⟨q, hqp, hq⟩ := rem.units t ht
  obtain ⟨j, hj, hjq⟩ := h.source q
  rw [hjq] at hq
  have hj' := (A.projected_integral hi he P.toAxisProjection _).mpr ⟨t, hq.symm⟩
  refine ⟨j, hj'.resolve_left hj, ?_, hq⟩
  intro hji
  rw [hji] at hjq
  exact hqp (T.f_inj (hjq.trans he.symm))

/-- Conversely every other member of the pivot coset becomes a unit. -/
theorem coset_unit {j : Fin m} (hj : ¬J (unitInt j))
    (hji : J (subInt (unitInt j) (unitInt i))) (hne : j ≠ i) :
    ∃ t ∈ P.M.activeUnits P.W, P.proj (A.F (unitInt j)) = ofInt t := by
  obtain ⟨t, ht⟩ := (A.projected_integral hi he P.toAxisProjection _).mp (Or.inr hji)
  have hemb : P.emb (ofInt t) = A.F (unitInt j) := by
    rw [ht, A.emb_proj_other hi he P.toAxisProjection hne]
  have hn : P.M.normI t = 1 := by
    apply Rat.intCast_inj.mp
    rw [← P.M.dotQ_ofInt, ← P.emb_dot, hemb, A.norm hj]
    rfl
  refine ⟨t, P.M.mem_activeUnits.mpr ⟨?_, hn⟩, ht.symm⟩
  obtain ⟨q, hq⟩ := h.locate _ hj
  apply Rat.intCast_inj.mp
  rw [P.M.dotI_comm, ← P.M.dotQ_ofInt, ← P.emb_dot, hemb,
    P.emb_W, L.dotQ_sub_right, hn, he, A.orth hi hne, ← hq, T.f_dot_w]
  grind

end Tracks
end FJ.Lattices.LongShadows.IntLattice.AxisMap
