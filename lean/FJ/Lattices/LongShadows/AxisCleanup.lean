import FJ.Lattices.LongShadows.AxisProject
import FJ.Lattices.LongShadows.AxisUnit
import FJ.Lattices.LongShadows.ProjectPivot

/-!
# Tracking all forms through a step

Removing the pivot and then the active units deletes actual entries of the
list. Orthogonality of the shorter list suffices for orthogonality of the
original one. We also retain the exact description of the deleted entries
for the subsequent analysis of label cosets.
-/
namespace FJ.Lattices.LongShadows.IntLattice.LeadingList

variable {n m s : Nat} {L : IntLattice n} {a b w : IntVec n}
  {ξ : SignChar n}

abbrev Orthonormal (T : L.LeadingList a b w m) : Prop :=
  ∀ i j, L.dotQ (T.f i) (T.f j) = if i = j then 1 else 0

theorem integral_active (T : L.LeadingList a b w m) {i : Fin m}
    (hu : L.dotQ (T.f i) (T.f i) = 1) {t : IntVec n} (he : ofInt t = T.f i) :
    t ∈ L.activeUnits w := by
  have hn : L.normI t = 1 := by
    apply Rat.intCast_inj.mp
    rw [← L.dotQ_ofInt, he, hu]
    rfl
  refine L.mem_activeUnits.mpr ⟨?_, hn⟩
  apply Rat.intCast_inj.mp
  rw [L.dotI_comm, ← L.dotQ_ofInt, he, T.f_dot_w, hn]
  rfl

private theorem reinsert (T : L.LeadingList a b w (m+1)) (i : Fin (m+1))
    (hi : ∀ j, L.dotQ (T.f j) (T.f i) = if j = i then 1 else 0)
    (hrem : ∀ j k, L.dotQ (T.f (finSuccAbove i j)) (T.f (finSuccAbove i k)) =
      if j = k then 1 else 0) : T.Orthonormal := by
  intro j k
  by_cases hk : k = i
  · subst k
    exact hi j
  by_cases hj : j = i
  · subst j
    rw [L.dotQ_comm, hi, if_neg hk, if_neg (Ne.symm hk)]
  obtain ⟨j', rfl⟩ := axis_skip_surj hj
  obtain ⟨k', rfl⟩ := axis_skip_surj hk
  rw [hrem]
  by_cases h : j' = k'
  · simp [h]
  · rw [if_neg h, if_neg (fun e => h (finSuccAbove_inj i e))]

private theorem reinsert_unit (T : L.LeadingList a b w (m+1)) (i : Fin (m+1))
    {u : IntVec n} (hp : L.IsPart w u) (ht : L.normI u = 1) (hi : T.f i = ofInt u)
    (S : L.LeadingList a b (subInt w u) m) (hs : ∀ j, S.f j = T.f (finSuccAbove i j))
    (ho : S.Orthonormal) : T.Orthonormal := by
  apply T.reinsert i
  · intro j
    by_cases h : j = i
    · subst j
      rw [hi, if_pos rfl, L.dotQ_ofInt]
      exact congrArg (fun z : Int => (z : Rat)) ht
    · rw [hi, if_neg h]
      exact T.unit_perp hp ht hi h
  · intro j k
    rw [← hs, ← hs]
    exact ho j k

/-- Removal of any sublist of active units leaves the complementary forms. -/
theorem remove_units_list (T : L.LeadingList a b w m)
    {ts : List (IntVec n)} (hn : ts.Nodup) (hs : ∀ t ∈ ts, t ∈ L.activeUnits w) :
    ∃ (s : Nat) (S : L.LeadingList a b (ts.foldl subInt w) s),
      s + ts.length = m ∧ (S.Orthonormal → T.Orthonormal) ∧
      ∀ v, (∃ j, S.f j = v) ↔ (∃ j, T.f j = v) ∧ ¬∃ t ∈ ts, ofInt t = v := by
  induction ts generalizing w m with
  | nil => exact ⟨m, T, rfl, id, fun _ => by simp⟩
  | cons u us ih =>
    obtain ⟨hne, hn⟩ := List.nodup_cons.mp hn
    obtain ⟨hp, ht⟩ := L.mem_activeUnits.mp (hs u List.mem_cons_self)
    obtain ⟨i, hi⟩ := T.unit_index hp ht
    cases m with
    | zero => exact Fin.elim0 i
    | succ m =>
      obtain ⟨R, hr⟩ := T.erase_unit i hp ht hi
      have hres : ∀ t ∈ us, t ∈ L.activeUnits (subInt w u) := by
        intro t h
        exact (L.activeUnits_sub T.hw hp ht).mpr
          ⟨hs t (List.mem_cons_of_mem _ h), fun he => hne (he ▸ h)⟩
      obtain ⟨s, S, hlen, hlift, hmem⟩ := ih R hn hres
      refine ⟨s, S, by rw [List.length_cons, ← Nat.add_assoc, hlen],
        fun ho => T.reinsert_unit i hp ht hi R hr (hlift ho), ?_⟩
      intro v
      rw [hmem]
      constructor
      · rintro ⟨⟨j, rfl⟩, h⟩
        refine ⟨⟨finSuccAbove i j, (hr j).symm⟩, ?_⟩
        rintro ⟨t, htu, he⟩
        rcases List.mem_cons.mp htu with rfl | hm
        · exact finSuccAbove_ne i j (T.f_inj ((hr j).symm.trans (he.symm.trans hi.symm)))
        · exact h ⟨t, hm, he⟩
      · rintro ⟨⟨j, rfl⟩, h⟩
        have hji : j ≠ i := by
          rintro rfl
          exact h ⟨u, List.mem_cons_self, hi.symm⟩
        obtain ⟨k, rfl⟩ := axis_skip_surj hji
        refine ⟨⟨k, hr k⟩, ?_⟩
        rintro ⟨t, ht', he⟩
        exact h ⟨t, List.mem_cons_of_mem _ ht', he⟩

/-- The two descriptions used when tracking a step. The surviving forms
are the projections of the old forms other than the pivot and the new units.
Every one of the new units is such a projected form. -/
structure Removal (T : L.LeadingList a b w m) (i : Fin m)
    (P : L.ProjectStep a b w (T.f i) ξ)
    (S : P.M.LeadingList P.A P.B (P.M.dropUnits P.W) s) : Prop where
  length : s + ((P.M.activeUnits P.W).length + 1) = m
  lift : S.Orthonormal → T.Orthonormal
  forms : ∀ v, (∃ j, S.f j = v) ↔
    (∃ j, j ≠ i ∧ P.proj (T.f j) = v) ∧ ¬∃ t ∈ P.M.activeUnits P.W, ofInt t = v
  units : ∀ t ∈ P.M.activeUnits P.W, ∃ j, j ≠ i ∧ P.proj (T.f j) = ofInt t

theorem remove_pivot (T : L.LeadingList a b w m) (i : Fin m)
    (P : L.ProjectStep a b w (T.f i) ξ) (h : T.H (smulInt 2 (unitInt i))) :
    P.M.loss P.W = L.loss w ∧
    ∃ (s : Nat) (S : P.M.LeadingList P.A P.B (P.M.dropUnits P.W) s), T.Removal i P S := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    have ho (j : Fin (m+1)) (hne : j ≠ i) : L.dotQ (T.f j) (T.f i) = 0 := by
      rw [T.pivot_dot h, if_neg hne]
    obtain ⟨hl, R, hr⟩ := T.project_list i P ho
    obtain ⟨s, S, hlen, hlift, hmem⟩ := R.remove_units_list
      (P.M.activeUnits_nodup P.W) (fun _ hm => hm)
    have hforms (v : RatVec P.r) : (∃ j, R.f j = v) ↔
        ∃ j, j ≠ i ∧ P.proj (T.f j) = v := by
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨finSuccAbove i j, finSuccAbove_ne i j, (hr j).symm⟩
      · rintro ⟨j, hji, rfl⟩
        obtain ⟨k, rfl⟩ := axis_skip_surj hji
        exact ⟨k, hr k⟩
    refine ⟨hl, s, S, by rw [← Nat.add_assoc, hlen], ?_, ?_, ?_⟩
    · intro hs
      refine T.reinsert i (T.pivot_dot h) ?_
      intro j k
      have hdot := hlift hs j k
      rw [hr, hr, P.proj_dot, ho _ (finSuccAbove_ne i j), Rat.zero_mul] at hdot
      grind
    · intro v
      exact (hmem v).trans (and_congr_left' (hforms v))
    · intro t ht
      obtain ⟨hp, hu⟩ := P.M.mem_activeUnits.mp ht
      exact (hforms _).mp (R.unit_index hp hu)

end FJ.Lattices.LongShadows.IntLattice.LeadingList
