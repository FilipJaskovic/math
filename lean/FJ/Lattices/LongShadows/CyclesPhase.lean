import FJ.Lattices.LongShadows.CyclesChain

/-!
# Circle characters detecting doubles

One character is built for each singleton pivot. It agrees with the
all-negative choice on earlier singleton pivots, vanishes at the chosen
pivot, and takes nonzero values on the rest. We construct it along the
whole chain, including the balanced steps. This allows us to choose
square roots without first identifying the subgroup of the singletons.
-/

namespace FJ.Lattices.LongShadows

open Classical

variable {m k : Nat} {H J : IntVec m → Prop} {I B : List (Fin m)} {i : Fin m}
  {χ : IntVec m → Bool} {ψ : IntVec m → Circle}

/-- A character of the subgroup represented by `J`, trivial on the original
relation subgroup. Its values off `J` are immaterial. -/
structure LabelPhase (H J : IntVec m → Prop) (ψ : IntVec m → Circle) : Prop where
  add : ∀ {x y}, J x → J y → ψ (addInt x y) = ψ x + ψ y
  vanish : ∀ x, H x → ψ x = 0

def LabelSign.phase (χ : IntVec m → Bool) (x : IntVec m) : Circle :=
  if χ x then Circle.half else 0

theorem LabelSign.phase_add (hχ : LabelSign H χ) (x y : IntVec m) :
    LabelSign.phase χ (addInt x y) = LabelSign.phase χ x + LabelSign.phase χ y := by
  unfold LabelSign.phase
  rw [hχ.add]
  cases χ x <;> cases χ y <;> simp

theorem LabelSign.toPhase (hχ : LabelSign H χ) (J : IntVec m → Prop) :
    LabelPhase H J (LabelSign.phase χ) where
  add := fun {_ _} _ _ => hχ.phase_add _ _
  vanish := by intro x hx; simp [LabelSign.phase, hχ.vanish x hx]

theorem LabelPhase.zero (hψ : LabelPhase H J ψ) (hz : J (zeroInt m)) :
    ψ (zeroInt m) = 0 := by
  have he : addInt (zeroInt m) (zeroInt m) = zeroInt m := by funext i; simp [addInt, zeroInt]
  have ha := hψ.add hz hz
  rw [he] at ha
  exact Circle.add_left_cancel (z := ψ (zeroInt m)) (ha.symm.trans (Circle.add_zero _).symm)

theorem LabelPhase.congr (hψ : LabelPhase H J ψ) (hf : ∀ x, J x) {x y : IntVec m}
    (he : H (subInt x y)) : ψ x = ψ y := by
  have ex : x = addInt (subInt x y) y := by funext i; simp only [addInt, subInt]; omega
  rw [ex, hψ.add (hf _) (hf _), hψ.vanish _ he, Circle.zero_add]

theorem LabelPhase.double (hψ : LabelPhase H J ψ) {x : IntVec m} (hx : J x) :
    ψ (smulInt 2 x) = ψ x + ψ x := by
  have he : smulInt 2 x = addInt x x := by funext i; simp only [smulInt, addInt]; omega
  rw [he, hψ.add hx hx]

/-- A root of the value at the double prescribes the extension to the new coset. -/
theorem LabelPhase.extend (hψ : LabelPhase H J ψ) (hJ : IsIntSubgroup J)
    (hHJ : ∀ x, H x → J x) (hi : ¬J (unitInt i)) (h2 : J (smulInt 2 (unitInt i)))
    {a : Circle} (ha : a + a = ψ (smulInt 2 (unitInt i))) :
    ∃ φ, LabelPhase H (labelJoin J i) φ ∧ (∀ x, J x → φ x = ψ x) ∧ φ (unitInt i) = a := by
  let φ := fun x => if J x then ψ x else ψ (subInt x (unitInt i)) + a
  have old : ∀ x, J x → φ x = ψ x := fun x hx => if_pos hx
  have fresh : ∀ x, J (subInt x (unitInt i)) → φ x = ψ (subInt x (unitInt i)) + a := by
    intro x hx
    apply if_neg
    intro hx'
    have eq : subInt x (subInt x (unitInt i)) = unitInt i := by
      funext j; simp only [subInt]; omega
    exact hi (eq ▸ hJ.sub_mem hx' hx)
  have both : ∀ x y, J x → J (subInt y (unitInt i)) → φ (addInt x y) = φ x + φ y := by
    intro x y hx hy
    have e : subInt (addInt x y) (unitInt i) = addInt x (subInt y (unitInt i)) := by
      funext j; simp only [subInt, addInt]; omega
    rw [fresh _ (e.symm ▸ hJ.add_mem hx hy), old _ hx, fresh _ hy, e,
      hψ.add hx hy, Circle.add_assoc]
  have hz : subInt (unitInt i) (unitInt i) = zeroInt m := by funext j; simp [subInt, zeroInt]
  refine ⟨φ, ⟨?_, fun x hx => (old _ (hHJ x hx)).trans (hψ.vanish x hx)⟩, old, ?_⟩
  · intro x y hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · rw [old _ (hJ.add_mem hx hy), old _ hx, old _ hy, hψ.add hx hy]
    · exact both x y hx hy
    · have eq : addInt x y = addInt y x := by funext j; simp only [addInt, Int.add_comm]
      rw [eq, both y x hy hx, Circle.add_comm]
    · have eq : addInt x y =
          addInt (addInt (subInt x (unitInt i)) (subInt y (unitInt i))) (smulInt 2 (unitInt i)) := by
        funext j; simp only [addInt, subInt, smulInt]; omega
      rw [eq, old _ (hJ.add_mem (hJ.add_mem hx hy) h2), fresh _ hx, fresh _ hy,
        hψ.add (hJ.add_mem hx hy) h2, hψ.add hx hy, ← ha]
      ac_rfl
  · rw [fresh _ (hz.symm ▸ hJ.zero_mem), hz, hψ.zero hJ.zero_mem, Circle.zero_add]

/-- Earlier singleton pivots get the negative sign. Among singleton pivots
only the distinguished index receives zero. -/
structure LabelProbe (H J : IntVec m → Prop) (I : List (Fin m)) (i : Fin m)
    (ψ : IntVec m → Circle) : Prop extends LabelPhase H J ψ where
  zero_iff : ∀ j ∈ I, ψ (unitInt j) = 0 ↔ j = i
  earlier : ∀ j, [i, j].Sublist I → ψ (unitInt j) = Circle.half

theorem LabelPath.probe (p : LabelPath H J I B) (hH : IsIntSubgroup H)
    (hχ : LabelSign H χ) (hs : ∀ j ∈ I, χ (unitInt j) = true) (hi : i ∈ I) :
    ∃ ψ, LabelProbe H J I i ψ := by
  induction p with
  | start => simp at hi
  | @balanced J I B j p hj h2 _ ih =>
    obtain ⟨φ, hφ⟩ := ih hs hi
    obtain ⟨a, _, ha⟩ := Circle.exists_nonzero_half (φ (smulInt 2 (unitInt j)))
    obtain ⟨ψ, hψ, old, _⟩ := hφ.extend (p.subgroup hH) (fun _ hx => p.contains hx) hj h2 ha
    refine ⟨ψ, hψ, ?_, ?_⟩
    · intro l hl; rw [old _ (p.pivot hH (.inl hl)), hφ.zero_iff l hl]
    · intro l hl
      rw [old _ (p.pivot hH (.inl (hl.subset (by simp)))), hφ.earlier l hl]
  | @single J I B j p hj h2 _ ih =>
    have hs' : ∀ l ∈ I, χ (unitInt l) = true := fun l hl => hs l (List.mem_cons_of_mem _ hl)
    by_cases hij : i = j
    · subst j
      have ha : (0 : Circle) + 0 = LabelSign.phase χ (smulInt 2 (unitInt i)) := by
        simp [LabelSign.phase, hχ.double]
      obtain ⟨ψ, hψ, old, top⟩ := (hχ.toPhase J).extend (p.subgroup hH)
        (fun _ hx => p.contains hx) hj h2 ha
      refine ⟨ψ, hψ, ?_, ?_⟩
      · intro l hl
        rcases List.mem_cons.mp hl with rfl | hm
        · exact iff_of_true top rfl
        · have hli : l ≠ i := by rintro rfl; exact hj (p.pivot hH (.inl hm))
          rw [old _ (p.pivot hH (.inl hm))]
          simp [LabelSign.phase, hs' l hm, Circle.half_ne_zero, hli]
      · intro l hl
        have hmem := List.singleton_sublist.mp (List.cons_sublist_cons.mp hl)
        rw [old _ (p.pivot hH (.inl hmem))]
        simp [LabelSign.phase, hs' l hmem]
    · obtain ⟨φ, hφ⟩ := ih hs' ((List.mem_cons.mp hi).resolve_left hij)
      obtain ⟨a, ha0, ha⟩ := Circle.exists_nonzero_half (φ (smulInt 2 (unitInt j)))
      obtain ⟨ψ, hψ, old, top⟩ := hφ.extend (p.subgroup hH) (fun _ hx => p.contains hx) hj h2 ha
      refine ⟨ψ, hψ, ?_, ?_⟩
      · intro l hl
        rcases List.mem_cons.mp hl with rfl | hm
        · simp [top, ha0, Ne.symm hij]
        · rw [old _ (p.pivot hH (.inl hm)), hφ.zero_iff l hm]
      · intro l hl
        have hsub : [i,l].Sublist I := by
          rcases List.sublist_cons_iff.mp hl with h | ⟨r, hr, _⟩
          · exact h
          · exact (hij (List.cons.inj hr).1).elim
        rw [old _ (p.pivot hH (.inl (hsub.subset (by simp)))), hφ.earlier l hsub]

theorem LabelPaths.probes (paths : LabelPaths H k) (p : LabelPath H J I B)
    (hf : ∀ i, J (unitInt i)) :
    ∃ Ψ : Fin m → IntVec m → Circle, ∀ i ∈ I, LabelProbe H J I i (Ψ i) := by
  obtain ⟨χ, hχ, hi, _⟩ := paths.signs p hf (fun _ => false)
  apply Classical.axiomOfChoice (β := fun _ : Fin m => IntVec m → Circle)
    (r := fun i ψ => i ∈ I → LabelProbe H J I i ψ)
  intro i
  by_cases h : i ∈ I
  · obtain ⟨ψ, hp⟩ := p.probe paths.subgroup hχ hi h
    exact ⟨ψ, fun _ => hp⟩
  · exact ⟨fun _ => 0, fun hi => (h hi).elim⟩

private theorem earlier_sum (hp : LabelProbe H J I i ψ) (hf : ∀ x, J x)
    (hχ : LabelSign H χ) (hs : ∀ j ∈ I, χ (unitInt j) = true)
    (T : List (Fin m)) (he : ∀ j ∈ T, [i,j].Sublist I) :
    ψ (labelSum T) = LabelSign.phase χ (labelSum T) := by
  induction T with
  | nil =>
    have hz := hp.zero (hf _)
    simp [labelSum, hz, LabelSign.phase, hχ.zero]
  | cons j T ih =>
    have he' := he j (by simp)
    have hmem : j ∈ I := he'.subset (by simp)
    rw [labelSum, hp.add (hf _) (hf _), hχ.phase_add, hp.earlier j he',
      ih (fun l hl => he l (List.mem_cons_of_mem _ hl))]
    simp [LabelSign.phase, hs j hmem]

/-- Every nonzero double is detected by the two latest pivots in its
expression. In the second test the very last value need only be nonzero. -/
theorem LabelPaths.detect_twice (paths : LabelPaths H k) (p : LabelPath H J I B)
    (hf : ∀ i, J (unitInt i)) {Ψ : Fin m → IntVec m → Circle}
    (probes : ∀ i ∈ I, LabelProbe H J I i (Ψ i)) {x : IntVec m}
    (hx : ¬ H (smulInt 2 x)) :
    ∃ i j, i ≠ j ∧ i ∈ I ∧ j ∈ I ∧ ¬LabelCanFlip H I i ∧ ¬LabelCanFlip H I j ∧
      Ψ i (smulInt 2 x) ≠ 0 ∧ Ψ j (smulInt 2 x) ≠ 0 := by
  obtain ⟨χ, hχ, hs, _⟩ := paths.signs p hf (fun _ => false)
  obtain ⟨D, hd, hn, he⟩ := paths.double_expression p hf x
  have ha := hχ.congr he
  rw [hχ.double] at ha
  have hall := p.full paths.subgroup hf
  cases D with
  | nil =>
    have e : subInt (smulInt 2 x) (labelSum []) = smulInt 2 x := by
      funext i; simp [subInt, labelSum, zeroInt]
    exact (hx (e ▸ he)).elim
  | cons i D =>
    have hi : i ∈ I := hd.subset (by simp)
    rw [labelSum, hχ.add, hs i hi] at ha
    cases D with
    | nil => simp [labelSum, hχ.zero] at ha
    | cons j T =>
      have hj : j ∈ I := hd.subset (by simp)
      have hd' := (p.nodup paths.subgroup).1.sublist hd
      have hij : i ≠ j := by
        intro e
        exact (List.nodup_cons.mp hd').1 (by simp [e])
      have hT : χ (labelSum T) = false := by
        rw [labelSum, hχ.add, hs j hj, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor] at ha
        exact ha.symm
      have hij' : [i,j].Sublist I := by
        exact (((List.nil_sublist T).cons_cons j).cons_cons i).trans hd
      have hiT : ∀ l ∈ T, [i,l].Sublist I := by
        intro l hl
        exact (((List.singleton_sublist.mpr hl).cons j).cons_cons i).trans hd
      have hjT : ∀ l ∈ T, [j,l].Sublist I := by
        intro l hl
        exact (((List.singleton_sublist.mpr hl).cons_cons j).cons i).trans hd
      have pi := probes i hi
      have pj := probes j hj
      refine ⟨i, j, hij, hi, hj, hn i (by simp), hn j (by simp), ?_, ?_⟩
      · rw [pi.congr hall he, labelSum, labelSum, pi.add (hall _) (hall _),
          pi.add (hall _) (hall _), (pi.zero_iff i hi).mpr rfl, pi.earlier _ hij',
          earlier_sum pi hall hχ hs T hiT]
        simp [LabelSign.phase, hT, Circle.half_ne_zero]
      · rw [pj.congr hall he, labelSum, labelSum, pj.add (hall _) (hall _),
          pj.add (hall _) (hall _), (pj.zero_iff j hj).mpr rfl, earlier_sum pj hall hχ hs T hjT]
        simp [LabelSign.phase, hT, pj.zero_iff i hi, hij]

end FJ.Lattices.LongShadows
