import FJ.SetTheory.PartitionPrinciple.Cardinals.Basis

/-! Using the equality partition to classify subsets of the seed.
Only a wellorderable set of parents is lost outside the large part. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V] [Base V]


variable {D E O B H a b r i j k : V}

def EqualityOn (D E : V) : Prop :=
  ∀ x y, edge E x y ↔ x ∈ D ∧ y = x

omit [Base V] in
theorem equalityOn (D : V) : ∃ E, Partition D E ∧ EqualityOn D E := by
  obtain ⟨E,h,t⟩ := graph D D (p:=fun x y => x ∈ D ∧ y = x)
    (fun x y => .and (.mem x (.param _)) (.eq y x))
    (fun _ _ a => ⟨a.1,a.2.symm ▸ a.1⟩)
  refine ⟨_,⟨h,fun _ n => (t ..).mpr ⟨n,rfl⟩,?_,?_⟩,t⟩
  · intro _ _ k
    obtain ⟨p,rfl⟩ := (t ..).mp k
    exact (t ..).mpr ⟨p,rfl⟩
  intro _ _ _ l k
  obtain ⟨_,rfl⟩ := (t ..).mp l
  exact k

theorem singletonRows (q : EqualityOn D E) (g : Injection (rows D E) (el H) i) :
    D ≼ H := by
  have p {x : V} (m : x ∈ D) : rows D E (two x x) :=
    ⟨x,m,fun y => by rw [q]; simp [m]⟩
  apply embed (f:=fun x => ev i (two x x)) (fun x => fnEv i (x.two x))
    (fun m => at_val g.toMaps (p m))
  intro x y m n e
  have h := cancel g (p m) (p n) e
  have z : x ∈ two y y := h ▸ (show x ∈ two x x from mem_two.mpr (.inl rfl))
  exact (mem_two.mp z).elim id id

theorem fibresOf (p : Maps (el B) (el H) r) (q : FibreTest H r) {y : V}
    (m : y ∈ H) : row B (ev r) y ≈ₛ H := by
  have e : el (row B (ev r) y) = fun z => edge r z y := by
    apply funext
    intro x
    apply propext
    exact (mem_row (fnEv r)).trans
      ⟨fun ⟨v,k⟩ => k ▸ app p v,fun h => ⟨p.src h,value p.unique h⟩⟩
  obtain ⟨_,_,u,v⟩ := q _ m
  rw [← e] at u v
  exact ⟨v.cleaned,u.cleaned⟩

theorem remainder (ac : ChoiceWO V) (p : Maps (el B) (el H) r) (q : FibreTest H r)
    (hh : H ⊗ H ≼ H) (s : sub D B) (w : WO (image D (ev r))) : D ≼ H := by
  have v : sub (image D (ev r)) H := subImage (fnEv r) fun _ m => at_val p (s _ m)
  have k : D ≈ₛ total (image D (ev r)) (row D (ev r)) :=
    groupBy (fnEv r) (fun _ m => (mem_image (fnEv r)).mpr ⟨_,m,rfl⟩)
  have a (i : V) (m : i ∈ image D (ev r)) : row D (ev r) i ≼ H := by
    apply Material.embeds.trans _ (fibresOf p q (v _ m)).fwd
    apply sub_le
    intro _ t
    have b := (mem_row (fnEv r)).mp t
    exact (mem_row (fnEv r)).mpr ⟨s _ b.1,b.2⟩
  have g := totalLe w ac (fnRow D (fnEv r)) (fnConst H) a
  rw [const_total] at g
  exact k.fwd.trans (g.trans ((prodLe (sub_le v) (le_refl H)).trans hh))

def remainderSet (B O : V) := cut B (fun x => x ∉ O)

omit [Sets V] in
theorem inRemainder {x : V} : x ∈ remainderSet B O ↔ x ∈ B ∧ x ∉ O :=
  mem_cut (p:=fun y => y ∉ O) (fun y => .neg (y.mem (.const _)))

theorem largePart (ac : ChoiceWO V) (p : Maps (el B) (el H) r) (q : FibreTest H r)
    (hh : H ⊗ H ≼ H) (s : sub D B) (w : WO (image (remainderSet B O) (ev r)))
    (a' : a ≠ b) (g : Injection (el H) (el O) i) (m : Injection (copies a b O) (el D) j) :
    D ≈ₛ B := by
  have z := remainder ac p q hh (fun _ t => (inRemainder.mp t).1) w
  have h : B ≼ remainderSet B O ⊕ₛ O :=
    coverLe fun _ t => Classical.or_iff_not_imp_right.mpr fun n =>
      inRemainder.mpr ⟨t,n⟩
  refine ⟨sub_le s,h.trans ((plusLe (z.trans g.cleaned) (le_refl _)).trans ?_)⟩
  have u {x : V} (e : x ∈ O) : copies a b O (pair a x) := ⟨x,e,.inl rfl⟩
  have v {x : V} (e : x ∈ O) : copies a b O (pair b x) := ⟨x,e,.inr rfl⟩
  exact splitLe (f:=fun x => ev j (pair a x)) (g:=fun x => ev j (pair b x))
    (fun x => fnEv j ((Expr.const a).pair x)) (fun x => fnEv j ((Expr.const b).pair x))
    (fun e => at_val m.toMaps (u e)) (fun e => at_val m.toMaps (v e))
    (fun e f k => (pair_eq (cancel m (u e) (u f) k)).2)
    (fun e f k => (pair_eq (cancel m (v e) (v f) k)).2)
    (fun e f k => a' (pair_eq (cancel m (u e) (v f) k)).1)

/-- One copy of a doubling set already makes room for a further copy. -/
theorem roomFor (d : Doubles H) (l : H ≼ B) : H ⊕ₛ B ≼ B := by
  obtain ⟨A,u,g⟩ := asSubset l
  have v : B ≼ A ⊕ₛ remainderSet B A :=
    coverLe fun _ t => Classical.or_iff_not_imp_left.mpr (fun n => inRemainder.mpr ⟨t,n⟩)
  refine (plusLe (le_refl _) v).trans ((plusAssoc _ _ _).bwd.trans ?_)
  have r : H ⊕ₛ A ≼ A := ((plusLe (le_refl _) g.bwd).trans d).trans g.fwd
  exact (plusLe r (le_refl _)).trans (disjointLe u (fun _ b => (inRemainder.mp b).1)
    fun _ w b => (inRemainder.mp b).2 w)

theorem combinedSame (ac : ChoiceWO V) (p : Maps (el B) (el H) r) (q : FibreTest H r)
    (bad : BadPartition B H) (s : sub O B) (z : ∀ x, x ∈ H → x ∉ B)
    (w : WO (image (remainderSet B O) (ev r))) :
    B ≈ₛ join H O := by
  have hh : H ⊗ H ≼ H := (ofBij bad.1).fwd
  have l := remainder ac p q hh (fun _ t => (inRemainder.mp t).1) w
  have v : B ≼ remainderSet B O ⊕ₛ O :=
    coverLe fun _ t => Classical.or_iff_not_imp_right.mpr fun n => inRemainder.mpr ⟨t,n⟩
  obtain ⟨x,y,u,t,n⟩ := nontrivial (noOrder ac bad)
  have hb := (fibresOf p q u).bwd.trans (sub_le (B:=B)
    (fun _ h => ((mem_row (fnEv r)).mp h).1))
  exact ⟨v.trans ((plusLe l (le_refl _)).trans
    (disjointLe (fun _ a => mem_join.mpr (.inl a)) (fun _ a => mem_join.mpr (.inr a))
      fun _ a b => z _ a (s _ b))),
    (coverLe (fun _ a => mem_join.mp a)).trans
      ((plusLe (le_refl _) (sub_le s)).trans (roomFor ((double u t n).trans hh) hb))⟩

end
end Material.Cardinals
