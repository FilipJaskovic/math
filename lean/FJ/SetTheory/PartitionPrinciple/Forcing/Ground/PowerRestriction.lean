import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.ShortAntichains

/-! The support calculation in Proposition 16.2. A truth value fixed over p
has a name using only the rows of p. Agreement of the antichain codes
implies agreement above p, before choosing any generic array. -/
namespace DiagramForcing.Ground
open DiagramStage.Construction DiagramSelection
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
noncomputable section
variable {D I G κ : Type 1} [Order D] [Group G] [Action G I] [Action G D] [OrderedAction G D]
variable {J : Ground D I G} {p : D} {t : Marked J κ} {F : I → κ → Bool}
variable {V W : Value (Marked J κ)}

def onRows (p : D) (V : Value (Marked J κ)) (c : Bits (Subtype (J.has p)) κ) :=
  ∃ m : Marked J κ, m.dia = p ∧ V.holds m ∧ m.bits.part (J.has p) = c

theorem restrictValue (h : Invariant p V) (u : p ≤ t.dia) (a : V.holds t) :
    onRows p V (t.bits.part (J.has p)) := by
  refine ⟨Marked.restrict t (Marked.bare J κ p),rfl,
    (Marked.space J κ).decide (bareBelow u) h a,?_⟩
  apply Bits.ext
  exact fun i _ _ => ⟨fun z => z.2,fun z => ⟨i.property,z⟩⟩

theorem visibleOnRows (h : Invariant p V) (s : D) (u : p ≤ s) :
    Sees F s V ↔ ∃ c, onRows p V c ∧ Bits.Read (fun i => F i.val) c := by
  constructor
  · intro v
    obtain ⟨m,a,l,k⟩ := v.down u h
    exact ⟨_,⟨m,a,k,rfl⟩,fun i y b w => l i.val y b w⟩
  rintro ⟨_,⟨m,e,w,rfl⟩,l⟩
  have v : Marked.Live F m := fun i y b k => l ⟨i,e ▸ m.covered k⟩ y b k
  exact Sees.up ⟨m,e,v,w⟩ u

def codeAt (p : D) (V : Value (Marked J κ)) :=
  Bits.shortName (onRows p V)

theorem recover (h : Invariant p V) (u : p ≤ t.dia) (a : V.holds t)
    (e : codeAt p V = codeAt p W) : W.holds t := by
  apply W.regular
  intro s l
  have v := trans u l.dia
  obtain ⟨d,w,g⟩ := Bits.predense _ _ (restrictValue h v (V.stronger l a))
  change (codeAt p V).val d at w
  rw [e] at w
  obtain ⟨m,k,j,rfl⟩ := ((Bits.chosenAt_iff (onRows p W) d).mp w).1
  have c : s.Agree m := by
    intro i x y z b r
    exact g (i:=⟨i,k ▸ m.covered r⟩) (k:=x) (v:=y) (w:=z) b r
  obtain ⟨x,y⟩ := Marked.mergeBoth (d:=s.dia) Order.rfl (show m.dia ≤ s.dia by rwa [k]) c
  exact ⟨_,x,W.stronger y j⟩

theorem equalCodes (h : Invariant p V) (k : Invariant p W) (e : codeAt p V = codeAt p W)
    (u : p ≤ t.dia) : V.holds t ↔ W.holds t :=
  ⟨fun l => recover h u l e,fun l => recover k u l e.symm⟩

variable {X L M : Type 1}

/-- A common support suffices for the entire name of an injection.
If all rows are distinct above the starting condition, there are at most
as many rows as ground subsets of L. -/
theorem nameBound [Capacity M] (r : Pairing L) (c : Size M κ) (k : Size L M)
    (u : Size (L → Prop) (Option (Bits (Subtype (J.has p)) κ)))
    (a : Marked J κ) (v : p ≤ a.dia) (f : X → L → Value (Marked J κ))
    (s : ∀ x i, Invariant p (f x i))
    (d : ∀ x y, Equates a (f x) (f y) → x = y) : Size (L → Prop) X := by
  apply (Bits.count c r k u).via (fun x i => codeAt p (f x i))
  intro x y e
  apply d
  exact fun _ b i => equalCodes (s x i) (s y i) (congrFun e i) (trans v b.dia)

/-- The collision can be chosen before evaluating the name. -/
theorem coincidence [Capacity M] (r : Pairing L) (c : Size M κ) (k : Size L M)
    (u : Size (L → Prop) (Option (Bits (Subtype (J.has p)) κ)))
    (f : X → L → Value (Marked J κ)) (s : ∀ x i, Invariant p (f x i))
    (big : ¬Size (L → Prop) X) :
    ∃ x y, x ≠ y ∧ Equates (Marked.bare J κ p) (f x) (f y) := by
  apply Classical.byContradiction
  intro n
  apply big (nameBound r c k u (Marked.bare J κ p) Order.rfl f s ?_)
  exact fun x y h => Classical.byContradiction (fun e => n ⟨x,y,e,h⟩)

end
end DiagramForcing.Ground
