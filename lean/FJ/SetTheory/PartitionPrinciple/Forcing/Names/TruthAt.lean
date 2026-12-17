import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.ChooseOrders

/-! State the uses of the binary truth lemma using only ground
arguments. In particular we never require a truth value in the
ground for a parameter newly added by the forcing. -/
namespace DiagramForcing
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open DiagramSelection LocalClasses
noncomputable section

variable {D I G κ : Type 1} [Order D] [Group G] [Action G I] [Action G D] [OrderedAction G D]
variable {J : Ground D I G} {q : D} {g : G} {F F' : I → κ → Bool}

namespace Ground
variable {H Ω M V A : Type 1} {full : D → Prop} [Group H] [Action H Ω] [Action H I]
  [Action H (Above q)] [OrderedAction H (Above q)]
variable {p : D}

open Arrays Rows.Presentation Language

variable {Z : Data J p q H κ M V A full} {R : Rows J κ q} {a : Marked J κ}


namespace ArrayOrbit

variable {W : Type 1} (B : Basis H I κ)
  (Q : ∀ o : ArrayOrbit Z R a, o.Member → Above q → W → I → Prop)
  (E : Clauses B.Below (Above q) W I)

/-- The ordinary truth lemma on translates of one binary generic,
for the requested arguments only. -/
def evaluated (allowed : Above q → W → Prop) (F : I → κ → Bool) :=
  ∀ g : H, ∀ r w, allowed r w → ∀ i,
    ask (fun o u => Q o u r w i) (put g F) ↔
      ∃ b, b.val.Read (put g F) ∧ E b r w i

theorem onInputs {o : ArrayOrbit Z R a} {allowed : Above q → W → Prop}
    (member : o.inside F) (t : evaluated B Q E allowed F)
    (must : ∀ b : ArrayOrbit Z R a, ∀ u r w i, Q b u r w i → allowed r w)
    (limit : ∀ b r w i, E b r w i → allowed r w) :
    o.truth B Q E := by
  intro x h r w i
  obtain ⟨g,rfl⟩ := o.orbit _ _ member h
  by_cases l : allowed r w
  · exact t g r w l i
  constructor
  · rintro ⟨b,u,_,v⟩
    exact (l (must b u r w i v)).elim
  rintro ⟨b,_,v⟩
  exact (l (limit b r w i v)).elim

theorem atLabels {o : ArrayOrbit Z R a}
    (member : o.inside F) (t : evaluated B Q E (fun _ _ => True) F) :
    o.truth B Q E :=
  onInputs B Q E member t (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)

end ArrayOrbit


namespace Rules
open ArrayOrbit Fixing
variable [Cuts κ] (k : Rules Z) (stable : R.stock.Stable) (e : a.dia = p)
  (s : Grounds (Z.basis e).Below (Above q) (Table J κ) I)

/-- Four instances of ordinary truth on the given generic and its
ground translates. Only old names at the indicated support occur. -/
structure Evaluated (F : I → κ → Bool) : Prop where
  lowOut : evaluated (Z.basis e) (fun b : ArrayOrbit Z R a => (k.predicates stable b).lowOut)
    s.lowOut (admit R.stock) F
  lowIn : evaluated (Z.basis e) (fun b : ArrayOrbit Z R a => (k.predicates stable b).lowIn)
    s.lowIn (fun _ _ => True) F
  highOut : evaluated (Z.basis e) (fun b : ArrayOrbit Z R a => (k.predicates stable b).highOut)
    s.highOut (admit R.stock) F
  highIn : evaluated (Z.basis e) (fun b : ArrayOrbit Z R a => (k.predicates stable b).highIn)
    s.highIn (fun _ _ => True) F

theorem evaluatedOn {o : ArrayOrbit Z R a}
    (member : o.inside F) (x : k.Evaluated stable e s F) :
    k.Sound stable o e (gated (R:=R) s) := by
  have trim (Q : ∀ o : ArrayOrbit Z R a, o.Member → Above q → Table J κ → I → Prop)
      (E : Clauses (Z.basis e).Below (Above q) (Table J κ) I)
      (he : evaluated (Z.basis e) Q E (admit R.stock) F)
      (live : ∀ b : ArrayOrbit Z R a, ∀ u r w i, Q b u r w i → admit R.stock r w) :
      o.truth (Z.basis e) Q (gate R.stock E) := by
    apply onInputs (allowed:=admit R.stock) _ _ _ member _ live (fun _ _ _ _ h => h.2)
    intro g r w h i
    rw [he g r w h i]
    constructor
    · rintro ⟨b,p,v⟩
      exact ⟨b,p,v,h⟩
    rintro ⟨b,p,v,_⟩
    exact ⟨b,p,v⟩
  constructor
  · apply trim _ _ x.lowOut
    rintro _ _ _ _ _ ⟨_,_,⟨t,rfl,_⟩,_⟩
    exact ⟨t.property.1,t.property.2.1⟩
  · exact atLabels _ _ _ member x.lowIn
  · apply trim _ _ x.highOut
    rintro _ _ _ _ _ ⟨_,_,⟨t,rfl,_⟩,_⟩
    exact ⟨t.property.1,t.property.2.1⟩
  exact atLabels _ _ _ member x.highIn

omit [OrderedAction H (Above q)] [Cuts κ] in
theorem trimLists (L : Fixing J q H)
    {P : Type 1} [Action H P] (v : Grounds P (Above q) (Table J κ) I) :
    L.orbitLists R.stock (gated (R:=R) v) = L.orbitLists R.stock v := by
  have trim (s : Clauses P (Above q) (Table J κ) I) :
      gate R.stock (gate R.stock s) = gate R.stock s := by
    funext b r w i
    exact propext ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2⟩,h.2⟩⟩
  unfold orbitLists translateRows gated
  simp only [trim]

theorem afterBinary (gen : BinaryTests.meets Z R F)
    (l : a.Live F) (length : DiagramForcing.Ample κ κ)
    (many : DiagramForcing.Ample κ M)
    (h : Z.allChildren R.domain) (base : Supports p R.domain)
    (split : Z.choice a.bits R.domain)
    (faith : ∀ x y : G, (∀ i : I, x • i = y • i) → x = y)
    (x : k.Evaluated stable e s F) :
    ∃ (v : R.Resolves full F) (z : R.checks F),
      (R.language Z.wide v z).casesAt (J.has p) (inParents Z) (inOuter Z)
        (atFirst (Z.pos.fix.orbitLists R.stock s) (fun c => c.val.Read F)) := by
  obtain ⟨⟨o,w⟩,z⟩ := BinaryTests.collect gen e l length many
  refine ⟨o.arrays.resolves ⟨F,w⟩,z,?_⟩
  have u := k.first stable o e _ (k.evaluatedOn stable e s w x) ⟨F,w⟩ h base split z faith
  rw [trimLists] at u
  exact u

end Rules
end Ground
end
end DiagramForcing
#print axioms DiagramForcing.Ground.Rules.evaluatedOn
#print axioms DiagramForcing.Ground.Rules.afterBinary
