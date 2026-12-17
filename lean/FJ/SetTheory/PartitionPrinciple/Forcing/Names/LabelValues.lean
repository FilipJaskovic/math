import FJ.SetTheory.PartitionPrinciple.Forcing.Names.QuotientValues

/-! Displays on actual labels, with any number of entries per label.
The predicate for a specified set of labels may depend on the array,
but the indices it uses do not. The order D can consist just of the
ground placements. -/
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

variable {W : Type 1}

structure Listed (J : Ground D I G) (q : D) (W : Type 1) where
  uses : W → I → Prop
  has : Above q → W → Prop
  within : ∀ {r w}, has r w → ∀ {i}, uses w i → J.has r.val i
  agree : ∀ {r s : Above q}, r ≤ s → ∀ w, (∀ i, uses w i → J.has r.val i) →
      (has r w ↔ has s w)

namespace Listed
variable (Y : Listed J q W) {r s t : Above q}

def family (k : J.Intersections q) : Family (Above q) where
  atD r := {w // Y.has r w}
  inc h x := ⟨x.val,(Y.agree h _ (fun _ => Y.within x.property)).mp x.property⟩
  unit _ := rfl
  compose _ _ _ := rfl
  mono _ _ _ e := by
    have h := congrArg Subtype.val e
    exact Subtype.ext h
  descend := by
    rintro r t s rt st x y e
    have z : x.val = y.val := congrArg Subtype.val e
    obtain ⟨u,a,b,h⟩ := k r s t rt st
    have v : ∀ i, Y.uses x.val i → J.has u.val i :=
      fun i w => h i (Y.within x.property w) (Y.within y.property (z ▸ w))
    exact ⟨u,a,b,⟨x.val,(Y.agree a _ v).mpr x.property⟩,rfl⟩

theorem occurs (k : J.Intersections q) (x : (Y.family k).atD r) (s : Above q) :
    (Y.family k).occurs x s ↔ s ≤ r ∧ ∀ i, Y.uses x.val i → J.has s.val i := by
  constructor
  · rintro ⟨e,y,rfl⟩
    exact ⟨e,fun _ => Y.within y.property⟩
  · rintro ⟨e,t⟩
    exact ⟨e,⟨x.val,(Y.agree e _ t).mpr x.property⟩,rfl⟩

theorem exact (k : J.Intersections q) (v : Vertex (Above q))
    (x : (Y.family k).atD v.root) :
    (Y.family k).support x = v ↔
      ∀ s, s ≤ v.root → (v.has s ↔ ∀ i, Y.uses x.val i → J.has s.val i) := by
  constructor
  · intro h s e
    have p : (Y.family k).occurs x s = v.has s := congrArg (fun u => u.has s) h
    rw [←p,Y.occurs]
    exact ⟨And.right,fun z => ⟨e,z⟩⟩
  intro h
  refine Vertex.ext rfl ?_
  intro s
  rw [show ((Y.family k).support x).has s = (Y.family k).occurs x s from rfl,Y.occurs]
  exact ⟨fun z => (h _ z.1).mpr z.2,fun l => ⟨v.inside l,(h _ (v.inside l)).mp l⟩⟩

def carrier (d : Cone (Above q)) (w : W) := ∃ r, d.seen r ∧ Y.has r w

end Listed


structure Labels (J : Ground D I G) (q : D) (H Ω W M : Type 1)
    [Group H] [Action H Ω] [Action H W] [Action H (Above q)] where
  items : Ω → Listed J q W
  cap : J.Intersections q
  push : ∀ (a : H) u r w, (items (a • u)).has (a • r) (a • w) ↔ (items u).has r w
  read : ∀ u r, {w // (items u).has r w} → M
  inj : ∀ u r, Function.Injective (read u r)
  move : ∀ (a : H) u r w, read (a • u) (a • r)
    ⟨a • w.val,(push a u r w.val).mpr w.property⟩ = read u r w

namespace Labels
variable [Action H W] (L : Labels J q H Ω W M)

def display : Display H Ω (Above q) M where
  localAt u := (L.items u).family L.cap
  read u := ⟨fun {r} => L.read u r,L.inj u⟩
  act a u := {
    atR := fun {r} x => ⟨_,(L.push a u r x.val).mpr x.property⟩
    unique := by
      intro _ x y e
      have h := congrArg Subtype.val e
      exact Subtype.ext (actInjective a h)
    all := by
      intro r x
      refine ⟨⟨Inv.inv a • x.val,(L.push a u r _).mp ?_⟩,Subtype.ext (undoAct _ _)⟩
      rw [undoAct]
      exact x.property
    go := fun _ _ => rfl }
  keep := fun a u {r} => L.move a u r

def names : Names L.display W where
  send a w := a • w
  means _ _ w x := w = x.val
  enough _ _ _ := ⟨_,rfl⟩
  acts a _ _ _ _ := ⟨actInjective a,congrArg (a • ·)⟩

def realization (u : Ω) (d : Cone (Above q)) : Realization L.names u d W where
  carrier := (L.items u).carrier d
  name w := w
  val _ _ x := x.val
  inside r h x := ⟨r,h,x.property⟩
  covers := by rintro w ⟨r,h,a⟩; exact ⟨r,h,⟨w,a⟩,rfl⟩
  agrees := fun _ _ _ _ h => h.symm
  inj := fun _ _ _ _ h => Subtype.ext h
  later _ _ _ _ _ _ := rfl

end Labels
end Ground
end
end DiagramForcing
#print axioms DiagramForcing.Ground.Labels.realization
