import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelMaps

/-! Select on a wellordered index using a single wellordered supply
of candidates. Least elements are required only for subsets existing
in the model. -/
namespace Material
universe u
variable {V : Type u} [Language V] [Sets V]
open Language Sets

structure OrderOn (a l : V) : Prop where
  antisymm : ∀ x y, x ∈ a → y ∈ a → edge l x y → edge l y x → x = y
  least : ∀ x, sub x a → (∃ y, y ∈ x) → ∃ y, y ∈ x ∧ ∀ z, z ∈ x → edge l y z

def first (a l : V) (p : V → Prop) (x : V) :=
  x ∈ a ∧ p x ∧ ∀ y, y ∈ a → p y → edge l x y

namespace OrderOn
variable {a l x y : V} {p : V → Prop} (o : OrderOn a l)
include o

theorem find (d : Defined p) (m : ∃ x, x ∈ a ∧ p x) : ∃ x, first a l p x := by
  obtain ⟨u,h⟩ := formSet a d
  obtain ⟨x,s⟩ := m
  obtain ⟨y,f,g⟩ := o.least u (fun _ e => ((h _).mp e).1) ⟨x,(h x).mpr s⟩
  obtain ⟨i,j⟩ := (h _).mp f
  exact ⟨y,i,j,fun _ q t => g _ ((h _).mpr ⟨q,t⟩)⟩

omit [Sets V] in
theorem one (f : first a l p x) (g : first a l p y) :
    x = y :=
  o.antisymm x y f.1 g.1 (f.2.2 _ g.1 g.2.1) (g.2.2 _ f.1 f.2.1)

end OrderOn

omit [Sets V] in
theorem defined_first {p : V → V → Prop} (a l : V) (d : Defined₂ p) :
    Defined₂ (fun x => first a l (p x)) :=
  fun x y => .and (.mem y (.param _)) (.and (d x y)
    (.all (.imp (.mem .last (.param _)) (.imp (d x.prev .last)
      (.edge (.param _) y.prev .last)))))

/-- A partial graph on a wellordered list meeting all the indicated
nonempty sections of the seed. The list itself belongs to V. -/
def Candidates (B a : V) :=
  ∀ r, sub r (prod a B) →
    (∀ x, x ∈ a → ∃ y, edge r x y) →
      ∃ s t p : V, OrderOn s t ∧ single p ∧
        ∀ x, x ∈ a → ∃ i y, i ∈ s ∧ edge p i y ∧ edge r x y

def Selects (a b : V) :=
  ∀ P : V → V → Prop, Defined₂ P →
    (∀ x, x ∈ a → ∃ y, y ∈ b ∧ P x y) →
    ∃ r, Maps (el a) (el b) r ∧ ∀ x y, edge r x y → P x y

variable {B a l : V}

theorem Candidates.select (c : Candidates B a) : Selects a B := by
  intro P d h
  obtain ⟨m,i,k⟩ := formTable a B d
  have all : ∀ x, x ∈ a → ∃ y, edge m x y := by
    intro x g
    obtain ⟨y,r,t⟩ := h x g
    exact ⟨y,(k x y).mpr ⟨g,r,t⟩⟩
  obtain ⟨s,t,p,q,e,j⟩ := c m i all
  let good x u := ∃ y, edge p u y ∧ edge m x y
  have d₀ : Defined₂ good := fun x y => .ex (.and (.edge (.param _) y.prev .last)
    (.edge (.param _) x.prev .last))
  let R x y := ∃ u, first s t (good x) u ∧ edge p u y
  have d₁ : Defined₂ R := fun x y => .ex (.and
    (defined_first s t d₀ x.prev .last) (.edge (.param _) .last y.prev))
  obtain ⟨r,_,v⟩ := formTable a B d₁
  refine ⟨r,⟨?_,fun _ _ w => ((v ..).mp w).2.1,?_⟩,?_⟩
  · intro x
    constructor
    · intro g
      obtain ⟨u,y,b,w,z⟩ := j x g
      obtain ⟨u',f⟩ := q.find (p:=good x) (fun y => d₀ (.param x) y) ⟨u,b,y,w,z⟩
      obtain ⟨y',a',b'⟩ := f.2.1
      exact ⟨y',(v ..).mpr ⟨g,((k ..).mp b').2.1,_,f,a'⟩⟩
    rintro ⟨_,w⟩
    exact ((v ..).mp w).1
  · intro _ _ _ g n
    obtain ⟨_,_,_,f,z⟩ := (v ..).mp g
    obtain ⟨_,_,_,m,w⟩ := (v ..).mp n
    cases q.one f m
    exact e _ _ _ z w
  intro x y g
  obtain ⟨_,_,u,f,z⟩ := (v ..).mp g
  obtain ⟨_,b,w⟩ := f.2.1
  cases e _ _ _ z b
  exact ((k ..).mp w).2.2

end Material
#print axioms Material.Candidates.select
