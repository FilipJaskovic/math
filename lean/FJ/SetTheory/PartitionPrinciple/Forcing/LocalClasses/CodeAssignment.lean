import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.SequenceCodes

/-! Match the source code to an occupied target code in the same exact
fibre. This gives the graph directly. No representative in the quotient
and no bijection chosen in a symmetric model enter the definition. -/
namespace LocalClasses
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open DiagramSelection DiagramForcing
noncomputable section

variable {D G M Ω : Type 1} [Order D] [Group G] [Action G D] [OrderedAction G D]


def Large (s : M → Prop) := ∃ f : M → M, Function.Injective f ∧ ∀ i, s (f i)

/-- In the application, the increasing enumeration of any subset
of the initial ordinal of full cardinality. -/
structure Slots (M : Type 1) where
  next : (M → Prop) → M → M
  inside : ∀ {s}, Large s → ∀ j, s (next s j)
  inj : ∀ {s}, Large s → Function.Injective (next s)

def Plenty (A B : Family D) (M : Type 1) :=
  ∀ v : Vertex D, Nonempty (A.Exact v) → ∃ f : M → B.Exact v, Function.Injective f

variable {A B A' B' : Family D} {s r : D} {v w : Vertex D}

namespace Ids
variable (a : Ids A M) (b : Ids B M)

def used (v : Vertex D) (i : M) := ∃ x : A.Exact v, a.run x.val = i

theorem full {v} (p : Plenty A B M) (k : Nonempty (A.Exact v)) : Large (b.used v) := by
  obtain ⟨f,h⟩ := p v k
  refine ⟨fun i => b.run (f i).val,?_,fun i => ⟨f i,rfl⟩⟩
  intro i j l
  exact h (Subtype.ext (b.separates ((f i).property.trans (f j).property.symm) l))

theorem stable (h : v.On w) : a.used v = a.used w := by
  funext i
  apply propext
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨A.lift h x,a.natural h.below x.val⟩
  rintro ⟨y,rfl⟩
  obtain ⟨x,rfl⟩ := A.onto h y
  exact ⟨x,(a.natural h.below x.val).symm⟩

theorem moved {g : G} (m : Rename g A A') (a' : Ids A' M)
    (n : ∀ {r} (x : A.atD r), a'.run (m.atR x) = a.run x) (v : Vertex D) :
    a'.used (g • v) = a.used v := by
  funext i
  apply propext
  constructor
  · rintro ⟨⟨x,h⟩,rfl⟩
    change A'.atD (g • v.root) at x
    obtain ⟨y,rfl⟩ := m.all _ x
    exact ⟨⟨y,actInjective g ((m.support y).symm.trans h)⟩,(n y).symm⟩
  rintro ⟨x,rfl⟩
  exact ⟨⟨m.atR x.val,(m.support x.val).trans (congrArg (g • ·) x.property)⟩,n x.val⟩

variable (slots : Slots M)

def maps (x : A.atD r) (y : B.atD r) :=
  B.support y = A.support x ∧
    b.run y = slots.next (b.used (A.support x)) (a.run x)

theorem existsImage (h : Plenty A B M) (x : A.atD r) : ∃ y, a.maps b slots x y := by
  have l := b.full h (v:=A.support x) ⟨⟨x,rfl⟩⟩
  obtain ⟨y,k⟩ := slots.inside l (a.run x)
  exact ⟨y.val,y.property,k⟩

theorem single {x : A.atD r} {y z : B.atD r} (k : a.maps b slots x y)
    (l : a.maps b slots x z) : y = z :=
  b.separates (k.1.trans l.1.symm) (k.2.trans l.2.symm)

theorem reverse (h : Plenty A B M) {x w : A.atD r} {y : B.atD r}
    (k : a.maps b slots x y) (l : a.maps b slots w y) : x = w := by
  have m := k.1.symm.trans l.1
  have b' := b.full h (v:=A.support x) ⟨⟨x,rfl⟩⟩
  have e := l.2
  rw [←m] at e
  exact a.separates m (slots.inj b' (k.2.symm.trans e))

theorem extend (sr : s ≤ r) {x : A.atD s} {y : B.atD s} (k : a.maps b slots x y) :
    a.maps b slots (A.inc sr x) (B.inc sr y) := by
  have h := B.inclusion sr y
  rw [k.1] at h
  refine ⟨Family.uniqueAbove h (A.inclusion sr x) rfl,?_⟩
  rw [a.natural,b.natural,←b.stable (A.inclusion sr x)]
  exact k.2

theorem covariant {g : G} (m : Rename g A A') (t : Rename g B B')
    (a' : Ids A' M) (b' : Ids B' M)
    (u : ∀ {r} (x : A.atD r), a'.run (m.atR x) = a.run x)
    (w : ∀ {r} (x : B.atD r), b'.run (t.atR x) = b.run x)
    (x : A.atD r) (y : B.atD r) :
    a'.maps b' slots (m.atR x) (t.atR y) ↔ a.maps b slots x y := by
  unfold maps
  rw [m.support,t.support,w,u,b.moved t b' w]
  exact and_congr ⟨actInjective g,congrArg (g • ·)⟩ Iff.rfl

end Ids
end
end LocalClasses
#print axioms LocalClasses.Ids.existsImage
#print axioms LocalClasses.Ids.reverse
#print axioms LocalClasses.Ids.extend
#print axioms LocalClasses.Ids.covariant
