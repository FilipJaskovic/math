import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.IndexedTests

/-! A page reaching a given member name reaches all equivalent
presentations of it, with the same dense set of diagrams. -/
namespace CountableGround
open DiagramForcing LocalClasses
open LiftedProbe (Order)
open HorizontalSuffix (Thin)
noncomputable section
variable {D I κ P K : Type 1}

open ProductName SymmetricTree
variable [Order D] [Order P]

open DiagramStage.Construction.Setup Material.Evidence
open Tree Name
namespace Grid
variable {N : Type 1} (Z : Grid D (labels N) κ P K) (U : Schedule P (· ≤ ·))
    (A : Dictionary) (B : Roster D N)
    {F : labels N → κ → Bool} {d : Cone D}

open Ground (Above FibreInventory)
variable (L₀ : Schedule D (· ≤ ·))
variable {q t : D} {W J J' : Type 1}

variable {X : Type 1} (C : Catalogue (Node D (labels N) κ) X)

def volumes :=
  ∀ a, ∃ (A' : Dictionary) (E G : Type 1) (Y : Book D N κ E (C.arity a) G (C.sub a)),
    A' κ = A κ ∧ C.lists (Y.register A') ∧ oldOrder A' C.lists E ∧
    (∀ j, L₀.tested (Y.reached j)) ∧ queries Z U A' C E

structure Prior : Prop where
  tests : Indexed Z U C
  label : ∀ i, C.lists (letter A i)
  unit : constantIn C.lists ((A PUnit.{2}).code PUnit.unit)
  bool : ∀ t, constantIn C.lists ((A DiagramForcing.Two).code t)
  sorts : ∀ b, C.lists (Roster.side A b)
  graph : C.lists (B.graph A)
  covers : ∀ j, L₀.tested (B.covers j)
  books : volumes Z U A L₀ C
  trials : experiments Z U A C

variable {Z U C L₀ A B}
variable {ι α E G : Type 1} {x : ι → Point D N κ} {y : α → Point D N κ}
    {Y : Book D N κ E ι G x}

def adapt (Y : Book D N κ E ι G x) (y : α → Point D N κ) : Book D N κ E α G y where
  place := Y.place
  key := Y.key
  item := Y.item
  child := Y.child
  same := Y.same

theorem samePage {i : ι} {j : α} (h : x i ≈ₜ y j) :
    Y.reached i = (adapt Y y).reached j := by
  funext t
  apply propext
  constructor
  · rintro ⟨e,g,r,k⟩
    exact ⟨e,g,r,k.trans h⟩
  rintro ⟨e,g,r,k⟩
  exact ⟨e,g,r,k.trans h.symm⟩

theorem booksAt (h : volumes Z U A L₀ C) : registered Z U C.shelf A L₀ := by
  rintro u ⟨a,v⟩
  obtain ⟨A',E,G,Y,l,b,c,t,w⟩ := h a
  cases u with | node ι s x =>
    refine ⟨A',E,ι,G,x,s,adapt Y x,l,rfl,b,c,?_,queryTests w⟩
    intro i
    obtain ⟨j,_,k⟩ := (matching.mp (C.split v)).1 i
    rw [← samePage (Y:=Y) k.symm]
    exact t j

theorem Prior.fixed (h : Prior Z U A B L₀ C) : Fixed Z U C.shelf A B L₀ :=
  ⟨h.tests.original,h.label,h.unit,h.bool,h.sorts,h.graph,h.covers,booksAt h.books,
   conflict h.trials⟩

end Grid
end
end CountableGround

#print axioms CountableGround.Grid.Prior.fixed
