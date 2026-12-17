import FJ.SetTheory.PartitionPrinciple.Forcing.Names.UniformPowers

/-! Retain the old table set as a list indexed by a fixed type.
Closure under mixing and transport can be recorded in statements
quantifying only over old elements. -/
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

variable {U : Type 1}
structure ListOfTables (J : Ground D I G) (κ U : Type 1) where
  atCode : U → Table J κ
  permutes : ∀ g : G, ∀ t, ∃ s, ∀ i m,
    (atCode s i).holds m ↔ (atCode t (Inv.inv g • i)).holds (Inv.inv g • m)
  combines : ∀ t (p s : Marked J κ), ∃ u, ∀ i m, (atCode u i).holds m ↔
    ∀ v, m ≤ v → ∃ w, v ≤ w ∧ ∃ g : G, J.Fix p.dia g ∧ g • s ≤ w ∧
      (atCode t (Inv.inv g • i)).holds (Inv.inv g • w)

namespace ListOfTables

/-- Take this list before passing to the binary extension. -/
def all (J : Ground D I G) (κ : Type 1) : ListOfTables J κ (Table J κ) where
  atCode := id
  permutes g t := ⟨send g t, fun _ _ => Iff.rfl⟩
  combines t p s := ⟨(Marked.space J κ).mix p s t, fun _ _ => Iff.rfl⟩

variable (Q : ListOfTables J κ U)

/-- In the extension, a table qualifies only by agreeing with one
of the specified old columns at every label and condition. -/
def stock : Stock J κ where
  allows X := ∃ t, Q.atCode t = X
  mixing := by
    rintro _ ⟨t,rfl⟩ p s
    obtain ⟨u,h⟩ := Q.combines t p s
    exact ⟨u,funext (fun i => Value.ext (h i))⟩

theorem stable : Q.stock.Stable := by
  rintro g _ ⟨t,rfl⟩
  obtain ⟨s,h⟩ := Q.permutes g t
  exact ⟨s,funext (fun i => Value.ext (h i))⟩

theorem all_stock (X : Table J κ) : (all J κ).stock.allows X :=
  ⟨X,rfl⟩

end ListOfTables


/-- Boolean values of two atomic tests, restricted to child labels
for the subset and to pairs of child labels for the relation. -/
structure Membership (J : Ground D I G) (κ : Type 1) where
  X : Table J κ
  E : I → Table J κ

namespace Membership
variable (m : Membership J κ)

def agrees (g : G) :=
  (∀ i t, (m.X (g • i)).holds (g • t) ↔ (m.X i).holds t) ∧
  (∀ i j t, (m.E (g • i) (g • j)).holds (g • t) ↔ (m.E i j).holds t)

theorem move {X Y : Table J κ}
    (h : ∀ i t, (Y (g • i)).holds (g • t) ↔ (X i).holds t) : send g X = Y := by
  funext i
  apply Value.ext
  intro t
  have e := (h (Inv.inv g • i) (Inv.inv g • t)).symm
  rwa [undoAct,undoAct] at e

variable (Q : ListOfTables J κ U)

def rows (base : ∀ g : G, J.Fix q g → m.agrees g)
    (given : ∀ i, ∃ u, Q.atCode u = m.E i) : Rows J κ q where
  stock := Q.stock
  domain := m.X
  row := m.E
  fixed := fun g h => move (base g h).1
  row_fixed := fun g h i => move ((base g h).2 i)
  admitted := given

def original (base : ∀ g : G, J.Fix q g → m.agrees g) : Rows J κ q :=
  m.rows (ListOfTables.all J κ) base fun i => ⟨m.E i,rfl⟩

end Membership
end Ground
end
end DiagramForcing
open DiagramForcing.Ground
#print axioms ListOfTables.all
#print axioms ListOfTables.stable
#print axioms Membership.rows
