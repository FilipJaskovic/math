import FJ.SetTheory.PartitionPrinciple.Models.Wide.ColourSupply
import FJ.SetTheory.PartitionPrinciple.Models.Wide.OpenGraph

/-! The least available identifier of a prescribed colour is a partial
injection. Only the codes which actually occur at a vertex enter the
definition. -/

namespace LocalClasses.Ids
open LiftedProbe (Order)
open DiagramSelection DiagramForcing
noncomputable section
variable {D G M : Type 1} [Order D] [Group G] [Action G D] [OrderedAction G D]
    {A B A' B' : Family D} {s r : D}
    (a : Ids A M) (b : Ids B M) (o : Assemble.WellOrdered M) (f : M → M)

def coloured (x : A.atD r) (y : B.atD r) :=
  B.support y = A.support x ∧
    Basis.minimal o f (b.used (A.support x)) (a.run x) (b.run y)

theorem equal {x x' : A.atD r} {y y' : B.atD r}
    (k : a.coloured b o f x y) (l : a.coloured b o f x' y') : x = x' ↔ y = y' := by
  constructor
  · rintro rfl
    refine b.separates (k.1.trans l.1.symm) (o.antisymm ?_ ?_)
    · exact k.2.2 _ ⟨⟨y',l.1⟩,rfl⟩ l.2.1
    exact l.2.2 _ ⟨⟨y,k.1⟩,rfl⟩ k.2.1
  rintro rfl
  exact a.separates (k.1.symm.trans l.1) (k.2.1.symm.trans l.2.1)

theorem later (h : s ≤ r) {x : A.atD s} {y : B.atD s} (k : a.coloured b o f x y) :
    a.coloured b o f (A.inc h x) (B.inc h y) := by
  have e := B.inclusion h y
  rw [k.1] at e
  refine ⟨Family.uniqueAbove e (A.inclusion h x) rfl,?_⟩
  rw [a.natural,b.natural,← b.stable (A.inclusion h x)]
  exact k.2

theorem moveEdge {g : G} (m : Rename g A A') (t : Rename g B B')
    (a' : Ids A' M) (b' : Ids B' M)
    (u : ∀ {r} (x : A.atD r), a'.run (m.atR x) = a.run x)
    (w : ∀ {r} (x : B.atD r), b'.run (t.atR x) = b.run x)
    {x : A.atD r} {y : B.atD r} (k : a.coloured b o f x y) :
    a'.coloured b' o f (m.atR x) (t.atR y) := by
  unfold coloured
  rw [m.support,t.support,w,u,b.moved t b' w]
  exact ⟨congrArg (g • ·) k.1,k.2⟩

end
end LocalClasses.Ids
