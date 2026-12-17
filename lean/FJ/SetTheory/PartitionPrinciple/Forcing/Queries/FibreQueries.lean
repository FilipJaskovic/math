import FJ.SetTheory.PartitionPrinciple.Forcing.Queries.MainQueries

/-! Binary clauses for the comparison with one prescribed fibre and
for powers of the parent set. Use only tuples that are old, such as
pairs and countable lists at the first forcing stage. -/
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


open ArrayOrbit LabelQuery
namespace Rules
variable [Cuts κ] (k : Rules Z) (R : Rows J κ q)

def outOf := k.recipe.assign (subset Z.pos R.domain) (parentBook Z)

variable {K E : Type 1} (pack : K → (E → M) → M)
  (inj : ∀ {a b x y}, pack a x = pack b y → a = b ∧ x = y)

def manyInto := k.recipe.assign (tagged pack Z.pos (inParents Z)) (parentBook Z)

variable (e : a.dia = p)
def goIn := Program.clauses (k.into R) (Z.basis e)
def goOut := Program.clauses (k.outOf R) (Z.basis e)
def goPower := Program.clauses (k.manyInto pack) (Z.basis e)

def inTests := Program.required (H:=H) (k.into R) (fun _ _ => True)
def fibreTests (P : Bits I κ → Prop) :=
  k.inTests R P ∨
  Program.required (H:=H) (k.outOf R) (fun _ _ => True) P ∨
  Program.required (H:=H) (k.manyInto pack) (fun _ _ => True) P

theorem in_dense {P : Bits I κ → Prop} (h : k.inTests R P) (c : Bits I κ) :
    c.Dense P := Program.dense _ _ h c

theorem fibre_dense {P : Bits I κ → Prop} (h : k.fibreTests R pack P) (c : Bits I κ) :
    c.Dense P := by
  rcases h with a|a|a <;> exact Program.dense _ _ a c

variable {R} (base : Supports p R.domain)
    (o : ArrayOrbit Z R a) (member : o.inside F)
include member

theorem in_read (gen : ∀ P, k.inTests R P → ∃ b : Bits I κ, b.Read F ∧ P b) :
    evaluated (Z.basis e) (fun d : ArrayOrbit Z R a => k.intoFibre d base)
      (k.goIn R e) (fun _ _ => True) F := by
  apply Program.evaluate (k.into R) (Z.basis e) _ o member (o.live _ member) gen
  exact fun u r w _ i => (k.recipe_correct o u).assign_iff (ofParents Z u)
    (ofSubset Z.pos R.domain o.arrays.sig (base.up Z.over) u) r w i

theorem fibre_read (gen : ∀ P, k.fibreTests R pack P → ∃ b : Bits I κ, b.Read F ∧ P b) :
    evaluated (Z.basis e) (fun d : ArrayOrbit Z R a => k.intoFibre d base)
      (k.goIn R e) (fun _ _ => True) F ∧
    evaluated (Z.basis e) (fun d : ArrayOrbit Z R a => k.fromFibre d base)
      (k.goOut R e) (fun _ _ => True) F ∧
    evaluated (Z.basis e) (fun d : ArrayOrbit Z R a => k.parentsPower d pack inj)
      (k.goPower pack e) (fun _ _ => True) F := by
  refine ⟨k.in_read e base o member (fun _ h => gen _ (.inl h)),?_,?_⟩
  · apply Program.evaluate (k.outOf R) (Z.basis e) _ o member (o.live _ member)
      (fun _ h => gen _ (.inr (.inl h)))
    exact fun u r w _ i => (k.recipe_correct o u).assign_iff
      (ofSubset Z.pos R.domain o.arrays.sig (base.up Z.over) u) (ofParents Z u) r w i
  apply Program.evaluate (k.manyInto pack) (Z.basis e) _ o member (o.live _ member)
    (fun _ h => gen _ (.inr (.inr h)))
  exact fun u r w _ i => (k.recipe_correct o u).assign_iff
    (ofPower pack inj Z u) (ofParents Z u) r w i

end Rules
end Ground
end
end DiagramForcing
open DiagramForcing.Ground.Rules
#print axioms fibre_dense
#print axioms fibre_read
