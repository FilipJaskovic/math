import FJ.SetTheory.PartitionPrinciple.Forcing.Queries.RouteQuery
import FJ.SetTheory.PartitionPrinciple.Forcing.Names.JointTests

/-! Four actual sets of ground clauses, and a set of dense tests
that guarantees all four evaluations in the first extension. -/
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

def classes := ClassQuery.book R Z.chart k.records Z.pack

def outSmall := k.recipe.assign (k.classes R) (parentBook Z)
def outLarge := k.recipe.assign (k.classes R) (allBook Z)
def into := k.recipe.assign (parentBook Z) (subset Z.pos R.domain)
def doubled := k.recipe.assign (tagged k.twice.pack Z.pos (inOuter Z)) (subset Z.pos R.domain)

variable (e : a.dia = p)
def mainClauses : Grounds (Z.basis e).Below (Above q) (Table J κ) I where
  lowOut := Program.clauses (k.outSmall R) (Z.basis e)
  lowIn := Program.clauses (k.into R) (Z.basis e)
  highOut := Program.clauses (k.outLarge R) (Z.basis e)
  highIn := Program.clauses (k.doubled R) (Z.basis e)

def mainTests (P : Bits I κ → Prop) :=
  Program.required (H:=H) (k.outSmall R) (Fixing.admit R.stock) P ∨
  Program.required (H:=H) (k.into R) (fun _ _ => True) P ∨
  Program.required (H:=H) (k.outLarge R) (Fixing.admit R.stock) P ∨
  Program.required (H:=H) (k.doubled R) (fun _ _ => True) P

theorem main_dense {P : Bits I κ → Prop} (h : k.mainTests R P) (c : Bits I κ) :
    c.Dense P := by
  rcases h with a|a|a|a <;> exact Program.dense _ _ a c

variable {R}

theorem main_read (stable : R.stock.Stable) (o : ArrayOrbit Z R a) (member : o.inside F)
    (gen : ∀ P, k.mainTests R P → ∃ b : Bits I κ, b.Read F ∧ P b) :
    k.Evaluated stable e (k.mainClauses R e) F := by
  have l : (Z.basis e).base.Read F := o.live _ member
  have nc (u : o.Member) : (k.classes R).Correct u.val (k.table stable o).names u :=
    ClassQuery.forClasses k.records (k.table stable o) rfl u
  have nd (u : o.Member) : (subset Z.pos R.domain).Correct u.val
      (domain Z.pos o.arrays.sig R).names u :=
    ofSubset _ _ o.arrays.sig R.fixed u
  constructor
  · apply Program.evaluate (k.outSmall R) _ _ o member l
      (fun _ h => gen _ (.inl h))
    exact fun u r w _ i => (k.recipe_correct o u).assign_iff (nc u) (ofParents Z u) r w i
  · apply Program.evaluate (k.into R) _ _ o member l
      (fun _ h => gen _ (.inr (.inl h)))
    exact fun u r w _ i => (k.recipe_correct o u).assign_iff (ofParents Z u) (nd u) r w i
  · apply Program.evaluate (k.outLarge R) _ _ o member l
      (fun _ h => gen _ (.inr (.inr (.inl h))))
    exact fun u r w _ i => (k.recipe_correct o u).assign_iff (nc u) (ofBoth Z u) r w i
  apply Program.evaluate (k.doubled R) _ _ o member l
    (fun _ h => gen _ (.inr (.inr (.inr h))))
  exact fun u r w _ i => (k.recipe_correct o u).assign_iff (ofExtra Z k.twice u) (nd u) r w i

end Rules
end Ground
end
end DiagramForcing
open DiagramForcing.Ground.Rules
#print axioms main_dense
#print axioms main_read
