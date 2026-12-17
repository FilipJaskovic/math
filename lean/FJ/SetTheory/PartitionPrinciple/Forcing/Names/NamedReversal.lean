import FJ.SetTheory.PartitionPrinciple.Forcing.Names.ComparisonNames

/-! Separate the proof in the outer model from the final calculation
inside the symmetric one. The latter uses only the values of ten
names, together with a wellorder of the ground index of the old list. -/
namespace DiagramForcing
open LiftedProbe (Order)
open DiagramSelection
open Ground (Packet)
noncomputable section
open LocalClasses

variable {D I G κ : Type 1} [Order D] [Group G] [Action G I] [Action G D] [OrderedAction G D]
variable {J : Ground D I G} {q : D} {F : I → κ → Bool} {d : Cone D}

namespace ProductName
open Assemble
structure Values (A U : Type 1) where
  X : A → Prop
  E : A → A → Prop
  list : U → A
  parents : A → Prop
  outer : A → Prop
  graphs : Five A

namespace Values
variable {A U : Type 1} (v : Values A U)

def old (a : A) := ∃ i, v.list i = a

def holds := v.graphs.certificate v.X v.E v.old v.parents v.outer ∧
  ∀ x, v.outer x → ¬v.parents x

theorem finish (pick : Test.Pick U) (h : v.holds) :
    ∃ j, Injects (image v.X v.E) v.X j := by
  let code (a : A) (h : v.old a) := pick (fun i => v.list i = a) h
  refine v.graphs.finish h.1 pick (fun a e => (code a e).val) ?_ h.2
  intro x y e f a
  exact (code x e).property.symm.trans ((congrArg v.list a).trans (code y f).property)

end Values

def Comparison.data {U : Type 1} (T : Comparison D I κ U) (F : I → κ → Bool)
    (d : Cone D) : Values (κ → Prop) U where
  X := (S κ).eval (on F d) T.X
  E := relation F d T.E
  list := ((Many PUnit.{2} U κ).eval (on F d) T.oldList).data
  parents := (S κ).eval (on F d) T.parents
  outer := (S κ).eval (on F d) T.outer
  graphs := T.graphs F d

end ProductName
end
end DiagramForcing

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

open ArrayOrbit OneFilter
variable {r t : D} {H' : Type 1} [Group H'] [Action H' I] [Action H' (Above t)]
  [OrderedAction H' (Above t)] {Z' : Data J r t H' κ M V A full}
  {R' : Rows J κ t} {a' : Marked J κ}
  {f : Above t → I → Prop}

open ProductName Assemble
namespace Alongside
variable (B : Alongside Z R a Z' R' a' f)
  (s : Grounds (Z.basis B.start).Below (Above q) (Table J κ) I)
  (w : Clauses (Z'.basis B.openAt).Below (Above t) I I)
  {d : Cone D}


theorem result (main : Exhausts Z.pos.fix) (later : Exhausts Z'.pos.fix)
    (seen : d.seen t) (fi : Function.Injective F)
    (prep : B.witnessed s w F)
    (generic : ∀ (v : R.Resolves full F) (z : R.checks F),
      OneFilter.generic (R.language Z.wide v z) J.has t d) :
    (B.terms s w).HS J ∧ ((B.terms s w).data F d).holds :=
  ⟨B.terms_HS s w main later,B.correct s w seen fi prep generic⟩

theorem reversal (seen : d.seen t) (fi : Function.Injective F)
    (prep : B.witnessed s w F)
    (generic : ∀ (v : R.Resolves full F) (z : R.checks F),
      OneFilter.generic (R.language Z.wide v z) J.has t d)
    (pick : Test.Pick (Subtype (J.has p))) :
    ∃ j, Injects (Assemble.image (ProductName.value F d R.domain)
      (fun y z => ∃ i, reads F i = y ∧ ProductName.value F d (R.row i) z))
      (ProductName.value F d R.domain) j := by
  have k : ((B.terms s w).data F d).holds := B.correct s w seen fi prep generic
  have h := Values.finish _ pick k
  dsimp only [Comparison.data,terms] at h
  rwa [edges_eval R ⟨_,seen⟩,table_eval ⟨_,seen⟩] at h

end Alongside
end Ground
end
end DiagramForcing

#print axioms DiagramForcing.ProductName.Values.finish
#print axioms DiagramForcing.Ground.Alongside.result
#print axioms DiagramForcing.Ground.Alongside.reversal
