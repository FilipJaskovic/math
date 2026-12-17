import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.VisibleAlternatives
import FJ.SetTheory.PartitionPrinciple.Forcing.Names.FreezeBridge

/-!
The certificate on labels uses exactly the evaluations of the five
displayed product names, before doing any composition or selection.
Here a name for a graph is a list of clauses and names for its entries.
-/

namespace LocalClasses
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open DiagramSelection DiagramForcing
noncomputable section

variable {D I W Z : Type 1} [Order D]

open Assemble DiagramForcing.Ground
variable {P A B : Type 1}

namespace Clauses

def slice (E : Clauses P D W Z) (active : P → Prop) (r : D) (w : W) (z : Z) :=
  ∃ p, active p ∧ E p r w z

def denotation (E : Clauses P D W Z) (active : P → Prop) (d : Cone D)
    (l : W → A) (f : Z → B) (a : A) (b : B) :=
  ∃ p r w z, active p ∧ d.seen r ∧ E p r w z ∧ l w = a ∧ f z = b

theorem simple (E : Clauses P D W Z) (active : P → Prop) (d : Cone D)
    (l : W → A) (f : Z → B) :
    relabel l f (rowsAt d (E.slice active)) = E.denotation active d l f := by
  funext a b
  apply propext
  constructor
  · rintro ⟨w,z,⟨r,t,p,u,h⟩,rfl,rfl⟩
    exact ⟨p,r,w,z,u,t,h,rfl,rfl⟩
  rintro ⟨p,r,w,z,u,t,h,rfl,rfl⟩
  exact ⟨w,z,⟨r,t,p,u,h⟩,rfl,rfl⟩

theorem classes (E : Clauses P D W I) (active : P → Prop) (d : Cone D)
    (L : Language D I W) (l : W → A → Prop) (f : I → A)
    (name : ∀ w, rename f (L.contains d w) = l w) :
    relabel (rename f) f (L.byClass d (E.slice active)) = E.denotation active d l f := by
  funext a b
  apply propext
  constructor
  · rintro ⟨_,z,⟨r,w,t,⟨p,u,h⟩,rfl⟩,rfl,rfl⟩
    exact ⟨p,r,w,z,u,t,h,(name w).symm,rfl⟩
  rintro ⟨p,r,w,z,u,t,h,rfl,rfl⟩
  exact ⟨_,z,⟨r,w,t,⟨p,u,h⟩,rfl⟩,name w,rfl⟩
end Clauses

namespace Language
variable {P' T : Type 1} [Order T]
  (b : Arrays.Grounds P D W I) (a : Clauses P' T I I)
  (active : P → Prop) (active' : P' → Prop)
  (d : Cone D) (e : Cone T) (f : I → A) (l : W → A → Prop)

def atFirst : Four D I W where
  lowOut := b.lowOut.slice active
  lowIn := b.lowIn.slice active
  highOut := b.highOut.slice active
  highIn := b.highIn.slice active

/-- A ground pair is entered whenever both parts of its condition
are present. None of the checks on the interpretations are used in
this definition. -/
def atSecond : Five A where
  lowOut := b.lowOut.denotation active d l f
  lowIn := b.lowIn.denotation active d f f
  highOut := b.highOut.denotation active d l f
  highIn := b.highIn.denotation active d (packet f) f
  room := a.denotation active' e f f

variable (L : Language D I W)

theorem exactNames (name : ∀ w, rename f (L.contains d w) = l w) :
    L.graphs d e (atFirst b active) (a.slice active') f =
      atSecond b a active active' d e f l := by
  unfold graphs atFirst atSecond
  simp only [Clauses.simple,Clauses.classes _ active d L l f name]

variable {back : T → D} {has : T → I → Prop} {small : I → Prop}
  {par out : D → I → Prop} {alt F : T → I → Prop}

theorem atValues (link : FibreLink back has par out alt F)
    (main : L.casesAt small par out (atFirst b active))
    (other : Checked (Tokens.simple alt) (Tokens.simple F) (a.slice active'))
    (along : ∀ s, e.seen s → d.seen (back s))
    (cover : ∀ i, ∃ s, e.seen s ∧ has s i) (generic : L.meets d)
    (fi : Function.Injective f) (R : A → A → Prop)
    (name : ∀ w, rename f (L.contains d w) = l w)
    (row : ∀ i, L.set d i → l (L.row i) = R (f i)) :
    (atSecond b a active active' d e f l).certificate (image (L.set d) f) R
      (image small f) (image (Tokens.unionAt d par) f) (image (Tokens.unionAt d out) f) ∧
      ∀ z, image (Tokens.unionAt d out) f z → ¬ image (Tokens.unionAt d par) f z := by
  rw [← exactNames b a active active' d e f l L name]
  exact L.certifyFive link main other along cover generic f fi R
    (fun i h => (name _).trans (row _ h))

end Language
end
end LocalClasses
#print axioms LocalClasses.Language.atValues
