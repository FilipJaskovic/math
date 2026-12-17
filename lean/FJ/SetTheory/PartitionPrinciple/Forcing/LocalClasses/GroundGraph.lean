import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.GraphValues

/-!
The truth lemma needs to be applied only on the orbit of a given
binary array. Even if one uses that small orbit, the maximal semantic
predicate "enter" need not be a set in the ground. Instead close the
ground list of clauses of the formula under translations. A finite
derivation of a translated clause uses only ground tokens and conditions.
-/
namespace LocalClasses
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open DiagramSelection DiagramForcing
noncomputable section

variable {D G M Ω : Type 1} [Order D] [Group G] [Action G D] [OrderedAction G D]

variable [Action G Ω]

variable {P W Z A B : Type 1} [Action G P]
  {S L : Display G Ω D M} {F : Ω} {d : Cone D}

abbrev Clauses (P D W Z : Type 1) := P → D → W → Z → Prop

/-- Both directions are included so that closure makes sense without
assuming any extra action laws on token spellings. -/
inductive Translates (send : G → W → W) (give : G → Z → Z)
    (R : Clauses P D W Z) : Clauses P D W Z
  | base {p r w z} : R p r w z → Translates send give R p r w z
  | forward {p r w z} (g : G) : Translates send give R p r w z →
      Translates send give R (g • p) (g • r) (send g w) (give g z)
  | back {p r w z} (g : G) : Translates send give R (g • p) (g • r) (send g w) (give g z) →
      Translates send give R p r w z

namespace Coding
variable (c : Coding G Ω D M) (X : Names S W) (Y : Names L Z) (U : Through G Ω P)
    (R : Clauses P D W Z)

/-- Truth and forcing soundness on the arrays being used. These are
just the two directions of the forcing theorem for one formula. -/
def Reads :=
  ∀ F r w z, c.phi X Y F r w z ↔ ∃ p, U.has F p ∧ R p r w z

def hull := Translates X.send Y.send R

theorem hullFixed (g : G) (p : P) (r : D) (w : W) (z : Z) :
    hull X Y R (g • p) (g • r) (X.send g w) (Y.send g z) ↔ hull X Y R p r w z :=
  ⟨.back g, .forward g⟩

theorem safe (h : c.Reads X Y U R) {p r w z} (k : hull X Y R p r w z) :
    c.enter X Y U p r w z := by
  induction k with
  | base x => exact fun F i => (h F _ _ _).mpr ⟨_,i,x⟩
  | forward g _ ih => exact (c.fixed X Y U g ..).mpr ih
  | back g _ ih => exact (c.fixed X Y U g ..).mp ih

theorem truthOn (h : c.Reads X Y U R) : c.Truth X Y U := by
  intro F r w z e
  obtain ⟨p,k,l⟩ := (h F _ _ _).mp e
  exact ⟨p,k,c.safe X Y U R h (.base l)⟩


variable {X : Names S W} {Y : Names L Z}
  (t : Realization X F d A) (u : Realization Y F d B)

def written (a : A) (b : B) :=
  ∃ p r w z, U.has F p ∧ d.seen r ∧ hull X Y R p r w z ∧ t.name w = a ∧ u.name z = b

theorem sameValue (h : c.Reads X Y U R) :
    written U R t u = c.evaluate U t u := by
  funext a b
  apply propext
  constructor
  · rintro ⟨p,r,w,z,l,k,e,i,j⟩
    exact ⟨p,r,w,z,l,k,c.safe X Y U R h e,i,j⟩
  rintro ⟨p,r,w,z,l,k,e,i,j⟩
  obtain ⟨p',l',e'⟩ := (h F r w z).mp (e F l)
  exact ⟨p',r,w,z,l',k,.base e',i,j⟩

theorem writtenInjection (h : c.Reads X Y U R) {a b}
    (j : Assemble.Injects a b (c.evaluate U t u)) :
    Assemble.Injects a b (written U R t u) := by
  rwa [c.sameValue U R t u h]

theorem compare (h : c.Reads X Y U R) (ok : Enough S L) :
    (∀ (g : G) p r w z,
      hull X Y R (g • p) (g • r) (X.send g w) (Y.send g z) ↔ hull X Y R p r w z) ∧
    Assemble.Injects t.carrier u.carrier (written U R t u) :=
  ⟨hullFixed X Y R, c.writtenInjection U R t u h
    (c.injection U t u (c.truthOn X Y U R h) ok)⟩

end Coding
end
end LocalClasses
#print axioms LocalClasses.Coding.compare
#print axioms LocalClasses.Coding.sameValue
