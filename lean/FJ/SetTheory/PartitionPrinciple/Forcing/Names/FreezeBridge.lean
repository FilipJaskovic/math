import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.FrozenReversal

/-!
Instantiate the bounded tests with the actual clause tables. No diagram
generic appears here. The only forcing premise concerning each new
graph is the ordinary two-sided truth lemma on the orbit of the array.
-/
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


variable {Z : Data J p q H κ M V A full} {R : Rows J κ q} {a : Marked J κ}
  {u : Ω} {d : Cone (Above q)}
namespace Arrays
open Rows.Presentation
variable (U : Arrays Z R a Ω)

open Language Tokens

variable {P : Type 1} [Action H P] (g : Through H Ω P)
  (T : R.Presentation U.sig M V A full)
  (c : Coding H Ω (Above q) M) (dbl : Double M)

structure Grounds (P D W I : Type 1) where
  lowOut : Clauses P D W I
  lowIn : Clauses P D I I
  highOut : Clauses P D W I
  highIn : Clauses P D (DoubleAt I) I

variable (s : Grounds P (Above q) (Table J κ) I)

structure Readings : Prop where
  lowOut : c.Reads T.names (parents Z).names g s.lowOut
  lowIn : c.Reads (parents Z).names (domain Z.pos U.sig R).names g s.lowIn
  highOut : c.Reads T.names (top Z.parents Z.pos).names g s.highOut
  highIn : c.Reads (extra Z dbl).names (domain Z.pos U.sig R).names g s.highIn

def entries (u : Ω) : Four (Above q) I (Table J κ) where
  lowOut := Coding.atArray T.names (parents Z).names g s.lowOut u
  lowIn := Coding.atArray (parents Z).names (domain Z.pos U.sig R).names g s.lowIn u
  highOut := Coding.atArray T.names (top Z.parents Z.pos).names g s.highOut u
  highIn := Coding.atArray (extra Z dbl).names (domain Z.pos U.sig R).names g s.highIn u

def inParents (Z : Data J p q H κ M V A full) (r : Above q) (i : I) :=
  J.has r.val i ∧ Z.parents.parent i

def inOuter (Z : Data J p q H κ M V A full) (r : Above q) (i : I) :=
  J.has r.val i ∧ ¬J.has (Z.window.part r).val i

theorem boundedCases (u : Ω) (k : R.checks (U.bit u))
    (o : U.options T c dbl) (h : U.Readings g T c dbl s) :
    (R.language T.wide (T.resolves u) k).casesAt
      (J.has p) (inParents Z) (inOuter Z) (U.entries g T dbl s u) := by
  have x := T.rowTokens u k
  have p₁ := (parents (Ω:=Ω) Z).simpleTokens u
  have x₁ := (domain Z.pos U.sig R).simpleTokens u
  rcases o with e|⟨l,y⟩|⟨f,v⟩
  · exact .inl fun r i m => e u r i m.2
  · exact .inr (.inl ⟨(c.freeze _ _ g _ h.lowOut u (l u)).change x p₁,
      (c.freeze _ _ g _ h.lowIn u (y u)).change p₁ x₁⟩)
  exact .inr (.inr ⟨(c.freeze _ _ g _ h.highOut u (f u)).change x
    ((top Z.parents Z.pos).simpleTokens u),
    (c.freeze _ _ g _ h.highIn u (v u)).change ((extra Z dbl).simpleTokens u) x₁⟩)

variable (base : Supports p R.domain)

abbrev inDomain (U : Arrays Z R a Ω) (u : Ω) (r : Above q) (i : I) :=
  J.has r.val i ∧ Sees (U.bit u) r.val (R.domain i)

theorem boundedFibre (u : Ω)
    (k : tests c (parents Z).names (Z.book U.sig.toReadout base).names)
    (s : Clauses P (Above q) I I)
    (h : c.Reads (parents Z).names (Z.book U.sig.toReadout base).names g s) :
    Checked (simple (inParents Z)) (simple (U.inDomain u))
      (Coding.atArray (parents Z).names (Z.book U.sig.toReadout base).names g s u) :=
  (c.freeze _ _ g _ h u (k u)).change ((parents Z).simpleTokens u)
    ((Z.book U.sig.toReadout base).simpleTokens u)

end Arrays
end Ground
end
end DiagramForcing

open DiagramForcing.Ground.Arrays
#print axioms boundedCases
#print axioms boundedFibre
