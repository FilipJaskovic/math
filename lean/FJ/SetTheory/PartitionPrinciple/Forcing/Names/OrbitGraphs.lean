import FJ.SetTheory.PartitionPrinciple.Forcing.Names.GroundClauses
import FJ.SetTheory.PartitionPrinciple.Forcing.Names.FibreRecord

/-! Apply the first-stage tests to the explicit union of translates.
The gate restricts *all* mentioned tables to the original ground stock,
even before passing through the first filter. -/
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

open Fixing Language Clauses

variable {P : Type 1} [Action H P] (g : Through H Ω P)
  (c : Coding H Ω (Above q) M)

theorem guard_reads {R : Rows J κ q} {sig : Signals H Ω I κ}
    (T : R.Presentation sig M V A full)
    {Y : Display H Ω (Above q) M} (Y' : Names Y I)
    {s : Clauses P (Above q) (Table J κ) I} (a : c.Reads T.names Y' g s) :
    c.Reads T.names Y' g (gate R.stock s) := by
  intro u r w z
  constructor
  · intro v
    obtain ⟨b,h,k⟩ := (a _ _ _ _).mp v
    obtain ⟨_,_,⟨x,rfl,_⟩,_⟩ := v
    exact ⟨b,h,k,x.property.1,x.property.2.1⟩
  rintro ⟨b,h,k,_⟩
  exact (a _ _ _ _).mpr ⟨b,h,k⟩


variable {Z : Data J p q H κ M V A full} {R : Rows J κ q} {a : Marked J κ}
  {u : Ω} {d : Cone (Above q)}
namespace Arrays
open Rows.Presentation
variable (U : Arrays Z R a Ω)

variable (T : R.Presentation U.sig M V A full) (dbl : Double M)
  (s : Grounds P (Above q) (Table J κ) I)
  (faith : ∀ g h : G, (∀ i : I, g • i = h • i) → g = h)

/-- Restrict to supported spellings *before* naming the translated graphs. -/
def gated : Grounds P (Above q) (Table J κ) I where
  lowOut := gate R.stock s.lowOut
  lowIn := s.lowIn
  highOut := gate R.stock s.highOut
  highIn := s.highIn

theorem permitted (h : U.Readings g T c dbl s) :
    U.Readings g T c dbl (gated (R:=R) s) :=
  ⟨guard_reads g c T _ h.lowOut, h.lowIn,guard_reads g c T _ h.highOut,h.highIn⟩


include faith in
theorem opened (u : Ω) :
    atFirst (T.group.orbitLists R.stock s) (g.has u) =
      U.entries g T dbl (gated (R:=R) s) u := by
  unfold atFirst Fixing.orbitLists translateRows translateLabels
  rw [orbit_eq (T.group.rotation faith) (authentic H I),
      orbit_eq (authentic H I) (authentic H I),
      orbit_eq (authentic H (DoubleAt I)) (authentic H I),
      orbit_eq (T.group.rotation faith) (authentic H I)]
  rfl

include faith in
theorem first (u : Ω) (k : R.checks (U.bit u))
    (o : U.options T c dbl) (h : U.Readings g T c dbl s) :
    (R.language T.wide (T.resolves u) k).casesAt
      (J.has p) (inParents Z) (inOuter Z)
        (atFirst (T.group.orbitLists R.stock s) (g.has u)) := by
  rw [opened g U T dbl s faith]
  exact U.boundedCases g T c dbl _ u k o (U.permitted g c T dbl s h)


theorem second (base : Supports p R.domain) (u : Ω)
    (k : tests c (parents Z).names (Z.book U.sig.toReadout base).names)
    (w : Clauses P (Above q) I I)
    (h : c.Reads (parents Z).names (Z.book U.sig.toReadout base).names g w)
    {f : Above q → I → Prop} (b : recorded J R.domain f) (z : determined J R.domain) :
    Checked (Tokens.simple (inParents Z)) (Tokens.simple f)
      ((translateLabels H w).slice (g.has u)) := by
  rw [← U.inDomain_eq u b z]
  unfold translateLabels
  rw [orbit_eq (authentic H I) (authentic H I)]
  exact U.boundedFibre g c base u k w h

end Arrays
end Ground
end
end DiagramForcing
open DiagramForcing.Ground.Arrays
#print axioms first
#print axioms second
