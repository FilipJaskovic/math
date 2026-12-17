import FJ.SetTheory.PartitionPrinciple.Forcing.Names.OrbitGraphs

/-! Bound the two directions for one fibre and the coding of ordered
pairs by one label. As in the quotient argument, all tests at this
stage range over fixed sets before the diagram filter is taken. -/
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

open Language Clauses Fixing Tokens

variable {P : Type 1} [Action H P] (g : Through H Ω P)
  (c : Coding H Ω (Above q) M)

namespace Labels

theorem freezeOrbit {W : Type 1} [Action H W] (S : Labels J q H Ω W M)
    (T : Labels J q H Ω I M) (u : Ω)
    (k : Arrays.tests c S.names T.names)
    (s : Clauses P (Above q) W I)
    (h : c.Reads S.names T.names g s) :
    Checked (simple (S.items u).has) (simple (T.items u).has)
      ((translateLabels H s).slice (g.has u)) := by
  unfold translateLabels
  rw [orbit_eq (authentic H W) (authentic H I)]
  exact (c.freeze _ _ g s h u (k u)).change (S.simpleTokens u) (T.simpleTokens u)

end Labels

variable {Z : Data J p q H κ M V A full} {R : Rows J κ q} {a : Marked J κ}
  {u : Ω} {d : Cone (Above q)}
namespace Arrays
open Rows.Presentation
variable (U : Arrays Z R a Ω)


theorem twoWays (base : Supports p R.domain) (u : Ω)
    (none : Avoids p R.domain Z.far a.bits)
    (yes : a.bits.Dense (Witnessed R.domain Z.near))
    (s t : Clauses P (Above q) I I)
    (h : c.Reads (parents Z).names (Z.book U.sig.toReadout base).names g s)
    (k : c.Reads (Z.book U.sig.toReadout base).names (parents Z).names g t)
    {f : Above q → I → Prop} (b : recorded J R.domain f) (z : determined J R.domain) :
    Checked (simple (inParents Z)) (simple f) ((translateLabels H s).slice (g.has u)) ∧
    Checked (simple f) (simple (inParents Z)) ((translateLabels H t).slice (g.has u)) := by
  obtain ⟨first,second⟩ := U.checkFibre c base none yes
  rw [← U.inDomain_eq u b z]
  exact ⟨Labels.freezeOrbit g c _ _ u first s h,Labels.freezeOrbit g c _ _ u second t k⟩


variable {K E : Type 1} (pack : K → (E → M) → M)
  (inj : ∀ {a b x y}, pack a x = pack b y → a = b ∧ x = y)
  (s : Clauses P (Above q) (Packet K E I) I)

def packets {D : Type 1} (K E : Type 1) (X : D → I → Prop) (r : D) (x : Packet K E I) :=
  ∀ n, X r (x.data n)

theorem power (Z : Data J p q H κ M V A full) (u : Ω)
    (h : c.Reads ((Z.parents.singles Z.pos.fix).tagged Z.pos pack inj).names
      (parents Z).names g s) :
    Checked (simple (packets K E (inParents Z))) (simple (inParents Z))
      ((translateLabels H s).slice (g.has u)) :=
  Labels.freezeOrbit g c _ _ u (parentPower (Z:=Z) c pack inj) s h

theorem toBoth (Z : Data J p q H κ M V A full) (u : Ω)
    (Y : Single J q H Ω)
    (h : c.Reads (Y.tagged Z.pos pack inj).names (top Z.parents Z.pos).names g s) :
    Checked (simple (packets K E (Y.atD u))) (simple fun r i => inParents Z r i ∨ inOuter Z r i)
      ((translateLabels H s).slice (g.has u)) :=
  Labels.freezeOrbit g c _ _ u (anyPower (Z:=Z) c Y pack inj) s h

end Arrays
end Ground
end
end DiagramForcing
open DiagramForcing.Ground.Arrays
#print axioms twoWays
#print axioms power
#print axioms toBoth
