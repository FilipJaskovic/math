import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.FrozenGraphs
import FJ.SetTheory.PartitionPrinciple.Forcing.Names.ParentLift
import FJ.SetTheory.PartitionPrinciple.Forcing.OrbitTests

/-! All sample comparisons before taking the diagram generic.
The records produced here involve no cardinal bounds that must
be checked again at the time of interpreting the diagrams. -/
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


namespace Labels

omit [Action H I] in
theorem unambiguous {W : Type 1} [Action H W] (L : Labels J q H Ω W M) :
    L.names.Unambiguous := by
  intro u r w x y a b
  exact Subtype.ext (Eq.trans (Eq.symm a) b)

end Labels

namespace Rows.Presentation
variable {R : Rows J κ q} {sig : Signals H Ω I κ}

theorem unambiguous (T : R.Presentation sig M V A full) : T.names.Unambiguous := by
  rintro u r w x y ⟨s,e,rfl⟩ ⟨t,f,rfl⟩
  exact congrArg (Quotient.mk _) (Subtype.ext (e.trans f.symm))

end Rows.Presentation


variable {Z : Data J p q H κ M V A full} {R : Rows J κ q} {a : Marked J κ}
  {u : Ω} {d : Cone (Above q)}
namespace Arrays
open Rows.Presentation
variable (U : Arrays Z R a Ω)


variable (T : R.Presentation U.sig M V A full)
  (c : Coding H Ω (Above q) M) (dbl : Double M)

abbrev tests {W L : Type 1} {X Y : Display H Ω (Above q) M}
    (S : Names X W) (B : Names Y L) :=
  ∀ u, Checked (S.tokens u) (B.tokens u) (c.phi S B u)

def options :=
  (∀ u (r : Above q) i, Sees (U.bit u) r.val (R.domain i) → J.has p i) ∨
  (tests c T.names (parents Z).names ∧
    tests c (parents Z).names (domain Z.pos U.sig R).names) ∨
  (tests c T.names (top Z.parents Z.pos).names ∧
    tests c (extra Z dbl).names (domain Z.pos U.sig R).names)


theorem checkCases (h : Z.allChildren R.domain) (base : Supports p R.domain)
    (split : Z.choice a.bits R.domain) : U.options T c dbl := by
  rcases U.casesOf h base split with s|⟨l,w⟩|y
  · left
    intro u r i m
    let d : Cone (Above q) := ⟨fun t => t = r,by
      rintro _ _ rfl rfl; exact ⟨_,rfl,Order.rfl,Order.rfl⟩⟩
    exact s u d i ⟨r,rfl,m⟩
  · exact .inr (.inl ⟨c.checkPhi _ _ T.unambiguous (parents Z).unambiguous
      (Z.spread.restricted Z.pos Z.pos.fix T l),
    c.checkPhi _ _ (parents Z).unambiguous (domain Z.pos U.sig R).unambiguous
      (Single.on_parents Z.parents Z.pos.fix w)⟩)
  exact .inr (.inr ⟨c.checkPhi _ _ T.unambiguous (top Z.parents Z.pos).unambiguous
      (Z.spread.unrestricted Z.pos Z.pos.fix _),
    c.checkPhi _ _ (extra Z dbl).unambiguous (domain Z.pos U.sig R).unambiguous
      (fits_side (Single.tags_far Z.pos dbl.pack dbl.inj Z.pos.fix PUnit.unit) y)⟩)

theorem parentPower {K E : Type 1}
    (pack : K → (E → M) → M)
    (inj : ∀ {a b x y}, pack a x = pack b y → a = b ∧ x = y) :
    tests c ((Z.parents.singles Z.pos.fix).tagged Z.pos pack inj).names (parents Z).names :=
  c.checkPhi _ _ (Labels.unambiguous _) (Labels.unambiguous _)
    (fits_side (Single.tags_near Z.pos pack inj Z.parents Z.pos.fix)
      (Z.spread.horizontal Z.pos.fix))

theorem anyPower {K E : Type 1} (W : Single J q H Ω)
    (pack : K → (E → M) → M)
    (inj : ∀ {a b x y}, pack a x = pack b y → a = b ∧ x = y) :
    tests c (W.tagged Z.pos pack inj).names (top Z.parents Z.pos).names :=
  c.checkPhi _ _ (Labels.unambiguous _) (Labels.unambiguous _)
    (Z.spread.unrestricted Z.pos Z.pos.fix _)

end Arrays


namespace Arrays

variable (U : Arrays Z R a Ω)
  (c : Coding H Ω (Above q) M)

theorem checkFibre (base : Supports p R.domain)
    (none : Avoids p R.domain Z.far a.bits)
    (yes : a.bits.Dense (Witnessed R.domain Z.near)) :
    tests c (parents Z).names (Z.book U.sig.toReadout base).names ∧
    tests c (Z.book U.sig.toReadout base).names (parents Z).names := by
  have wide := Z.lower.available (sig:=U.sig.toReadout) U.many Z.pos.fix Z.over base yes
    U.live U.findNear U.copyNear
  have limited := Z.flatItems U.sig.toReadout base (fun u => Z.low (none.none Z.above₂ (U.live u)))
  exact ⟨c.checkPhi _ _ (Labels.unambiguous _) (Labels.unambiguous _)
    (Single.on_parents Z.parents Z.pos.fix wide),
    c.checkPhi _ _ (Labels.unambiguous _) (Labels.unambiguous _)
    (fits_side limited (Z.spread.horizontal Z.pos.fix))⟩

end Arrays
end Ground
end
end DiagramForcing
open DiagramForcing.Ground.Arrays
#print axioms checkCases
#print axioms checkFibre
#print axioms parentPower
#print axioms anyPower
