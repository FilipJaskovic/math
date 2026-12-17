import FJ.SetTheory.PartitionPrinciple.Forcing.Names.UniformTests
import FJ.SetTheory.PartitionPrinciple.Forcing.Names.PowerClauses

/-! The formulas on full label spaces are asked relative to the
same set of translated arrays as the quotient formulas. -/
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
variable [Cuts κ]
namespace Rules

variable {Z : Data J p q H κ M V A full} {R : Rows J κ q} {a : Marked J κ}

variable (k : Rules Z) (o : ArrayOrbit Z R a) (e : a.dia = p)
  (base : Supports p R.domain)

theorem fibre (u : o.Member)
    (none : Avoids p R.domain Z.far a.bits)
    (yes : a.bits.Dense (Witnessed R.domain Z.near))
    {f : Above q → I → Prop} (b : recorded J R.domain f) (z : determined J R.domain)
    (s t : Clauses (Z.basis e).Below (Above q) I I)
    (hs : o.truth (Z.basis e) (fun b => k.intoFibre b base) s)
    (ht : o.truth (Z.basis e) (fun b => k.fromFibre b base) t) :
    Checked (Tokens.simple (inParents Z)) (Tokens.simple f)
      ((Fixing.translateLabels H s).slice (fun c => c.val.Read u.val)) ∧
    Checked (Tokens.simple f) (Tokens.simple (inParents Z))
      ((Fixing.translateLabels H t).slice (fun c => c.val.Read u.val)) :=
  o.arrays.twoWays (o.arrays.via e) (k.route o) base u none yes s t
    (o.read _ _ _ _ _ rfl hs) (o.read _ _ _ _ _ rfl ht) b z

variable {K L : Type 1} (pack : K → (L → M) → M)
  (inj : ∀ {a b x y}, pack a x = pack b y → a = b ∧ x = y)

def parentsPower := (k.route o).phi
    ((Z.parents.singles Z.pos.fix).tagged Z.pos pack inj).names (parents Z).names

theorem power (u : o.Member) (s : Clauses (Z.basis e).Below (Above q) (Packet K L I) I)
    (t : o.truth (Z.basis e) (fun b => k.parentsPower b pack inj) s) :
    Checked (Tokens.simple (packets K L (inParents Z))) (Tokens.simple (inParents Z))
      ((Fixing.translateLabels H s).slice (fun c => c.val.Read u.val)) :=
  Arrays.power (o.arrays.via e) (k.route o) pack inj s Z u
    (o.read _ _ _ _ _ rfl t)

end Rules
end Ground
end
end DiagramForcing
open DiagramForcing.Ground.Rules
#print axioms fibre
#print axioms power
