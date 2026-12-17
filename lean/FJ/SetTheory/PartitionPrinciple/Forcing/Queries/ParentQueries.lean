import FJ.SetTheory.PartitionPrinciple.Forcing.Queries.CompleteQueries
import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.NamedFibre

/-! The three sets of clauses for a prescribed parent have explicit
indices. All groups and the table stock used in the binary extension
are parameters. The instance in the last section is in the ground. -/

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


structure FibreInventory (I κ P : Type 1) (q : D) where
  bits : P → Bits I κ
  parents : Above q → I → Prop
  target : Above q → I → Prop
  forward : Clauses P (Above q) I I
  backward : Clauses P (Above q) I I
  square : Clauses P (Above q) (Visible.Pair I) I

def FibreInventory.Passed {P : Type 1} (Y : FibreInventory I κ P q) (F : I → κ → Bool) :=
  Checked (Tokens.simple Y.parents) (Tokens.simple Y.target)
    (Y.forward.slice (fun c => (Y.bits c).Read F)) ∧
  Checked (Tokens.simple Y.target) (Tokens.simple Y.parents)
    (Y.backward.slice (fun c => (Y.bits c).Read F)) ∧
  Checked (Tokens.simple (packets PUnit.{2} DiagramForcing.Two Y.parents)) (Tokens.simple Y.parents)
    (Y.square.slice (fun c => (Y.bits c).Read F))

open ArrayOrbit
namespace Rules
variable [Cuts κ] (k : Rules Z) (R : Rows J κ q) (e : a.dia = p)
  (pack : PUnit.{2} → (DiagramForcing.Two → M) → M) (f : Above q → I → Prop)

def inventory : FibreInventory I κ (Z.basis e).Below q where
  bits c := c.val
  parents := inParents Z
  target := f
  forward := Fixing.translateLabels H (k.goIn R e)
  backward := Fixing.translateLabels H (k.goOut R e)
  square := Fixing.translateLabels H (k.goPower pack e)

def forFibre (P : Bits I κ → Prop) := ArrayTest Z R P ∨ k.fibreTests R pack P

theorem forFibre_dense {P} (h : k.forFibre R pack P) (c : Bits I κ) : c.Dense P :=
  h.elim (fun z => arrayDense Z R z c) (fun z => k.fibre_dense _ _ z c)

theorem collect (inj : ∀ {a b x y}, pack a x = pack b y → a = b ∧ x = y)
    (base : Supports p R.domain)
    (none : Avoids p R.domain Z.far a.bits)
    (yes : a.bits.Dense (Witnessed R.domain Z.near))
    (b : recorded J R.domain f) (z : determined J R.domain)
    (gen : ∀ P, k.forFibre R pack P → ∃ d, d.Read F ∧ P d) (live : a.bits.Read F)
    (length : DiagramForcing.Ample κ κ)
    (many : DiagramForcing.Ample κ M) :
    Function.Injective F ∧ (k.inventory R e pack f).Passed F := by
  obtain ⟨o,h⟩ := ArrayOrbit.present (Z:=Z) (R:=R) e live
    (fun _ m => gen _ (.inl m)) length many
  let u : o.Member := ⟨F,h⟩
  obtain ⟨x,y,t⟩ := k.fibre_read pack inj e base o h (fun _ m => gen _ (.inr m))
  have g := k.fibre o e base u none yes b z _ _ (atLabels _ _ _ h x) (atLabels _ _ _ h y)
  refine ⟨?_,g.1,g.2,k.power o e pack inj u _ (atLabels _ _ _ h t)⟩
  intro i j ij
  apply Classical.byContradiction
  intro a
  obtain ⟨w,n⟩ := o.arrays.sig.distinct u i j a
  exact n (congrFun ij w)

end Rules
end Ground
end
end DiagramForcing

namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable {M N κ : Type 1} [Index M] [Capacity M]


open Ground
namespace Setup.AtParent
variable {S : Setup M N} {j : labels N} {c : Bits (labels N) κ} {p : S.conditions}
    [Cuts κ] (b : AtParent S j c p) (k : Rules b.data)

def binary (P : Bits (labels N) κ → Prop) :=
  k.forFibre b.rows (two M) P

theorem dense {P : Bits (labels N) κ → Prop} (h : b.binary k P) (c : Bits (labels N) κ) :
    c.Dense P :=
  k.forFibre_dense b.rows (two M) h c

abbrev forward : b.fromOne := k.goIn b.rows (a:=b.a) rfl
abbrev backward : b.fromOne := k.goOut b.rows (a:=b.a) rfl
abbrev square : b.fromPair := k.goPower (two M) (a:=b.a) rfl

def inventory := k.inventory b.rows (a:=b.a) rfl (two M) b.sphere

theorem same {F : labels N → κ → Bool} :
    (b.inventory k).Passed F ↔ b.verified (b.forward k) (b.backward k) (b.square k) F := Iff.rfl

end Setup.AtParent
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.AtParent
#print axioms dense
#print axioms same
#print axioms DiagramForcing.Ground.Rules.collect
