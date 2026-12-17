import FJ.SetTheory.PartitionPrinciple.Forcing.Queries.BinaryQuery
import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.UniformGraphs

/-! Build queries for predicates on arrays. A rule consists of a
fixed syntax tree and a proof relating it to the predicate at every
array in the indicated family. The operations on the syntax use only
other trees, fixed index sets, and ground parameters. -/

namespace DiagramForcing
open LiftedProbe (Order)
open DiagramSelection LocalClasses
noncomputable section
variable {I κ : Type 1}
variable {Ω A B : Type 1} {σ : Ω → I → κ → Bool}

structure Rule (σ : Ω → I → κ → Bool) (P : Ω → Prop) where
  tree : Query I κ
  correct : ∀ v, tree.holds (σ v) ↔ P v

namespace Rule

variable {P Q : Ω → Prop} {r : Ω → A → Prop}

def fixed (σ : Ω → I → κ → Bool) (p : Prop) : Rule σ (fun _ => p) :=
  ⟨.fact p,fun _ => Iff.rfl⟩

def input (σ : Ω → I → κ → Bool) (c : Bits I κ) : Rule σ (fun u => c.Read (σ u)) :=
  ⟨.atom c, fun _ => Iff.rfl⟩

def change (a : Rule σ P) (k : ∀ x, P x ↔ Q x) : Rule σ Q :=
  ⟨a.tree,fun x => (a.correct x).trans (k x)⟩

def not (a : Rule σ P) : Rule σ (fun x => ¬P x) :=
  ⟨.neg a.tree,fun x => not_congr (a.correct x)⟩

def and (a : Rule σ P) (b : Rule σ Q) : Rule σ (fun x => P x ∧ Q x) :=
  ⟨.both a.tree b.tree,fun x => Query.holds_both.trans (and_congr (a.correct x) (b.correct x))⟩

def or (a : Rule σ P) (b : Rule σ Q) : Rule σ (fun x => P x ∨ Q x) :=
  ⟨.either a.tree b.tree,fun x => Query.holds_either.trans (or_congr (a.correct x) (b.correct x))⟩

def imp (a : Rule σ P) (b : Rule σ Q) : Rule σ (fun x => P x → Q x) :=
  (a.not.or b).change fun _ => ⟨fun h x => h.resolve_left (fun n => n x),
    fun k => (Classical.em _).elim (fun x => .inr (k x)) (fun n => .inl n)⟩

def iff (a : Rule σ P) (b : Rule σ Q) : Rule σ (fun x => P x ↔ Q x) :=
  ((a.imp b).and (b.imp a)).change fun _ => ⟨fun ⟨l,m⟩ => ⟨l,m⟩,fun h => ⟨h.mp,h.mpr⟩⟩

def some {p : A → Ω → Prop} (a : ∀ i, Rule σ (p i)) :
    Rule σ (fun x => ∃ i, p i x) :=
  ⟨.any A (fun i => (a i).tree),fun x => exists_congr (fun i => (a i).correct x)⟩

def every {p : A → Ω → Prop} (a : ∀ i, Rule σ (p i)) :
    Rule σ (fun x => ∀ i, p i x) :=
  ⟨.all A (fun i => (a i).tree),fun x =>
    Query.holds_all.trans (forall_congr' fun i => (a i).correct x)⟩

def first (o : Assemble.WellOrdered A) (m : ∀ v, ∃ i, r v i)
    (a : ∀ i, Rule σ (fun v => r v i)) (i : A) :
    Rule σ (fun v => (o.take _ (m v)).val = i) :=
  ((a i).and (every fun j => (a j).imp (fixed σ (o.le i j)))).change fun v => by
    constructor
    · rintro ⟨x,k⟩
      exact o.antisymm (o.first _ (m v) i x) (k _ (o.take _ (m v)).property)
    intro e
    subst i
    exact ⟨(o.take _ _).property,o.first _ _⟩

end Rule
end
end DiagramForcing
open DiagramForcing.Rule
#print axioms first
