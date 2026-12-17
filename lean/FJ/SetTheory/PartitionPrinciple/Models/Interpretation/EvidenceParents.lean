import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.EvidenceConclusion

/-! The names for both sorts and the parent graph from the
ground edge tables. Only directedness and coverage of the labels
are used after the tables have been supplied. -/
namespace Material
open SymmetricTree DiagramForcing ProductName LocalClasses
open DiagramStage.Construction.Setup
open LiftedProbe (Order)
open Language Sets
universe u
variable {V : Type u} [Language V]
    {D N κ E : Type 1} [Order D] {B H r a l : V}
namespace Evidence

variable (A : Dictionary) (F : labels N → κ → Bool) (d : Cone D)


open Assemble (image OntoRows)

structure Roster (D N : Type 1) [Order D] where
  edge : D → labels N → labels N → Prop
  later : ∀ {s t i j}, s ≤ t → edge s i j → edge t i j
  single : ∀ {s i j k}, edge s i j → edge s i k → j = k
  types : ∀ {s i j}, edge s i j → i.1 = false ∧ j.1 = true

namespace Roster
variable (R : Roster D N)

def covers (i : labels N) (p : D) :=
  (∃ j, R.edge p i j) ∨ ∃ k, R.edge p k i

def held := ∀ i, ∃ p, d.seen p ∧ R.covers i p

def diagram (p : D) : Node D (labels N) κ := ⟨emptyBits _ _,p⟩

def raw (D N κ : Type 1) (b : Bool) : (S κ).Raw (Node D (labels N) κ) :=
  (L κ).build diagram (fun _ (i : labels N) => i.1 = b) label

def arcs (κ : Type 1) : (Gph (L κ) κ).Raw (Node D (labels N) κ) :=
  (Two κ).build diagram (fun p z => R.edge p z.1 z.2)
    (fun z : labels N × labels N => (label z.1,label z.2))

def side (b : Bool) : Point D N κ := A.name (S κ) (raw D N κ b)
def graph : Point D N κ := A.name (Gph (L κ) κ) (R.arcs κ)

def map := Visible.child d (reads F) R.edge

variable {A F d R}

theorem sides (b : Bool) (seen : ∃ p, d.seen p) :
    value F d (side A b) ≈ₜ
      A.pure (S κ) (image (fun i => i.1 = b) (reads F)) := by
  apply (A.evaluate _ _ _).trans
  suffices (S κ).eval (on F d) (raw D N κ b) =
      image (fun i => i.1 = b) (reads F) by rw [this]; exact Tree.Eqv.refl _
  funext u
  apply propext
  refine Form.build_eval _ _ |>.trans ?_
  constructor
  · rintro ⟨p,i,h,l,t⟩
    exact ⟨i,l,(label_eval seen i).symm.trans t⟩
  rintro ⟨i,l,rfl⟩
  obtain ⟨p,h⟩ := seen
  exact ⟨p,i,⟨fun _ _ _ t => t.elim,h⟩,l,label_eval ⟨p,h⟩ i⟩

theorem representation (R : Roster D N) (seen : ∃ p, d.seen p) :
    value F d (R.graph A) ≈ₜ typedGraph A (L κ) (L κ) (R.map F d) := by
  apply (A.evaluate _ _ _).trans
  suffices (Gph (L κ) κ).eval (on F d) (R.arcs κ) =
      (fun z => R.map F d z.1 z.2) by rw [this]; exact Tree.Eqv.refl _
  funext z
  apply propext
  refine Form.build_eval _ _ |>.trans ?_
  constructor
  · rintro ⟨p,⟨i,j⟩,hp,f,k⟩
    exact ⟨p,i,j,hp.2,f,(label_eval seen i).symm.trans (congrArg Prod.fst k),
      (label_eval seen j).symm.trans (congrArg Prod.snd k)⟩
  rintro ⟨p,i,j,l,f,u,v⟩
  exact ⟨p,(i,j),⟨fun _ _ _ e => e.elim,l⟩,f,
    Prod.ext ((label_eval seen i).trans u) ((label_eval seen j).trans v)⟩

theorem total (h : R.held d) (fi : Function.Injective F) :
    OntoRows (Atomic.child F) (parents F) (R.map F d) := by
  apply Visible.liftOnto d _ (ProductName.injective fi)
  constructor
  · rintro i j k ⟨p,g,u⟩ ⟨q,t,v⟩
    obtain ⟨r,_,l,m⟩ := d.common _ _ g t
    exact R.single (R.later l u) (R.later m v)
  · intro i
    constructor
    · rintro ⟨j,p,_,u⟩
      exact (R.types u).1
    intro g
    obtain ⟨p,t,⟨j,u⟩|⟨j,u⟩⟩ := h i
    · exact ⟨j,p,t,u⟩
    exact Bool.noConfusion (g.symm.trans (R.types u).2)
  intro j
  constructor
  · rintro ⟨i,p,_,u⟩
    exact (R.types u).2
  intro g
  obtain ⟨p,t,⟨i,u⟩|⟨i,u⟩⟩ := h j
  · exact Bool.noConfusion (g.symm.trans (R.types u).1)
  exact ⟨i,p,t,u⟩

end Roster
end Evidence
end Material

#print axioms Material.Evidence.Roster.total
