import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.EvidenceFibre
import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.DirectSums

/-! Only an individual proposed injection needs a name and a
decision table. The table can use the ground set of parent lists,
even in an extension with new countable sequences. -/
namespace Material
open SymmetricTree DiagramForcing ProductName LocalClasses
open DiagramStage.Construction.Setup
open LiftedProbe (Order)
open Language Sets
universe u
variable {V : Type u} [Language V] [Sets V] [Pairing V]
    {D N κ E : Type 1} [Order D] {B H r a l : V}
namespace Evidence

variable (A : Dictionary) (F : labels N → κ → Bool) (d : Cone D)



open Assemble
open DiagramStage.Construction.Setup.SumTest (proposed)

structure Triples (N U : Type 1) where
  tag : U → labels N
  left : U → labels N
  right : U → labels N
  ok : U → Prop
  full : ∀ a b c : labels N, a.1 = true → b.1 = true → c.1 = true →
    ∃ u, ok u ∧ tag u = a ∧ left u = b ∧ right u = c

variable {C U : Type 1}

def fails [Order C] (T : Triples N U) (R : U → labels N → DiagramForcing.Value C)
    (t : C) :=
  (∃ x i j, (R x i).holds t ∧ (R x j).holds t ∧ i ≠ j) ∨
    ∃ i : labels N, i.1 = false ∧ ∀ u, t ≤ u → ∀ x, T.ok x → ¬(R x i).holds u

structure Trial [Order C] (T : Triples N U)
    (R : U → labels N → DiagramForcing.Value C)
    (m : C → Node D (labels N) κ) (w : Pure) : Prop where
  directed : ∀ s t, on F d (m s) → on F d (m t) → ∃ r, s ≤ r ∧ t ≤ r
  query : ∀ x i, (∃ b, on F d (m b) ∧ (R x i).holds b) ↔
    proposed w A (reads F (T.tag x),reads F i)
      (reads F (T.left x),reads F (T.right x))
  conflict : ∃ t, on F d (m t) ∧ fails T R t

def conflicts (V : Type u) [Language V] :=
  ∀ j : V, ∃ (u : Point D N κ) (C U : Type 1) (_ : Order C)
    (T : Triples N U) (R : U → labels N → DiagramForcing.Value C)
    (m : C → Node D (labels N) κ), Read (value F d u) j ∧ Trial A F d T R m (value F d u)


variable {A F d} {R : Rel κ}

theorem Trial.excludes [Order C] {T : Triples N U}
    {Q : U → labels N → DiagramForcing.Value C}
    {m : C → Node D (labels N) κ} {w : Pure}
    (k : Trial A F d T Q m w)
    (fi : Function.Injective F) (h : OntoRows (Atomic.child F) (parents F) R) :
    ¬ Injects (taggedRows (parents F) R)
      (Visible.both _ (parents F)) (proposed w A) := by
  intro j
  obtain ⟨t,u,⟨x,i,b,v,z,ne⟩|⟨i,y,n⟩⟩ := k.conflict
  · exact ne (ProductName.injective fi (congrArg Prod.snd
      (j.unique ((k.query x i).mp ⟨t,u,v⟩) ((k.query x b).mp ⟨t,u,z⟩))))
  obtain ⟨z,e⟩ := (h.domain (reads F i)).mpr ⟨i,y,rfl⟩
  obtain ⟨s,v,rfl⟩ := (h.range z).mp ⟨_,e⟩
  obtain ⟨⟨l,r⟩,a⟩ := (j.defined (reads F s,reads F i)).mp ⟨⟨s,v,rfl⟩,e⟩
  obtain ⟨⟨l',hl,rfl⟩,⟨r',hr,rfl⟩⟩ := j.within a
  obtain ⟨x,b,o,p,q⟩ := T.full s l' r' v hl hr
  obtain ⟨c,g,f⟩ := (k.query x i).mpr (by rw [o,p,q]; exact a)
  obtain ⟨d,w,z⟩ := k.directed _ _ u g
  exact n _ w _ b ((Q x i).stronger z f)

theorem gap (fam : Family A F B H r R) (fi : Function.Injective F)
    (bad : conflicts A F d V) : Gap H r := by
  intro j
  obtain ⟨u,C,U,o,T,Q,m,v,k⟩ := bad j
  exact fam.graph.deny fam.adults v (k.excludes fi fam.correct)

end Evidence
end Material

#print axioms Material.Evidence.gap
