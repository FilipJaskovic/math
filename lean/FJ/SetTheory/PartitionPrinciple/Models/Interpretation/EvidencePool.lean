import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.EvidenceLists

/-! The search for a common pool uses only a fixed stock of
marked conditions and a fixed list of possible supports. All
tests are on that stock, including the negative alternative. -/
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


open Tree
variable {C Q : Type 1} [Order C]
structure Demand (N E C Q : Type 1) [Order C] where
  site : Q → labels N → Prop
  rule : E → labels N → DiagramForcing.Value C

namespace Demand
variable (Y : Demand N E C Q)

def hit (q : Q) (k : E) (t : C) :=
  ∃ i, Y.site q i ∧ (Y.rule k i).holds t

def prepare (t : C) :=
  (∃ k, ∀ b, t ≤ b → ∀ i, ¬ (Y.rule k i).holds b) ∨
    ∃ q, ∀ k, DenseHere t (Y.hit q k)

def list (q : Q) : Point D N κ :=
  A.name (Many PUnit.{2} (Subtype (Y.site q)) κ) ⟨PUnit.unit,fun i => label i.val⟩

structure Checked (w : Pure) (g : Cone C) : Prop where
  actual : ∀ k i, Basis.reads g (Y.rule k i) ↔
    i.1 = false ∧ Tree.Member
      (Tree.pair PUnit.unit (A.pure (L κ) (reads F i)) ((A E).code k)) w
  prepared : ∃ t, g.seen t ∧ Y.prepare t
  targets : ∀ q k, Basis.tests g (Y.hit q k)

variable {Y A F d} {w : Pure} {g : Cone C}
theorem Checked.found (r : Y.Checked A F w g)
    (live : ∀ k : E, ∃ b, incidence A F w k b) :
    ∃ q, ∀ k : E, ∃ i : Subtype (Y.site q), ∃ b, reads F i.val = b.val ∧ incidence A F w k b := by
  obtain ⟨t,m,⟨k,h⟩ | ⟨q,f⟩⟩ := r.prepared
  · obtain ⟨⟨_,i,a,rfl⟩,v⟩ := live k
    obtain ⟨s,u,e⟩ := (r.actual k i).mpr ⟨a,v⟩
    obtain ⟨c,_,p,l⟩ := g.common _ _ m u
    exact (h c p i ((Y.rule k i).stronger l e)).elim
  refine ⟨q,fun k => ?_⟩
  obtain ⟨b,v,i,a,e⟩ := (r.targets q k).hit m (f k)
  obtain ⟨s,l⟩ := (r.actual k i).mp ⟨b,v,e⟩
  exact ⟨⟨i,a⟩,⟨_,i,s,rfl⟩,rfl,l⟩

theorem Checked.resolve (r : Y.Checked A F w g)
    (seen : ∃ p, d.seen p)
    (present : ∀ q, ordered A V (Subtype (Y.site q)) ∧
      Internal V (value F d (Y.list A q)))
    (live : ∀ k : E, ∃ b, incidence A F w k b) :
    pool A F d V E w := by
  obtain ⟨q,l⟩ := r.found live
  let t : (Many PUnit.{2} (Subtype (Y.site q)) κ).Val := ⟨PUnit.unit,fun i => reads F i.val⟩
  have e : (Many PUnit.{2} (Subtype (Y.site q)) κ).eval (on F d)
      ⟨PUnit.unit,fun i => label i.val⟩ = t :=
    Ground.Packet.ext rfl (fun i => label_eval seen i.val)
  refine ⟨_,t,_,(present q).1,(present q).2,?_,l⟩
  exact (A.evaluate (on F d) (Many PUnit.{2} (Subtype (Y.site q)) κ)
    ⟨PUnit.unit,fun i => label i.val⟩).trans (by rw [e])

end Demand
end Evidence
end Material

#print axioms Material.Evidence.Demand.Checked.resolve
