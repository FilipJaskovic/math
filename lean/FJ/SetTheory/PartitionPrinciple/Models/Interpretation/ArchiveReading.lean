import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.OldArchive

/-! From readings of the names in the archive to the statements
of the material comparison theorem. All chosen names in the proof
are taken for the particular argument under consideration. -/
namespace Material
open SymmetricTree DiagramForcing ProductName LocalClasses
open DiagramStage.Construction.Setup
open LiftedProbe (Order)
open Language Sets
universe u
variable {V : Type u} [Language V]
    {D N κ E : Type 1} [Order D] {B : V}
namespace Evidence

variable (A : Dictionary) (F : labels N → κ → Bool) (d : Cone D)


open Ground (Above FibreInventory)
open Tree
variable (O : Point D N κ → Prop)

variable {A F d O} {R : Roster D N}
namespace Realization

variable (r : Realization F d O V)
include r

theorem check {x : Pure} (h : constantIn O x) : Internal V x := by
  obtain ⟨z,t⟩ := r.sound _ h
  exact ⟨z,t.change (Name.val_constant x)⟩

theorem order (h : oldOrder A O E) : ordered A V E := by
  obtain ⟨o,k,t⟩ := h
  obtain ⟨a,w⟩ := r.check k
  obtain ⟨l,v⟩ := r.check t
  exact ⟨a,l,o,w,v⟩

theorem request (t : ∃ p, d.seen p) (h : searched A F d O E) : requests A F d V E := by
  intro w
  obtain ⟨u,b,e⟩ := r.full w
  obtain ⟨C,Q,o,Y,g,k,l⟩ := h _ b
  exact ⟨u,e,k.resolve t (fun q => ⟨r.order (l q).1,r.sound _ (l q).2⟩)⟩

theorem arbitrary (t : ∃ p, d.seen p) (f : Function.Injective F)
    (m : Read (A.pure (S κ) (Atomic.child F)) B) (h : entered A F d O) :
    lists F d B := by
  intro z
  obtain ⟨u,v,e⟩ := r.full z
  obtain ⟨K,E,ι,G,x,s,Y,c,rfl,n,o,k,j⟩ := h u v
  have q : K.pure (S κ) (Atomic.child F) = A.pure (S κ) (Atomic.child F) := by
    simp only [ProductName.L,Dictionary.pure,c]
  refine ⟨K,E,_,_,?_,e,r.sound _ n,r.order o,Y.evaluate K F d f k s,r.request t j⟩
  rw [← q] at m
  exact m.set

theorem localTests [Sets V] (h : compared A F d O) (B : V) : tables A F d B := by
  intro u v _ _
  obtain ⟨x,a,g⟩ := r.full u
  obtain ⟨y,b,l⟩ := r.full v
  obtain ⟨W,C,P,P',q,t,R,T,K,j,w,s,z,e,c⟩ := h x y a b
  exact ⟨x,y,g,l,W,C,P,P',q,t,R,T,K,j,w,s,z,r.order e,r.sound _ c⟩

theorem rowTests (h : resolved A F d O R) (a : R.held d)
    (f : Function.Injective F) : fibres A F d V (R.map F d) := by
  intro j u
  obtain ⟨P,q,Y,s,v,g,x,y,z⟩ := h j u
  obtain ⟨m,t⟩ := g.regions F d a f s
  exact ⟨P,q,Y,s,v,g.up,m,t,r.sound _ x,r.sound _ y,r.sound _ z⟩

theorem proposals (h : challenged A F d O) : conflicts A F d V := by
  intro j
  obtain ⟨x,c,v⟩ := r.full j
  obtain ⟨C,U,o,T,R,m,k⟩ := h x c
  exact ⟨x,C,U,o,T,R,m,v,k⟩

theorem extract [Sets V] (g : Archive A F d O R) :
    ∃ B H y : V, Seen A F B H y (R.map F d) ∧ Tests A F d B (R.map F d) := by
  obtain ⟨B,l⟩ := r.sound _ (g.sorts false)
  obtain ⟨H,u⟩ := r.sound _ (g.sorts true)
  obtain ⟨y,b⟩ := r.sound _ g.graph
  have z := l.change (Roster.sides false g.seen)
  have m : Seen A F B H y (R.map F d) :=
    ⟨z,u.change (Roster.sides true g.seen),b.change (R.representation g.seen),
      Roster.total g.covered g.distinct⟩
  exact ⟨B,H,y,m,g.distinct,⟨r.check g.unit,fun k => r.check (g.bool k)⟩,
    r.arbitrary g.seen g.distinct m.children g.registers,r.localTests g.pairs B,
    r.rowTests g.rows g.covered g.distinct,r.proposals g.tests⟩

theorem result [Sets V] [Pairing V] (em : Bivalent V) (g : Archive A F d O R) :
    PP V ∧ ¬FB V := by
  obtain ⟨B,H,y,m,t⟩ := r.extract g
  exact separation em m t

end Realization
end Evidence
end Material

#print axioms Material.Evidence.Realization.result
