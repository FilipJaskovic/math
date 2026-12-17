import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.EvidenceParents

/-! A record for one fibre. The two regions in a graph name
are compared to the fixed edge table pointwise, in the ground. -/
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


open Ground (FibreInventory Above)
open Tokens
open Assemble (image)
namespace Roster
variable (R : Roster D N) {q : D} {P : Type 1}
    (Y : FibreInventory (labels N) κ P q) (j : labels N)

structure Region : Prop where
  up : Visible.closed Y.parents
  parent : ∀ r i, Y.parents r i → i.1 = true
  reached : ∀ r i k, R.edge r.val k i → Y.parents r i
  target : ∀ r i, Y.target r i ↔ R.edge r.val i j

variable {Y R j}

theorem Region.regions (h : R.Region Y j)
    (a : R.held d) (fi : Function.Injective F) (s : d.seen q) :
    image (Tokens.unionAt (d.above q) Y.parents) (reads F) = parents F ∧
    image (Tokens.unionAt (d.above q) Y.target) (reads F) =
      fun b => R.map F d b (reads F j) := by
  constructor
  · apply congrArg (fun E => image E (reads F))
    funext i
    apply propext
    constructor
    · rintro ⟨p,_,m⟩
      exact h.parent p i m
    intro b
    obtain ⟨p,k,⟨l,u⟩|⟨l,u⟩⟩ := a i
    · exact Bool.noConfusion (b.symm.trans (R.types u).1)
    obtain ⟨r,v,e,t⟩ := d.common _ _ s k
    exact ⟨⟨r,e⟩,v,h.reached _ i l (R.later t u)⟩
  funext z
  apply propext
  constructor
  · rintro ⟨i,⟨p,l,u⟩,rfl⟩
    exact ⟨p.val,i,j,l,(h.target p i).mp u,rfl,rfl⟩
  rintro ⟨p,i,k,l,u,rfl,b⟩
  have e := ProductName.injective fi b
  obtain ⟨r,v,w,f⟩ := d.common _ _ s l
  exact ⟨i,⟨⟨r,w⟩,v,(h.target _ i).mpr (e ▸ R.later f u)⟩,rfl⟩

end Roster
end Evidence
end Material

#print axioms Material.Evidence.Roster.Region.regions
