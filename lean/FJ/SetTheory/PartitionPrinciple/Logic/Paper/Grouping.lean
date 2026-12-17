import FJ.SetTheory.PartitionPrinciple.Logic.Paper.Blocks

/-! The two endpoints in Theorem 15.4 are computed from a single assignment.
The label set is the range of P and its equality relation tests precisely
equipotence of the prescribed values. -/

namespace ChoiceProofs.Logic.Paper
open SymmetricTree.Shelf (push)
open Material (Language Pairing Sets)
open Material.Language Material.Sets
open Formula
variable {V : Type 2} [Language V] {n : Nat} {v : Fin n → V}

open Material.Cardinals
variable [Sets V] [Pairing V]

def ontoLabels (P T : Fin n) : Formula n :=
  .and (surjective P T) (.all (.all ((entry (up2 P) v1 v0).imp (mem v0 (up2 T)))))

theorem sat_ontoLabels (P T : Fin n) : Sat (ontoLabels P T) v ↔
    Material.Onto (Material.el (v T)) (v P) ∧ ∀ i t, Material.edge (v P) i t → t ∈ v T := by
  simp only [ontoLabels,sat_and,sat_onto,sat_all,sat_imp,sat_entry,sat_mem,
    up2,v1,v0,entryAt,zeroAt]

def endpoints (I F H C M : Fin n) : Formula n :=
  .ex (.ex (.ex (.ex (.ex
    (.and (wellord v4) (.and (family (up5 I) v3) (.and (ontoLabels v3 v4)
    (.and (family v4 v2) (.and (family v4 v1) (.and (family v4 v0)
    (.and (labels v3 (up5 F)) (.and (assigned v3 (up5 F) v2)
    (.and (blocks v3 (up5 H) v2 v1 v0)
      (.and (taggedSum v4 v1 (up5 C)) (taggedSum v4 v0 (up5 M))))))))))))))))

variable [Base V]

theorem sat_endpoints {I F H C M : Fin n} {T : V} {P A D E : V → V}
    (f : Material.indexed (v I) (v F)) (p : Prescription (v H) (v I) (ev (v F)) T P A D E)
    (z : T = image (v I) P)
    (k : ∀ i j, i ∈ v I → j ∈ v I → (P i = P j ↔ ev (v F) i ≈ₛ ev (v F) j))
    (u : v C = lower T (v I) P A) (w : v M = capacity T D E) :
    Sat (endpoints I F H C M) v := by
  simp only [endpoints,sat_ex,sat_and,sat_wellord,sat_family,sat_ontoLabels,sat_labels,
    sat_assigned,sat_blocks,sat_sum,up5,up4,v4,v3,v2,v1,v0,entryAt,zeroAt,u,w]
  let R t := row (v I) P t ⊗ A t
  let S t := D t ⊗ E t
  have d : Fn R := fun x => (fnRow (v I) p.label x).prod (p.rep x)
  have e : Fn S := fun x => (p.first x).prod (p.second x)
  obtain ⟨g,g₁,g₂⟩ := toGraph (v I) p.label
  obtain ⟨a,a₁,a₂⟩ := toGraph T p.rep
  obtain ⟨r,r₁,r₂⟩ := toGraph T d
  obtain ⟨s,s₁,s₂⟩ := toGraph T e
  refine ⟨T,g,a,r,s,p.ord,g₁,⟨?_,?_⟩,a₁,r₁,s₁,?_,?_,?_,sumGraph d r₂,sumGraph e s₂⟩
  · intro t h
    obtain ⟨i,j,m⟩ := (mem_image p.label).mp (show t ∈ image (v I) P by rw [← z]; exact h)
    exact ⟨i,(g₂ ..).mpr ⟨j,m⟩⟩
  · intro i t b
    obtain ⟨m,rfl⟩ := (g₂ ..).mp b
    exact p.valid _ m
  · intro i j x y t l b c h m
    obtain ⟨i',rfl⟩ := (g₂ ..).mp b
    obtain ⟨j',rfl⟩ := (g₂ ..).mp c
    rw [((readGraph f ..).mp h).2,((readGraph f ..).mp m).2]
    exact k i j i' j'
  · intro i t x y b c h
    obtain ⟨i',rfl⟩ := (g₂ ..).mp b
    rw [((readGraph f ..).mp c).2,((a₂ ..).mp h).2]
    exact p.assigned _ i'
  intro t y x b h j m
  obtain ⟨t',rfl⟩ := (a₂ ..).mp h
  refine ⟨row (v I) P t,?_,((r₂ ..).mp j).2,_,_,p.indices _ t',p.summands _ t',
    ((s₂ ..).mp m).2⟩
  intro i
  rw [mem_row p.label,g₂,eq_comm (a:=P i)]

end ChoiceProofs.Logic.Paper
