import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelFormulas
import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelTransfer

/-! Assign each element of the range to the first slice reaching it.
Retain exactly the part of that slice lying over those elements.
The retained parts are disjoint as subsets of the source. -/
namespace Material
universe u
variable {V : Type u} [Language V] [Sets V]
open Language Sets

structure Slices (V : Type u) [Language V] where
  B : V
  Z : V
  Y : V
  a : V
  l : V
  t : V
  f : V
  cover : Cover B Z a l t
  onto : Onto (el Y) f
  map : Maps (el Z) (el Y) f

namespace Slices
variable (s : Slices V)

def reaches (y i : V) :=
  ∃ b z, b ∈ s.B ∧ z ∈ s.Z ∧ edge s.t (pair i b) z ∧ edge s.f z y

def assigned (i y : V) := first s.a s.l (s.reaches y) i

def retain (i b z : V) :=
  b ∈ s.B ∧ z ∈ s.Z ∧ edge s.t (pair i b) z ∧ ∃ y, edge s.f z y ∧ s.assigned i y

def piece (i z : V) := ∃ b, s.retain i b z

omit [Sets V] in
theorem reachesDef : Defined₂ s.reaches :=
  defined_piece (p:=fun y z => edge s.f z y) _ _ _ (fun y z => .edge (.param _) z y)

omit [Sets V] in
theorem assignedDef : Defined₂ s.assigned :=
  fun i y => defined_first _ _ s.reachesDef y i

theorem all {y} (h : y ∈ s.Y) : ∃ i, s.assigned i y := by
  obtain ⟨z,g⟩ := s.onto _ h
  obtain ⟨i,b,u,h,w⟩ := s.cover.hits z (s.map.src g)
  exact s.cover.order.find (p:=s.reaches y) (fun i => s.reachesDef (.param y) i)
    ⟨i,u,b,z,h,s.map.src g,w,g⟩

omit [Sets V] in
theorem unique {i j y} (h : s.assigned i y) (k : s.assigned j y) : i = j :=
  s.cover.order.one h k

omit [Sets V] in
theorem within {i y} (h : s.assigned i y) : y ∈ s.Y := by
  obtain ⟨_,_,_,_,_,g⟩ := h.2.1
  exact s.map.dst g

omit [Sets V] in
theorem retainDef {Γ : Type u} {ρ : Vars V Γ} {i b z : Γ → V}
    (e : Term ρ i) (c : Term ρ b) (d : Term ρ z) :
    Formula ρ (fun x => s.retain (i x) (b x) (z x)) :=
  .and (.mem c (.param _)) (.and (.mem d (.param _))
    (.and (.edge (.param _) (.pair e c) d)
      (.ex (.and (.edge (.param _) d.prev .last) (s.assignedDef e.prev .last)))))

omit [Sets V] in
theorem pieceDef : Defined₂ s.piece :=
  fun i z => .ex (s.retainDef i.prev .last z.prev)

omit [Sets V] in
theorem inside {i z} (h : s.piece i z) : z ∈ s.Z := by
  obtain ⟨_,_,k,_⟩ := h
  exact k

omit [Sets V] in
theorem disjoint {i j z} (h : s.piece i z) (k : s.piece j z) : i = j := by
  obtain ⟨_,_,_,_,_,a,b⟩ := h
  obtain ⟨_,_,_,_,_,c,d⟩ := k
  cases s.map.val a c
  exact s.unique b d

omit [Sets V] in
theorem projected (i y : V) :
    (∃ z, s.piece i z ∧ edge s.f z y) ↔ s.assigned i y := by
  constructor
  · rintro ⟨z,⟨_,_,_,_,_,v,w⟩,a⟩
    cases s.map.val v a
    exact w
  intro h
  obtain ⟨b,z,c,d,e,g⟩ := h.2.1
  exact ⟨z,⟨b,c,d,e,_,g,h⟩,g⟩

theorem reverse (loc : Local s.B) (i : V) :
    ∃ j, j ∈ power (prod s.Y s.Z) ∧ Injection (s.assigned i) (s.piece i) j := by
  obtain ⟨r,_,k⟩ := graph s.B s.Z
    (p:=s.retain i) (fun b z => s.retainDef (.param i) b z)
    (fun _ _ h => ⟨h.1,h.2.1⟩)
  have one : single r := fun _ _ _ h u =>
    s.cover.one _ _ _ ((k ..).mp h).2.2.1 ((k ..).mp u).2.2.1
  obtain ⟨j,v,f⟩ := loc.transfer one (Z:=s.Z)
    (fun _ _ h => ⟨((k ..).mp h).1,((k ..).mp h).2.1⟩) s.map
  have p : ran r = s.piece i :=
    funext fun z => propext (exists_congr fun b => k b z)
  have t : applies r s.f = s.assigned i := by
    unfold applies
    rw [p]
    exact funext fun y => propext (s.projected i y)
  rw [t,p] at f
  exact ⟨j,power_mem.mpr v,f⟩

end Slices
end Material
#print axioms Material.Slices.reverse
