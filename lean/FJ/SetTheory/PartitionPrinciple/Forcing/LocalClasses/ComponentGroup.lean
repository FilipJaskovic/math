import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.VertexAction

/-! Restricting an action to the stabilizer of a component. -/
namespace LocalClasses
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open DiagramSelection DiagramForcing
noncomputable section

variable {D G M Ω : Type 1} [Order D] [Group G] [Action G D] [OrderedAction G D]

open Group Action

structure PartGroup (G : Type 1) [Group G] where
  mem : G → Prop
  unit : mem 1
  mul : ∀ {a b}, mem a → mem b → mem (a*b)
  inv : ∀ {a}, mem a → mem (Inv.inv a)

namespace PartGroup
structure Elem (L : PartGroup G) where
  val : G
  ok : L.mem val

variable {L : PartGroup G}

theorem Elem.ext {a b : Elem L} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp_all only

instance : Group L.Elem where
  mul a b := ⟨a.val*b.val,L.mul a.ok b.ok⟩
  inv a := ⟨Inv.inv a.val,L.inv a.ok⟩
  ofNat := ⟨1,L.unit⟩
  assoc a b c := Elem.ext (assoc a.val b.val c.val)
  left a := Elem.ext (left a.val)
  right a := Elem.ext (right a.val)
  left_inv a := Elem.ext (left_inv a.val)
  right_inv a := Elem.ext (right_inv a.val)

instance (priority := low) {X : Type 1} [Action G X] : Action L.Elem X where
  smul a x := a.val • x
  ident x := ident x (G:=G)
  compose a b x := compose a.val b.val x

theorem valMul (a b : L.Elem) : (a*b).val = a.val*b.val := rfl
theorem valInv (a : L.Elem) : (Inv.inv a).val = Inv.inv a.val := rfl

end PartGroup
namespace Vertex

def stab (G : Type 1) [Group G] [Action G D] [OrderedAction G D]
    (v : Vertex D) : PartGroup G where
  mem g := v.Link (g • v)
  unit := by rw [ident]; exact Link.refl _
  mul := by
    intro a b x y
    rw [compose]
    exact x.transitive (y.move a)
  inv := by
    intro a x
    simpa only [cancelAct] using x.symm.move (Inv.inv a)

def Orbit (G : Type 1) [Group G] [Action G D] [OrderedAction G D] (v w : Vertex D) :=
  ∃ g : G, v.Link (g • w)

variable {v w b : Vertex D}

theorem orbitRefl (G : Type 1) [Group G] [Action G D] [OrderedAction G D]
    (v : Vertex D) : v.Orbit G v := ⟨1,by rw [ident]; exact Link.refl _⟩

theorem orbitSame (g : G) (h : (g • v).Link w) : v.Orbit G = w.Orbit G := by
  funext b
  apply propext
  constructor
  · rintro ⟨t,e⟩
    exact ⟨g*t,by rw [compose]; exact h.symm.transitive (e.move g)⟩
  rintro ⟨t,e⟩
  exact ⟨Inv.inv g*t,by
    rw [compose]
    simpa only [cancelAct] using (h.transitive e).move (Inv.inv g)⟩

theorem adjust (g t d : G) (h : (g • v).Link w) (k : v.Link (t • b))
    (l : w.Link (d • b)) : (b.stab G).mem (Inv.inv d * (g*t)) := by
  change b.Link (_ • b)
  rw [compose,compose]
  have z := ((k.symm.move g).transitive h).transitive l
  simpa only [cancelAct] using z.symm.move (Inv.inv d)

end Vertex
end
end LocalClasses
#print axioms LocalClasses.Vertex.adjust
