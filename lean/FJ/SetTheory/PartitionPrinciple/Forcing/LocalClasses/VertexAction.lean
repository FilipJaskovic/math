import FJ.SetTheory.PartitionPrinciple.Forcing.ForcingValues

/-! Action on vertices and on components. A relabelling between
two local families is allowed to change the array of binary labels. -/
namespace LocalClasses
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open DiagramSelection DiagramForcing
noncomputable section

variable {D G M Ω : Type 1} [Order D] [Group G] [Action G D] [OrderedAction G D]


namespace Vertex
variable {s t v w : Vertex D}

theorem ext (h : s.root = t.root) (a : ∀ x, s.has x ↔ t.has x) : s = t := by
  have k : s.has = t.has := funext fun x => propext (a x)
  cases s; cases t; simp_all only

def act (g : G) (v : Vertex D) : Vertex D where
  root := g • v.root
  has x := v.has (Inv.inv g • x)
  top := by rw [cancelAct]; exact v.top
  inside h := (move_le (Inv.inv g)).mp (by rw [cancelAct]; exact v.inside h)
  up h k l := v.up h (OrderedAction.mono _ k) (by
    simpa only [cancelAct] using OrderedAction.mono (Inv.inv g) l)
  pair := by
    intro x y a b
    obtain ⟨u,h,i,j⟩ := v.pair a b
    refine ⟨g • u,by rwa [cancelAct],?_,?_⟩
    · simpa only [undoAct] using OrderedAction.mono g i
    simpa only [undoAct] using OrderedAction.mono g j

theorem hasAct (g : G) (v : Vertex D) (x : D) :
    (act g v).has (g • x) ↔ v.has x := by simp only [act,cancelAct]

instance : Action G (Vertex D) where
  smul := act
  ident v := by
    refine ext (Action.ident _) fun x => ?_
    change (act (1:G) v).has x ↔ _
    simpa only [Action.ident] using hasAct (1:G) v x
  compose g h v := by
    refine ext (Action.compose g h _) fun x => ?_
    change (act (g*h) v).has x ↔ (act g (act h v)).has x
    let u := Inv.inv (g*h) • x
    have p : (g*h) • u = x := undoAct _ _
    rw [←p,hasAct,Action.compose,hasAct,hasAct]

theorem here (g : G) {d : D} : (g • v).has (g • d) ↔ v.has d := hasAct _ _ _
theorem rootAt (g : G) (v : Vertex D) : (g • v).root = g • v.root := rfl

theorem On.move (g : G) (h : v.On w) : (g • v).On (g • w) :=
  ⟨OrderedAction.mono g h.below,by
    intro x
    let y := Inv.inv g • x
    have r : g • y = x := undoAct _ _
    rw [←r,here,here,rootAt,move_le,h.exact]⟩

theorem Link.move (g : G) (h : v.Link w) : (g • v).Link (g • w) :=
  let ⟨u,l,r⟩ := h
  ⟨g • u,l.move g,r.move g⟩

theorem sameRoot (h : v.On w) (e : v.root = w.root) : v = w := by
  apply ext e
  intro x
  rw [h.exact,e]
  exact ⟨And.left,fun k => ⟨k,w.inside k⟩⟩

end Vertex

structure Rename (g : G) (A B : Family D) where
  atR : ∀ {r}, A.atD r → B.atD (g • r)
  unique : ∀ r, Function.Injective (atR (r:=r))
  all : ∀ r, Function.Surjective (atR (r:=r))
  go : ∀ {s r} (u : s ≤ r) (x : A.atD s),
    B.inc (OrderedAction.mono g u) (atR x) = atR (A.inc u x)

namespace Rename
variable {g : G} {A B : Family D} (m : Rename g A B)

theorem support {r} (x : A.atD r) : B.support (m.atR x) = g • A.support x := by
  refine Vertex.ext rfl ?_
  intro s
  let t := Inv.inv g • s
  have z : g • t = s := undoAct _ _
  rw [←z,Vertex.here]
  constructor
  · rintro ⟨e,y,k⟩
    obtain ⟨u,rfl⟩ := m.all t y
    have a := (move_le g (p:=t) (q:=r)).mp e
    exact ⟨a,u,m.unique r ((m.go a u).symm.trans k)⟩
  rintro ⟨e,u,rfl⟩
  exact ⟨OrderedAction.mono _ e,m.atR u,m.go _ _⟩

end Rename
end
end LocalClasses
#print axioms LocalClasses.Rename.support
