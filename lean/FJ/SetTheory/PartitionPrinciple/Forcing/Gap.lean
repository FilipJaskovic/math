import FJ.SetTheory.PartitionPrinciple.Forcing.Range
import FJ.SetTheory.PartitionPrinciple.Forcing.Windows

/-! The reverse-injection obstruction. A value table for a partial
map from ordinal-tagged parents to children cannot reach a child
whose parent is outside the supporting full diagram. -/
namespace DiagramForcing
open LiftedProbe (Order Join leOfEq)
open LiftedProbe.Order (trans)
open HorizontalProbe (Monoid)
open DiagramStage (System)
open DiagramStage.System (endpt root source fits)
open DiagramSelection
noncomputable section

variable {T P G I : Type 1} [Monoid T] [Order P] [Mul P] [System P T]
open LocalClasses
open Ground (Above)
open Point
variable {kind : I → Bool} {q p t : Tile P T I kind} {K L κ : Type 1} {α β E : P}
variable [Group G] [Action G I] [Colored G kind]
  {room : Fillable P T kind} {two : Builds P T DiagramForcing.Two}
  {three : Builds P T (Option DiagramForcing.Two)} {supply : Tile.Room P T G kind}

abbrev LabelCond (room : Fillable P T kind) (two : Builds P T DiagramForcing.Two)
    (three : Builds P T (Option DiagramForcing.Two)) (supply : Tile.Room P T G kind) (κ : Type 1) :=
  Marked (Tile.ground room two three supply) κ

variable {a d v : LabelCond room two three supply κ} {i j : I}


namespace Tile

omit [Group G] [Action G I] [Colored G kind] in
theorem next (room : Fillable P T kind) (p : Tile P T I kind) (f : p.Full)
    (e : source E = 1) (H : Holes E L) : ∃ t, p.Along t E ∧ Full t := by
  obtain ⟨t,a,b,_⟩ := assign room (e.trans f.symm) H (U:=fun _ => False)
    ⟨fun _ => none,fun _ h => h.elim⟩
  exact ⟨t,a,b⟩

omit [Group G] [Action G I] [Colored G kind] in
theorem freshEdge (a : p.Along t E) (w : t.Full) (e : endpt E ≠ 1) :
    ∃ i j, t.Edge i j ∧ ¬p.contains j := by
  obtain ⟨i,k⟩ := (t.positions (.inr System.identity)).mp (w.symm ▸ openOne _)
  obtain ⟨j,h⟩ := (t.positions (.inl (System.root (System.identity : P)))).mp True.intro
  refine ⟨i,j,⟨_,k,h⟩,?_⟩
  intro g
  have l : endpt E ≤ root (System.identity : P) := (a.onImage h).mp g
  rw [System.base] at l
  exact e (Order.antisymm l (HorizontalProbe.initial _))

omit [Group G] [Action G I] [Colored G kind] in
theorem freshAt (a : p.Along t E) (w : t.Full) (e : endpt E ≠ 1)
    (k : kind j = true) (h : p.contains j) : ∃ i, t.Edge i j ∧ ¬p.contains i := by
  obtain ⟨x,v⟩ := h
  cases x with
  | inr =>
    have u : kind j = false := p.typed v
    rw [k] at u
    contradiction
  | inl x =>
    obtain ⟨f,l,m⟩ := System.idAt (P:=P) (endpt E*x)
    obtain ⟨i,z⟩ := (t.positions (.inr f)).mp (w.symm ▸ openOne _)
    refine ⟨i,⟨f,z,by rw [m]; exact a.carry v⟩,?_⟩
    intro g
    have b := System.hor ((a.onImage z).mp g)
    rw [l] at b
    exact e (Order.antisymm b (HorizontalProbe.initial _))

end Tile

def expand (a : LabelCond room two three supply κ) (t : Tile P T I kind)
    (h : a.dia ≤ t) : LabelCond room two three supply κ :=
  ⟨t,a.bit,a.clear,fun u => Tile.subset h _ (a.covered u),a.thin⟩

theorem expandLe (h : a.dia ≤ t) : a ≤ expand a t h := ⟨h,id⟩

namespace MapTable
variable {k : K} {x : L → I}

theorem bounded (R : MapTable a K L) (f : a.dia.Full) (ad : a ≤ d)
    (u : d.dia.Edge i j) (b : ∀ l, kind (x l) = true) (c : ∀ l, d.dia.contains (x l))
    (h : R.value d k x i) : a.dia.contains j := by
  obtain ⟨s,m⟩ := Tile.existsWindow f ad.dia
  exact (m.children u).mp
    (R.fixes ad m.over m.under (fun l => m.parents (b l) (c l)) u.source h)


theorem restricted (R : MapTable a K L) (f : a.dia.Full) (e : source E = 1)
    (H : Holes E L) (ad : a ≤ d) (u : d.dia.Edge i j) (b : ∀ l, kind (x l) = true)
    (h : R.value d k x i) : a.dia.contains j := by
  obtain ⟨r,m,_,z⟩ := Tile.cover room e H
    (U:=fun i => ∃ l, x l = i) ⟨fun l => some (x l),by rintro _ ⟨l,rfl⟩; exact ⟨l,rfl⟩⟩ d.dia
  exact R.bounded f (trans ad (expandLe m)) (u.later m) b
    (fun l => z _ ⟨l,rfl⟩) (R.up (expandLe m) h)

/-- If the parent-labelled inputs covered the children even after
arbitrary strengthening, the new child over a fresh parent is missed. -/
theorem gap (R : MapTable a K L) (f : a.dia.Full) (e : source E = 1)
    (n : endpt E ≠ 1) (H : Holes E L) :
    ¬ (∀ v : LabelCond room two three supply κ, a ≤ v → ∀ i, kind i = false →
      ∃ d k x, v ≤ d ∧ (∀ l, kind (x l) = true) ∧ R.value d k x i) := by
  intro h
  obtain ⟨t,m,w⟩ := Tile.next room a.dia f e H
  obtain ⟨i,j,u,r⟩ := Tile.freshEdge m w n
  obtain ⟨d,k,x,vd,b,l⟩ := h _ (expandLe m.below) i u.child
  exact r (R.restricted f e H (trans (expandLe m.below) vd) (u.later vd.dia) b l)

theorem parent (R : MapTable a K PEmpty.{2}) (f : a.dia.Full) (e : source E = 1)
    (n : endpt E ≠ 1) (H : Holes E L) :
    ¬ (∀ v : LabelCond room two three supply κ, a ≤ v → ∀ i, kind i = true →
      ∃ d k x, v ≤ d ∧ R.value d k x i) := by
  intro h
  obtain ⟨t,m,w⟩ := Tile.next room a.dia f e H
  obtain ⟨_,j,u,r⟩ := Tile.freshEdge m w n
  obtain ⟨d,k,x,vd,l⟩ := h _ (expandLe m.below) j u.parent
  exact r (R.noArgs (trans (expandLe m.below) vd) (Tile.subset vd.dia j u.target) l)

theorem fiber (R : MapTable a K PEmpty.{2}) (f : a.dia.Full) (e : source E = 1)
    (n : endpt E ≠ 1) (H : Holes E L)
    (k : kind j = true) (w : a.dia.contains j) :
    ¬ (∀ v : LabelCond room two three supply κ, a ≤ v → ∀ i, v.dia.Edge i j →
      ∃ d k x, v ≤ d ∧ R.value d k x i) := by
  intro h
  obtain ⟨t,m,y⟩ := Tile.next room a.dia f e H
  obtain ⟨i,u,r⟩ := Tile.freshAt m y n k w
  obtain ⟨d,_,_,vd,l⟩ := h _ (expandLe m.below) i u
  exact r (R.noArgs (trans (expandLe m.below) vd) (u.later vd.dia).source l)

end MapTable
end
end DiagramForcing
#print axioms DiagramForcing.MapTable.restricted
#print axioms DiagramForcing.MapTable.gap
#print axioms DiagramForcing.MapTable.parent
#print axioms DiagramForcing.MapTable.fiber
