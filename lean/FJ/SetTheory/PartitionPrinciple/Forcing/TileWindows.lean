import FJ.SetTheory.PartitionPrinciple.Forcing.SupplyBounds
import FJ.SetTheory.PartitionPrinciple.Forcing.Requests
import FJ.SetTheory.PartitionPrinciple.Forcing.Gap
import FJ.SetTheory.PartitionPrinciple.Forcing.TileActions

/-! The ground placements furnish both the vertical tests and the
equivariant readings of label indices. -/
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
variable {M : Type 1} {i : I}

theorem Tile.chartNatural : (Tile.chart room two three supply).Natural where
  all _ _ h := h
  slots := by
    intro g d h k v
    exact (Tile.idx_eq ((Tile.moved g d v _).mpr (d.placed (Tile.freeSlot h v))) (Tile.freeSlot k v)).symm
  tags := by
    intro g d t l h k
    have f : d.Along t (Classical.choose l) := Classical.choose_spec l
    exact (Tile.carryMove f g).exclusive (Classical.choose_spec (OrderedAction.mono g l))

namespace Tile

def fixer (room : Fillable P T kind) (two : Builds P T DiagramForcing.Two)
    (three : Builds P T (Option DiagramForcing.Two)) (supply : Room P T G kind) (q : Tile P T I kind) :
    Ground.Fixing (ground room two three supply) q (Club G q) where
  perm a := a.val
  fix a := a.ok
  acts _ _ := rfl
  index _ _ := rfl

def positionsAt (room : Fillable P T kind) (two : Builds P T DiagramForcing.Two)
    (three : Builds P T (Option DiagramForcing.Two)) (supply : Room P T G kind) (q : Tile P T I kind)
    (pack : T ⊕ P → M) (inj : Function.Injective pack) :
    Ground.Positions (ground room two three supply) q (Club G q) M where
  fix := fixer room two three supply q
  cap := intersections room two three supply q
  pos _ _ h := pack (Classical.choose h)
  inj := by
    intro r i j h k e
    have x := inj e
    have u := Classical.choose_spec h
    rw [x] at u
    exact r.val.single u (Classical.choose_spec k)
  move := by
    intro a r i k h
    apply congrArg pack
    exact (a • r).val.faithful (Classical.choose_spec k)
      ((moved a.val r.val _ _).mpr (Classical.choose_spec h))

def cut (h : q.Full) (r : Above q) : Above q :=
  ⟨_,(Classical.choose_spec (existsWindow h r.over)).over⟩

omit [Group G] [Action G I] [Colored G kind] in
theorem cut_ok (h : q.Full) (r : Above q) : Window q r.val (cut h r).val :=
  Classical.choose_spec (existsWindow h r.over)

theorem cut_move (h : q.Full) (a : Club G q) (r : Above q) :
    cut h (a • r) = a • cut h r := by
  have w := cut_ok h r
  apply Ground.Above.ext
  apply (cut_ok h (a • r)).unique
  refine ⟨(a • cut h r).over,OrderedAction.mono a.val w.under,?_,?_⟩
  · intro i k v
    change (a.val • r.val).contains i at v
    change (a.val • (cut h r).val).contains i
    have l := (moves (Inv.inv a.val) _ _).mpr v
    rw [cancelAct] at l
    have b := w.parents ((Colored.stable (G:=G) (kind:=kind) _ _).trans k) l
    simpa only [undoAct] using (moves a.val _ _).mpr b
  intro i j e
  change (a.val • r.val).Edge i j at e
  have u := moveEdge (Inv.inv a.val) e
  rw [cancelAct] at u
  have z := w.children u
  have eq : q.contains (Inv.inv a.val • j) ↔ q.contains j := by
    have fix : Inv.inv a.val • q = q := clubFix (Inv.inv a)
    simpa only [fix] using moves (Inv.inv a.val) q j
  have i' := moves (Inv.inv a.val) (a.val • (cut h r).val) i
  rw [cancelAct] at i'
  exact i'.symm.trans (z.trans eq)

def lens (room : Fillable P T kind) (two : Builds P T DiagramForcing.Two) (three : Builds P T (Option DiagramForcing.Two))
    (supply : Room P T G kind) (h : q.Full) :
    Ground.Window (ground room two three supply) q (Club G q) where
  part := cut h
  below r := (cut_ok h r).under
  route := fun {r t} e => (cut_ok h r).route (cut_ok h t) e
  moved := cut_move h

def parentTest (room : Fillable P T kind) (two : Builds P T DiagramForcing.Two)
    (three : Builds P T (Option DiagramForcing.Two)) (supply : Room P T G kind) (h : q.Full) :
    Ground.Parents (lens room two three supply h) where
  parent i := kind i = true
  retained r _ k e := (cut_ok h r).parents e k
  moves a i := by change kind (a.val • i) = true ↔ _; rw [Colored.stable (kind:=kind)]

theorem lens_flat (h : q.Full) (v : Vertex (Above q)) :
    (lens room two three supply h).flat v ↔ Flat v :=
  (flat_iff (s := cut h v.root) (cut_ok h v.root)).symm

end Tile


namespace Final

def Near (p t : Tile P T I kind) (j : I) := t.Full ∧ p ≤ t ∧ ¬ p.contains j ∧
    ∃ i, t.Edge j i ∧ p.contains i

def Far (p t : Tile P T I kind) (j : I) := t.Full ∧ p ≤ t ∧ ∃ i, t.Edge j i ∧ ¬ p.contains i

variable {v : Vertex (Above q)} {j : I}

theorem batch (hp : p.Full) (hq : q.Full) (base : p.Along q E)
    (e : endpt E ≠ 1) (gauge : Gauge T) (rich : Rich E K)
    (ht : t.Full) (pt : p ≤ t) (u : t.contains j) (z : ¬p.contains j)
    (a : Flat v → kind j = true ∨ ∃ i, t.Edge j i ∧ p.contains i)
    (b : ¬Flat v → ∃ i, t.Edge j i ∧ ¬p.contains i) :
    Nonempty (Ground.Batch (Tile.ground room two three supply) v p t j K) := by
  obtain ⟨α,k⟩ := v.root.over
  obtain ⟨s,β,y,l,o,w⟩ := prepare (v:=v) hp hq ht base e k pt u z a
  obtain ⟨B⟩ := y.repetitions gauge rich
  refine ⟨s,l,B.group room two three supply,o,z,?_,?_⟩
  · intro x
    change B.turn supply x • s ≤ _
    rw [(B.aligns supply x).1]
    exact (B.hits x).below
  intro x
  apply B.realized supply x o z
  intro n
  rw [w n]
  exact b n

theorem prepare_near (hp : p.Full) (hq : q.Full) (base : p.Along q E)
    (e : endpt E ≠ 1) (gauge : Gauge T) (rich : Rich E K) :
    Ground.Prepared (Tile.ground room two three supply) p K
      (Tile.lens room two three supply hq).flat (Near p) := by
  rintro v f t j ⟨h,u,z,i,a,c⟩
  exact batch hp hq base e gauge rich h u a.source z (fun _ => .inr ⟨i,a,c⟩)
    (fun n => False.elim (n ((Tile.lens_flat hq _).mp f)))

theorem prepare_far (hp : p.Full) (hq : q.Full) (base : p.Along q E)
    (e : endpt E ≠ 1) (gauge : Gauge T) (rich : Rich E K) :
    Ground.Prepared (Tile.ground room two three supply) p K
      (fun v => ¬ (Tile.lens room two three supply hq).flat v) (Far p) := by
  rintro v f t j ⟨h,u,i,a,c⟩
  exact batch hp hq base e gauge rich h u a.source (fun x => c (a.earlier u x).target)
    (fun r => False.elim (f ((Tile.lens_flat hq _).mpr r))) (fun _ => ⟨i,a,c⟩)


theorem parent_labels (hp : p.Full) (hq : q.Full) (base : p.Along q E)
    (e : endpt E ≠ 1) (gauge : Gauge T) (rich : Rich E M)
    (h : (Tile.lens room two three supply hq).flat v) :
    ∃ f : M → I, Function.Injective f ∧ ∀ i,
      Ground.HasProfile (Tile.ground room two three supply) v (f i) ∧ kind (f i) = true := by
  obtain ⟨_,j,l,d⟩ := Tile.freshEdge base hq e
  have y := (Tile.lens_flat hq _).mp h
  obtain ⟨B⟩ := batch (v:=v) (room:=room) (two:=two) (three:=three) (supply:=supply)
    hp hq base e gauge rich hq base.below l.target d
    (fun _ => .inl l.parent) (fun n => False.elim (n y))
  refine ⟨fun i => B.copies.perm i • j,?_,?_⟩
  · exact Ground.Copies.different (t:=Marked.bare _ PUnit.{2} B.face) B.copies B.new B.fresh
  intro i
  exact ⟨B.profile i,(Colored.stable (G:=G) (kind:=kind) _ _).trans l.parent⟩

theorem outside_labels (hp : p.Full) (hq : q.Full) (base : p.Along q E)
    (e : endpt E ≠ 1) (gauge : Gauge T) (rich : Rich E M)
    (h : ¬ (Tile.lens room two three supply hq).flat v) :
    ∃ f : M → I, Function.Injective f ∧ ∀ i,
      Ground.HasProfile (Tile.ground room two three supply) v (f i) := by
  obtain ⟨j,i,l,d⟩ := Tile.freshEdge base hq e
  obtain ⟨B⟩ := prepare_far hp hq base e gauge rich v h q j ⟨hq,base.below,i,l,d⟩
  exact ⟨_,Ground.Copies.different (t:=Marked.bare _ PUnit.{2} B.face) B.copies B.new B.fresh,
    B.profile⟩

theorem spread (hp : p.Full) (hq : q.Full) (base : p.Along q E)
    (e : endpt E ≠ 1) (gauge : Gauge T) (rich : Rich E M) :
    Ground.Spread (Tile.parentTest room two three supply hq) M where
  near _ := parent_labels hp hq base e gauge rich
  far _ := outside_labels hp hq base e gauge rich

end Final
end
end DiagramForcing
#print axioms DiagramForcing.Final.prepare_near
#print axioms DiagramForcing.Final.prepare_far
#print axioms DiagramForcing.Final.parent_labels
#print axioms DiagramForcing.Final.outside_labels
