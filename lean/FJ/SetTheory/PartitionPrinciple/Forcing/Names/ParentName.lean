import FJ.SetTheory.PartitionPrinciple.Forcing.Names.LocalReversal
import FJ.SetTheory.PartitionPrinciple.Forcing.Gap

/-! The table representing one fibre of the parent map. We check its
interpretation on the directed family of placements and its support
and availability before taking the generics. -/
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

namespace Ground
variable {J : Ground (Tile P T I kind) I G}
  {d : Cone (Above q)} {i j : I} {a : Marked J κ}

def assigned (d : Cone (Above q)) (i j : I) := ∃ r, d.seen r ∧ r.val.Edge i j

omit [Group G] [Action G I] [Colored G kind] in
theorem assignment (cover : ∀ i, ∃ r, d.seen r ∧ r.val.contains i) :
    Assemble.single (assigned d) ∧
    (∀ i, Assemble.dom (assigned d) i ↔ kind i = false) := by
  constructor
  · rintro i j k ⟨r,u,x⟩ ⟨s,v,y⟩
    obtain ⟨t,_,l,m⟩ := d.common r s u v
    exact (x.later l).single (y.later m)
  · intro i
    constructor
    · rintro ⟨j,_,_,w⟩
      exact w.child
    intro e
    obtain ⟨r,u,v⟩ := cover i
    rcases Tile.casesAt v with h|⟨j,w⟩
    · rw [e] at h; contradiction
    exact ⟨j,r,u,w⟩

def fibre (J : Ground (Tile P T I kind) I G) (κ : Type 1) (j : I) : Table J κ :=
  fun i => Value.close (fun a => a.dia.Edge i j)

theorem fibre_holds (h : a.dia.Edge i j) : (fibre J κ j i).holds a :=
  Value.close_intro fun _ u => h.later u.dia

theorem fibre_read (h : (fibre J κ j i).holds a) (c : a.dia.contains i) :
    a.dia.Edge i j := by
  obtain ⟨t,e,l⟩ := h a Order.rfl
  exact l.earlier e.dia c

theorem fibre_child (h : (fibre J κ j i).holds a) : kind i = false := by
  obtain ⟨_,_,l⟩ := h a Order.rfl
  exact l.child


omit [Group G] [Action G I] [Colored G kind] in
theorem assignedRange (cover : ∀ j, ∃ r, d.seen r ∧ r.val.Full ∧ r.val.contains j) :
    Assemble.ran (assigned d) j ↔ kind j = true := by
  constructor
  · rintro ⟨_,_,_,w⟩
    exact w.parent
  intro k
  obtain ⟨r,u,f,x,l⟩ := cover j
  cases x with
  | inr =>
    have e : kind j = false := r.val.typed l
    rw [k] at e
    contradiction
  | inl x =>
    obtain ⟨w,_,e⟩ := System.idAt (P:=P) x
    obtain ⟨i,h⟩ := (r.val.positions (.inr w)).mp (Tile.freeSlot f _)
    exact ⟨i,r,u,w,h,e.symm ▸ l⟩

theorem fibre_value (cover : ∀ i, ∃ r, d.seen r ∧ r.val.contains i) (F : I → κ → Bool) :
    value F d (fibre J κ j) i ↔ assigned d i j := by
  constructor
  · rintro ⟨r,u,m,e,_,w⟩
    obtain ⟨s,v,z⟩ := cover i
    obtain ⟨t,l,b,c⟩ := d.common r s u v
    have rel : m.dia ≤ t.val := e.symm ▸ b
    let n : Marked J κ := ⟨t.val,m.bit,m.clear,fun h => J.mono rel (m.covered h),m.thin⟩
    have k : m ≤ n := ⟨rel,id⟩
    have a := (fibre J κ j i).stronger k w
    exact ⟨t,l,fibre_read a (Tile.subset c i z)⟩
  rintro ⟨r,u,v⟩
  exact ⟨r,u,Marked.bare J κ r.val,rfl,fun _ _ _ h => h.elim,fibre_holds v⟩

theorem fibre_transport (g : G) (h : (fibre J κ j i).holds a) :
    (fibre J κ (g • j) (g • i)).holds (g • a) := by
  apply (DenseHere.move g).mpr
  intro b le
  obtain ⟨c,k,l⟩ := h b le
  exact ⟨_,k,Tile.moveEdge g l⟩

theorem fibre_fixed (m : J.has p j) : Supports p (fibre J κ j) := by
  intro g f
  have w : g • j = j := f _ m
  funext i
  apply Value.ext
  intro a
  constructor
  · intro b
    have h := fibre_transport (J:=J) (κ:=κ) (j:=j)
      (a:=Inv.inv g • a) (i:=Inv.inv g • i) g b
    simpa only [undoAct,w] using h
  intro b
  have u := fibre_transport (Inv.inv g) b
  rw [show Inv.inv g • j = j from actInjective g ((undoAct g j).trans w.symm)] at u
  exact u


theorem fibre_avoids (m : p.contains j) (c : Bits I κ) :
    Avoids p (fibre J κ j) (Final.Far p) c := by
  rintro t _ _ ⟨i,⟨_,_,k,h,u⟩,w⟩
  exact u ((fibre_read w h.source).single h ▸ m)

theorem fibre_available (wide : (Tile.ground room two three supply).Wide κ Tile.Full)
    (b : LabelCond room two three supply κ) (e : b.dia = p)
    (parent : kind j = true) (m : p.contains j) (start : source E = 1)
    (n : endpt E ≠ 1) (lots : Holes E L) :
    b.bits.Dense (Witnessed (fibre (Tile.ground room two three supply) κ j)
      (Final.Near p)) := by
  intro c h
  obtain ⟨v,a,f,y,_⟩ := wide.cover b h none
  have le : p ≤ v.dia := e ▸ a.dia
  obtain ⟨t,k,w⟩ := Tile.next room v.dia f start lots
  obtain ⟨i,l,r⟩ := Tile.freshAt k w n parent (Tile.subset le _ m)
  refine ⟨c,fun _ _ _ h => h,expand v t k.below,i,
    ⟨w,trans le k.below,fun h => r (Tile.subset le _ h),j,l,m⟩,fibre_holds l,?_⟩
  rw [← y]
  exact fun _ _ _ h => h

end Ground
end
end DiagramForcing
open DiagramForcing.Ground
#print axioms assignment
#print axioms assignedRange
#print axioms fibre_fixed
#print axioms fibre_value
#print axioms fibre_avoids
#print axioms fibre_available
