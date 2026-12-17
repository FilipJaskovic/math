import FJ.SetTheory.PartitionPrinciple.Forcing.Tiles

/-!
From finite placements to the two-sorted equivalence data of Attachment.
An overlap is always the entire intersection on both sorts. The positions
of the diagrams at such an intersection are uniquely determined together.
-/
namespace DiagramForcing
open LiftedProbe (Order Join leOfEq)
open LiftedProbe.Order (trans)
open HorizontalProbe (Monoid)
open DiagramStage (System)
open DiagramStage.System (endpt root source fits)
open DiagramSelection
noncomputable section

variable {T P G I : Type 1} [Monoid T] [Order P] [Mul P] [System P T]
open DiagramStage (Place Attachment Joint)
open MergerWords (Prescription)
open Point
namespace Tile

variable {kind : I → Bool} {d r s t : Tile P T I kind} {i : I} {f g : P} {x y : T ⊕ P}

/-- A pair with no common indices satisfies this vacuously. -/
def Pairable (s r : Tile P T I kind) :=
  ∀ i, s.contains i → r.contains i →
    ∃ t, t ≤ s ∧ t ≤ r ∧ (sites P T kind).Separated t s r

theorem Pairable.ofMeet (a : t ≤ s) (b : t ≤ r)
    (h : (sites P T kind).Separated t s r) : Pairable s r :=
  fun _ _ _ => ⟨t,a,b,h⟩

theorem Pairable.same (s : Tile P T I kind) : Pairable s s :=
  fun _ _ _ => ⟨s,Order.rfl,Order.rfl,fun _ e _ => e⟩

theorem Pairable.flip (h : Pairable s r) : Pairable r s := by
  intro i m n
  obtain ⟨t,a,b,e⟩ := h i n m
  exact ⟨t,b,a,e.symm⟩

def index (s : Tile P T I kind) (x : T ⊕ P) (h : openAt s.level x) :=
  Classical.choose ((s.positions x).mp h)

theorem placed (s : Tile P T I kind) {x : T ⊕ P} (h : openAt s.level x) :
    s.puts x (s.index x h) := Classical.choose_spec ((s.positions x).mp h)

theorem idx_eq (u : s.puts x i) (h : openAt s.level x) : s.index x h = i :=
  s.single (s.placed h) u

theorem idx_mem (s : Tile P T I kind) {x : T ⊕ P} (h : openAt s.level x) :
    s.contains (s.index x h) := ⟨x,s.placed h⟩

theorem idx_inj {h : openAt s.level x} {k : openAt s.level y}
    (a : s.index x h = s.index y k) : x = y :=
  s.faithful (a ▸ s.placed h) (s.placed k)

theorem shared (a : t.Along s f) (b : t.Along r g)
    (k : (sites P T kind).Separated t s r)
    {u : openAt s.level x} {v : openAt r.level y} :
    s.index x u = r.index y v ↔
      ∃ z, openAt t.level z ∧ x = shift f z ∧ y = shift g z := by
  constructor
  · intro e
    obtain ⟨z,h⟩ := k _ (s.idx_mem u) (e.symm ▸ r.idx_mem v)
    exact ⟨z,allowed h,s.faithful (s.placed u) (a.carry h),
      r.faithful (r.placed v) (e ▸ b.carry h)⟩
  · rintro ⟨z,h,rfl,rfl⟩
    exact (idx_eq (a.carry (t.placed h)) u).trans (idx_eq (b.carry (t.placed h)) v).symm

abbrev parent (s : Tile P T I kind) (x : T) := s.index (.inl x) True.intro
abbrev child (s : Tile P T I kind) (p : P) (u : s.level ≤ root p) := s.index (.inr p) u

theorem sharedParents (a : t.Along s f) (b : t.Along r g)
    (k : (sites P T kind).Separated t s r) (x y : T) :
    s.parent x = r.parent y ↔ ∃ w, x = endpt f*w ∧ y = endpt g*w := by
  refine (shared a b k (x := .inl x) (y := .inl y) (u := True.intro) (v := True.intro)).trans ?_
  constructor
  · rintro ⟨w,_,u,v⟩
    cases w with
    | inl w => exact ⟨w,Sum.inl.inj u,Sum.inl.inj v⟩
    | inr w => contradiction
  · rintro ⟨w,u,v⟩
    exact ⟨.inl w,True.intro,congrArg Sum.inl u,congrArg Sum.inl v⟩

theorem sharedChildren (a : t.Along s f) (b : t.Along r g)
    (k : (sites P T kind).Separated t s r) {p q : P}
    (u : s.level ≤ root p) (v : r.level ≤ root q) :
    s.child p u = r.child q v ↔ ∃ w, fits f w ∧ p = f*w ∧ q = g*w := by
  refine (shared a b k (x := .inr p) (y := .inr q) (u := u) (v := v)).trans ?_
  constructor
  · rintro ⟨w,h,i,j⟩
    cases w with
    | inl w => contradiction
    | inr w =>
      have l : t.level ≤ root w := h
      exact ⟨w,System.fitsIff.mpr (a.fromLevel.symm ▸ l),Sum.inr.inj i,Sum.inr.inj j⟩
  · rintro ⟨w,h,i,j⟩
    have l : t.level ≤ root w := a.fromLevel ▸ System.fitsIff.mp h
    exact ⟨.inr w,l,congrArg Sum.inr i,congrArg Sum.inr j⟩

theorem arrowsAt (h : Pairable s r) (u : openAt s.level x) (v : openAt r.level y)
    (e : s.index x u = r.index y v) :
    ∃ t f g, t.Along s f ∧ t.Along r g ∧ (sites P T kind).Separated t s r := by
  obtain ⟨t,⟨f,a⟩,⟨g,b⟩,k⟩ := h _ (s.idx_mem u) (e.symm ▸ r.idx_mem v)
  exact ⟨t,f,g,a,b,k⟩

end Tile

structure Batch (P T L : Type 1) [Monoid T] [Order P] [Mul P] [System P T]
    (kind : I → Bool) where
  tile : L → Tile P T I kind
  precise : ∀ i j, (tile i).Pairable (tile j)

namespace Batch
variable {L : Type 1} {kind : I → Bool} (B : Batch P T L kind)

def start (i : L) := (B.tile i).level

def parents : Prescription L T where
  eqv := ⟨fun a b => (B.tile a.1).parent a.2 = (B.tile b.1).parent b.2,
    ⟨fun _ => rfl,Eq.symm,Eq.trans⟩⟩
  inside := fun {i x y} h => Sum.inl.inj (Tile.idx_inj (s := B.tile i)
    (x := .inl x) (y := .inl y) (h := True.intro) (k := True.intro) h)
  meet := by
    intro i j x y h
    obtain ⟨t,f,g,a,b,k⟩ := Tile.arrowsAt (B.precise i j) (x := .inl x) (y := .inl y)
      True.intro True.intro h
    exact ⟨endpt f,endpt g,Tile.sharedParents a b k⟩

def leaf (x : Place P B.start) := (B.tile x.index).child x.val x.ok

def leaves : Setoid (Place P B.start) where
  r x y := B.leaf x = B.leaf y
  iseqv := ⟨fun _ => rfl,Eq.symm,Eq.trans⟩

def prescription : Attachment L P T where
  start := B.start
  parent := B.parents
  rel := B.leaves
  own := fun {i p q a b} e => Sum.inr.inj (Tile.idx_inj (s := B.tile i)
    (x := .inr p) (y := .inr q) (h := a) (k := b) e)
  meet := by
    intro x y h
    obtain ⟨t,f,g,a,b,k⟩ := Tile.arrowsAt (B.precise x.index y.index)
      (x := .inr x.val) (y := .inr y.val) x.ok y.ok h
    refine ⟨⟨f,g,a.into,b.into,a.fromLevel.trans b.fromLevel.symm,?_,?_⟩⟩
    · intro u v
      exact B.parents.equal.trans (Tile.sharedParents a b k u v)
    · exact fun u v => Tile.sharedChildren a b k u v

abbrev connection (i j : L) := Joint B.parents B.start B.leaves i j

/-- This property is stronger than what is assumed for a general
Attachment. Here sharing even one parent entails sharing a child. -/
theorem connects {i j : L} (h : ∃ v, (B.tile i).contains v ∧ (B.tile j).contains v) :
    Nonempty (B.connection i j) := by
  obtain ⟨v,x,y⟩ := h
  obtain ⟨s,⟨f,a⟩,⟨g,b⟩,k⟩ := B.precise i j v x y
  refine ⟨⟨f,g,a.into,b.into,a.fromLevel.trans b.fromLevel.symm,?_,?_⟩⟩
  · intro u v
    exact B.parents.equal.trans (Tile.sharedParents a b k u v)
  · exact fun u v => Tile.sharedChildren a b k u v

end Batch
end
end DiagramForcing

#print axioms DiagramForcing.Batch.prescription
#print axioms DiagramForcing.Batch.connects
