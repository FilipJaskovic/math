import FJ.SetTheory.PartitionPrinciple.Models.Consequences.SequenceDecision

/-! Names for sequences of labels and the tests needed to evaluate them. -/
namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable [ArraySize] {μ N : Type 1} [DiagramStage.Index μ] [Columns μ]

open CountableGround.Closure
namespace Setup
variable {S : Setup μ N}
namespace Suborder

namespace Frame
variable {R : Frame S}


open CountableGround Event SymmetricTree Tree Name Event.Stage
open ProductName SymmetricTree.Stock
variable {e : State R.D R.I} {p q : R.D} {i j : R.I}



namespace Stream

theorem extend (w : Packet R) (p : R.D) :
    ∃ q, p ≤ q ∧ ∀ n, R.ground.has q (w.data n) := by
  let k := ArraySize.cuts.start
  have a : Thin (fun i r b => (∃ n, w.data n = i) ∧ r = k ∧ b = false) := by
    refine ⟨Nat,DiagramStage.Construction.ShortIndex.nat,fun n => some (w.data ⟨n⟩, k),?_⟩
    rintro i r b ⟨⟨⟨n⟩,rfl⟩,rfl,rfl⟩
    exact ⟨n,rfl⟩
  let c : Bin R.I := ⟨_,fun x y => x.2.2.trans y.2.2.symm,a⟩
  obtain ⟨d,h,_,u,_⟩ := R.wide p c none
  exact ⟨d,h,fun n => u _ k false ⟨⟨n,rfl⟩,rfl,rfl⟩⟩

def name (w : Packet R) : R.Point :=
  Name.all (fun n => Tree.pair none (digit n) (point (w.data n)))

theorem old (w : Packet R) : R.names.old (name w) := by
  obtain ⟨q,_,a⟩ := extend w (Classical.choice R.initial)
  constructor
  · refine ⟨[q],fun g l => Tree.same (fun n : Index => ?_)⟩
    change move g (Tree.pair none (digit n) (point (w.data n))) ≈ₜ _
    rw [move_pair]
    apply pair_match (move_constant _ _)
    have y := moveBadge (D:=R.D) g (w.data n)
    rw [l q (List.mem_singleton.mpr rfl) _ (a n)] at y
    exact y
  exact fun _ => HS_pair _ (HS_constant _ _) (pointOld _)

theorem shift (g : H q) (w : Packet R) :
    move g.val (name w) ≈ₜ name (g • w) := by
  refine Tree.same (fun n : Index => ?_)
  change move g.val (Tree.pair none (digit n) (point (w.data n))) ≈ₜ _
  rw [move_pair]
  exact pair_match (move_constant _ _) (moveBadge _ _)

def Decided (x : R.Point) (e : State R.D R.I) :=
  ∃ t, (R.run.filter e).seen t ∧ ((∃ n : Index, Pool.impossible x n t) ∨
    ∃ w : Packet R, has e w ∧ ∀ n, (Pool.request x n (w.data n)).holds t)

def Covered (w : Packet R) (e : State R.D R.I) :=
  ∃ p, (Event.down e.d).seen p ∧ ∀ n, R.ground.has p (w.data n)

theorem cover (w : Packet R) : Possible (Covered w) := by
  have d : Event.dense (fun m : R.P => ∀ n, R.ground.has m.dia (w.data n)) := by
    intro t
    obtain ⟨s,u,v⟩ := extend w t.dia
    exact ⟨enlarge t s u,enlargeLe u,v⟩
  exact (R.run.meet _ d).map fun _ ⟨m,_,b,c⟩ => ⟨_,b.2,c⟩

theorem decisions (R : Frame S) :
    Possible (fun e => ∀ x, Used R.names e x → Decided x e) := by
  apply liftName
  intro x u
  apply ((R.run.meet _ (dense u)).and
    (Possible.each fun m : R.P => Possible.given fun k : values x m => Possible.choose k)).map
  rintro e ⟨⟨m,t,b,k|k⟩,v⟩
  · exact ⟨_,b,.inl k⟩
  obtain ⟨w,a,c⟩ := v m t k
  exact ⟨_,b,.inr ⟨w,a,fun n => (c n).2⟩⟩

structure Ready (R : Frame S) (e : State R.D R.I) : Prop where
  nums : ListTest R.C Index e
  keep : ∀ n : Index, has e n
  packetTest : ∀ w : Packet R, has e w → has₁ e (name w) ∧ Covered w e ∧ ∀ n, has e (w.data n)
  dec : ∀ x, Used R.names e x → Decided x e

theorem ready (R : Frame S) : Possible (Ready R) := by
  have s : Size Nat Index := ⟨ULift.down,fun _ _ t => congrArg ULift.up t⟩
  have a := Possible.each (D:=R.D) (I:=R.I) fun w : Packet R =>
    (Possible.haveAt₁ (name w)).and ((cover w).and (Possible.all s fun n => Possible.haveAt (w.data n)))
  apply ((listTest R.C Index).and ((Possible.all s Possible.haveAt).and
    (a.and (decisions R)))).map
  exact fun _ ⟨b,c,d,f⟩ => ⟨b,c,d,f⟩

def domain (h : Good R e) := h.read.see (numbers R.C Index)

namespace Ready
open Material.Language (pair pair_eq)
variable (a : Ready R e) (h : Good R e)
include a

theorem data {w : Packet R} (u : has e w) (n : Index) : has e (w.data n) :=
  (a.packetTest _ u).2.2 n

theorem mem_domain (z : R.V e) : z ∈ domain h ↔ ∃ n : Index, z = h.read.num n := by
  refine (h.read.hasNumber a.nums z).trans ?_
  exact exists_congr fun n => ⟨And.right,fun b => ⟨a.keep n,b⟩⟩

theorem mem {w : Packet R} (u : has e w) (z : R.V e) :
    z ∈ h.read.see (name w) ↔
      ∃ n, z = pair (h.read.num n) (h.labAt (w.data n)) := by
  refine (h.read.list ⟨old w,(a.packetTest _ u).1⟩ z).trans ?_
  apply exists_congr
  intro n
  rw [h.read.two (h.read.tag a.nums.toDigits (a.keep n)) (h.pointUsed (a.data u n))]
  exact ⟨And.right,fun b => ⟨a.keep n,b⟩⟩

theorem entry {w : Packet R} (u : has e w) (n : Index) (y : R.V e) :
    Material.edge (h.read.see (name w)) (h.read.num n) y ↔ y = h.labAt (w.data n) := by
  refine (a.mem h u (pair (h.read.num n) y)).trans ?_
  constructor
  · rintro ⟨m,f⟩
    obtain ⟨g,b⟩ := pair_eq f
    rwa [h.read.num_inj a.nums.toDigits (a.keep n) (a.keep m) g]
  exact fun g => ⟨n,congrArg _ g⟩

theorem represent {x : R.Point} (u : Used R.names e x)
    (g : ∀ n : Index, ∃ i : R.I, has e i ∧ Material.edge (h.read.see x) (h.read.num n) (h.labAt i)) :
    ∃ w : Packet R, has e w ∧ ∀ n,
      Material.edge (h.read.see x) (h.read.num n) (h.labAt (w.data n)) := by
  obtain ⟨t,d,⟨n,l⟩|⟨w,k,c⟩⟩ := a.dec _ u
  · obtain ⟨i,v,b⟩ := g n
    obtain ⟨m,j,y⟩ := (Pool.reads h a.nums u (a.keep n) v).mpr b
    obtain ⟨s,_,f,o⟩ := (R.run.filter e).common _ _ d j
    exact (l s f i (Value.stronger _ o y)).elim
  exact ⟨w,k,fun n => (Pool.reads h a.nums u (a.keep n) (a.data k n)).mp ⟨t,d,c n⟩⟩

end Ready

end Stream

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
