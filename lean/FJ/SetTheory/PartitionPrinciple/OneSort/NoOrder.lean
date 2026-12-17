import FJ.SetTheory.PartitionPrinciple.OneSort.NoSelector

/-! A wellorder would select from every nonempty internal subset. -/
namespace DiagramStage
open LiftedProbe HorizontalProbe HorizontalWords
open Order (trans)
open DiagramStage.System (endpt root fits source)
noncomputable section
namespace Construction.Plain
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
open Setup.Suborder.Frame
open Setup.Suborder
variable [ArraySize] [ClosedRows ArraySize.K] {N : Type 1} {S : Setup ArraySize.K N OneSort} {R : Frame S}

open CountableGround Event SymmetricTree Tree Name Event.Stage
open ProductName SymmetricTree.Stock
variable {e : State R.Pos R.I} {p q : R.Pos} {i j : R.I}

namespace Outside
variable {x : R.Point} {m : R.P}

def heard (x : R.Point) (p : R.Pos) (m : R.P) (e : State R.Pos R.I) :=
  (∃ i j, has e i ∧ has e j ∧ (ask x p i).holds m ∧ (ask x p j).holds m ∧ i ≠ j) ∨
    (∀ n, m ≤ n → ∀ i, (ask x p i).holds n → R.board.has p i)

theorem record (t : failure x p m) : Possible (heard x p m) := by
  rcases t with ⟨i,j,u,v,k⟩|h
  · exact ((Possible.haveAt i).and (Possible.haveAt j)).map
      fun _ ⟨a,b⟩ => .inl ⟨i,j,a,b,u,v,k⟩
  exact (Possible.haveAt m).map fun _ _ => .inr h

structure Witness (x : R.Point) (p : R.Pos) (e : State R.Pos R.I) : Prop where
  used : Used R.names e (rest p)
  cut : restricts e (eligible p)
  inhabited : ∃ i, has e i ∧ eligible p i
  failed : ∃ m, (R.run.filter e).seen m ∧ heard x p m e

theorem tests (R : Frame S) :
    Possible (fun e => ∀ x, Used R.names e x → ∃ p, Witness x p e) := by
  apply liftName
  intro x v
  have keep := Possible.each (D:=R.Pos) (I:=R.I) fun m =>
    (Possible.given fun u : ∃ p, failure x p m => Possible.choose u)
  have get := Possible.each (D:=R.Pos) (I:=R.I) fun p : R.Pos =>
    (Possible.haveAt₁ (rest p)).and ((restrictTest (eligible p)).and
      ((Possible.choose (extraPoint p)).and (Possible.each fun m =>
        Possible.given fun u : failure x p m => record u)))
  apply ((R.run.meet _ (dense v)).and (keep.and get)).map
  intro e t
  obtain ⟨⟨m,a,b,c⟩,k,l⟩ := t
  obtain ⟨p,u,w⟩ := k m a c
  obtain ⟨g,d,i,s⟩ := l p u
  exact ⟨p,⟨⟨old p,g⟩,d,i,m,b,s m a w⟩⟩

variable (h : Good R e)
open Material (sub edge single OrderOn Defined₂ first)
open Material.Sets (power power_mem)
open Material.Cardinals (WO Inh)

theorem read (r : Used R.names e x) (a : Used R.names e (rest p)) (b : has e i) :
    Basis.reads (R.run.filter e) (ask x p i) ↔
      edge (h.read.see x) (h.read.see (rest p)) (h.labAt i) := by
  have u := h.pointUsed b
  refine (h.read.belongs (a.pair u h.read.shape) r).trans ?_
  rw [h.read.two a u]
  exact Iff.rfl

theorem noChoice (f : Sides R e) (t : Witness x p e) (r : Used R.names e x)
    (s : single (h.read.see x))
    (c : ∀ Y, sub Y (h.sort false) → Inh Y → ∃ y, y ∈ Y ∧ edge (h.read.see x) Y y) :
    False := by
  obtain ⟨m,a,z|z⟩ := t.failed
  · obtain ⟨i,j,b,d,u,v,l⟩ := z
    exact l (h.distinct b d (s _ _ _ ((read h r t.used b).mp ⟨m,a,u⟩)
      ((read h r t.used d).mp ⟨m,a,v⟩)))
  have d := h.read.part t.cut t.used
  have y : sub (h.read.see (rest p)) (h.sort false) := by
    intro u b
    obtain ⟨i,l,g,_,w⟩ := (d _).mp b
    exact (h.inSide f false u).mpr ⟨i,l,g.1,w⟩
  obtain ⟨i,u,g⟩ := t.inhabited
  obtain ⟨v,b,l⟩ := c _ y ⟨_,(d _).mpr ⟨i,u,g,trivial,rfl⟩⟩
  obtain ⟨j,k,g,_,rfl⟩ := (d _).mp b
  obtain ⟨n,w,v⟩ := (read h r t.used k).mpr l
  obtain ⟨q,_,a₁,b₁⟩ := (R.run.filter e).common _ _ a w
  exact g.2 (z q a₁ j (Value.stronger _ b₁ v))

theorem positive (R : Frame S) : Possible (fun e => ∀ h : Good R e, Sides R e →
    ∀ [Material.Sets (R.V e)], ¬ WO (h.sort false)) := by
  apply (tests R).map
  rintro e d h f _ ⟨l,o⟩
  let B := h.sort false
  have pred : Defined₂ (fun X y : R.V e => y ∈ X) := fun X y => .mem y X
  obtain ⟨T,_,k⟩ := Material.formTable (p:=fun X => first B l (fun y => y ∈ X))
    (power B) B (Material.defined_first B l pred)
  obtain ⟨x,r,rfl⟩ := h.read.total T
  obtain ⟨p,t⟩ := d _ r
  apply noChoice h f t r
  · intro _ _ _ a b
    exact o.one ((k ..).mp a).2.2 ((k ..).mp b).2.2
  intro Y sub m
  obtain ⟨u,g,w⟩ := o.least Y sub m
  exact ⟨u,g,(k ..).mpr ⟨power_mem.mpr sub,sub _ g,sub _ g,g,fun _ _ b => w _ b⟩⟩

end Outside

end Construction.Plain
end
end DiagramStage
