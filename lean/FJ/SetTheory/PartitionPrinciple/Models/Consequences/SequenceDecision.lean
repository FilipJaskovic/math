import FJ.SetTheory.PartitionPrinciple.Models.Consequences.Enclosure

/-! Decide an entire sequence of labels without changing a supporting
diagram. Every finite step contracts to that diagram and the countable
union is still a binary condition. -/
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
abbrev Index := ULift.{1} Nat
abbrev Packet (R : Frame S) := Ground.Packet PUnit.{2} Index R.I
def packet (w : Nat → R.I) : Packet R := ⟨PUnit.unit,fun n => w n.down⟩

open Ground
variable {x : R.Point} {m : R.P}

def values (x : R.Point) (t : R.P) :=
  ∃ w : Packet R, ∀ n, R.ground.has t.dia (w.data n) ∧ (Pool.request x n (w.data n)).holds t

theorem one (v : fixes m.dia x) (n : Index)
    (a : DenseHere m (Hit R.ground m.dia (Pool.request x n))) {t : R.P}
    (b : m ≤ t) (e : t.dia = m.dia) :
    ∃ s, t ≤ s ∧ s.dia = m.dia ∧ Hit R.ground m.dia (Pool.request x n) s := by
  obtain ⟨s,w,j,l,y⟩ := a t b
  have z := (Marked.space R.ground ArraySize.K).decide (bareBelow (Order.trans b w).dia)
    (Ground.Single.anchored (Pool.keeps n v) l) y
  exact ⟨Marked.restrict s m,⟨show t.dia ≤ m.dia by rw [e]; exact Order.rfl,fun f => ⟨e ▸ t.covered f,w.data f⟩⟩,rfl,j,l,z⟩

/-- Meet a countable sequence of requirements with the diagram fixed.
The bound is formed on the binary coordinates only. -/
theorem fusion (E : Index → R.P → Prop)
    (up : ∀ n, ∀ {s t}, s ≤ t → E n s → E n t)
    (reach : ∀ n, ∀ {t}, m ≤ t → t.dia = m.dia →
      ∃ s, t ≤ s ∧ s.dia = m.dia ∧ E n s) :
    ∃ t, m ≤ t ∧ t.dia = m.dia ∧ ∀ n, E n t := by
  let Y := {t : R.P // m ≤ t ∧ t.dia = m.dia}
  have step (n : Nat) (t : Y) :
      ∃ s : Y, t.val ≤ s.val ∧ E (ULift.up.{1} n) s.val := by
    obtain ⟨s,u,l,h⟩ := reach ⟨n⟩ t.property.1 t.property.2
    exact ⟨⟨s,Order.trans t.property.1 u,l⟩,u,h⟩
  let f : Nat → Y := Nat.rec ⟨m,Order.rfl,rfl⟩ (fun n b => Classical.choose (step n b))
  have ok (n : Nat) : (f n).val ≤ (f (n+1)).val ∧
      E (ULift.up.{1} n) (f (n+1)).val :=
    Classical.choose_spec (step n (f n))
  obtain ⟨c,d⟩ := Bits.countablyClosed (fun n => (f n).val.bits)
    (fun n _ _ _ h => (ok n).1.data h)
  let t : R.P := ⟨m.dia,fun i k v => R.ground.has m.dia i ∧ c.bit i k v,
    fun u w => c.clear u.2 w.2,fun y => y.1,c.thin.sub (fun _ _ _ h => h.2)⟩
  have later (n : Nat) : (f n).val ≤ t :=
    ⟨show (f n).val.dia ≤ m.dia by rw [(f n).property.2]; exact Order.rfl,fun y => ⟨(f n).property.2 ▸ (f n).val.covered y,d n _ _ _ y⟩⟩
  exact ⟨t,later 0,rfl,fun ⟨n⟩ => up _ (later (n+1)) (ok n).2⟩

theorem decide (v : fixes m.dia x)
    (a : ∀ n : Index, DenseHere m (Hit R.ground m.dia (Pool.request x n))) :
    ∃ t, m ≤ t ∧ values x t := by
  obtain ⟨t,b,g,h⟩ := fusion (m:=m) (fun n => Hit R.ground m.dia (Pool.request x n))
    (fun _ _ _ k ⟨i,d,y⟩ => ⟨i,d,Value.stronger _ k y⟩) (fun n => one v n (a n))
  refine ⟨t,b,packet (R:=R) (fun n => Classical.choose (h ⟨n⟩)),?_⟩
  rintro ⟨n⟩
  obtain ⟨w,u⟩ := Classical.choose_spec (h ⟨n⟩)
  exact ⟨g.symm ▸ w,u⟩

theorem dense (u : R.names.old x) : Event.dense (fun t : R.P =>
    (∃ n : Index, Pool.impossible x n t) ∨ values x t) := by
  intro r
  obtain ⟨m,k,_,w⟩ := fullSupport u r
  obtain ⟨t,j,l|l⟩ := Pool.resolves Index u m
  · exact ⟨_,Order.trans k j,.inl l⟩
  obtain ⟨s,b,c⟩ := decide (m:=t) (x:=x) (fun _ a => w _ (a.under j.dia)) l
  exact ⟨s,Order.trans k (Order.trans j b),.inr c⟩

end Stream

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
