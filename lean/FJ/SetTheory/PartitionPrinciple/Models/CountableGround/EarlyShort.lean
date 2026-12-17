import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.EarlyLong

/-! For countably many tests add one answer at a time, extending the
current binary condition inside the retained set. No bound on the
cardinality of the set of possible answers is needed. -/

namespace CountableGround
open DiagramForcing LocalClasses
open DiagramStage.Construction
open LiftedProbe (Order)
open Closure (Bound)
noncomputable section
universe u v
variable [ArraySize] {X : Type u} {Y : Type v} {D I A : Type 1} [Order D]
local notation "K" => ArraySize.K

namespace Event

namespace Early

def responsive (u : File X I → Prop) :=
  ∀ E, u (.inr E) → reaches (grows id) E → ∀ c, u (ticket c) →
    ∃ d, c.Extends d ∧ E d ∧ u (ticket d)

theorem prepare : Finite.Can (responsive (X:=X) (I:=I)) := by
  apply Finite.Can.key (fun E => (Sum.inr E : File X I)) (fun _ _ => Sum.inr.inj)
  intro E
  apply Finite.Can.given
  intro l
  apply Finite.Can.key ticket ticketInj
  intro c
  obtain ⟨d,b,v⟩ := l c
  exact (Finite.Can.get _).usingRule fun _ w => ⟨d,b,v,w⟩

theorem short {P : (File X I → Prop) → Prop} (h : Finite.Can P) (base : Bin I) :
    ∃ u F, P u ∧ base.Read F ∧ attends u F := by
  obtain ⟨u,⟨f,t⟩,p,w,e⟩ := (h.and (prepare.and (Finite.Can.get (ticket base)))).existsPart
  let A := {c : Bin I // u (ticket c)}
  have step (n : Nat) (c : A) : ∃ d : A, c.val.Extends d.val ∧
      ∀ E (a : u (.inr E)), reaches (grows id) E → f ⟨_,a⟩ = n → E d.val := by
    by_cases l : ∃ E, ∃ a : u (.inr E), reaches (grows id) E ∧ f ⟨_,a⟩ = n
    · obtain ⟨E,a,r,k⟩ := l
      obtain ⟨d,b,m,s⟩ := w E a r _ c.property
      refine ⟨⟨d,s⟩,b,fun Y _ _ i => ?_⟩
      have y : Y = E := Sum.inr.inj (congrArg Subtype.val (t (i.trans k.symm)))
      exact y.symm ▸ m
    exact ⟨c,Bits.Extends.self _,fun Y a r i => (l ⟨Y,a,r,i⟩).elim⟩
  let v : Nat → A := Nat.rec ⟨base,e⟩ (fun n c => Classical.choose (step n c))
  have move (i j : Nat) (l : i ≤ j) : (v i).val.Extends (v j).val := by
    induction l with
    | refl => exact Bits.Extends.self _
    | @step j _ ih => exact ih.next (Classical.choose_spec (step j (v j))).1
  obtain ⟨F,m⟩ := First.read (fun n : ULift.{1} Nat => (v n.down).val) (fun i j =>
    (Nat.le_total i.down j.down).imp (move _ _) (move _ _))
  refine ⟨u,F,p,m ⟨0⟩,fun E a r => ?_⟩
  let n := f ⟨_,a⟩
  exact ⟨_,m ⟨n+1⟩,(Classical.choose_spec (step n (v n))).2 E a r rfl,(v (n+1)).property⟩

theorem sample {P : (File X I → Prop) → Prop} (h : Early P) (base : Bin I) :
    ∃ u F, P u ∧ base.Read F ∧ attends u F := by
  by_cases t : Capacity K
  · letI := t
    exact long (h.1 t) base
  exact short (h.2 t) base

end Early

end Event
end
end CountableGround
