import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.Early

/-! In the long schedule keep an entire maximal antichain for each
registered dense set. A generic array then reads a retained witness. -/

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
open Closure (Can)
variable [Capacity K]

def keepsChoices (u : File X I → Prop) :=
  ∀ E, u (.inr E) → ∀ c, Bits.chosenAt E c → u (ticket c)

theorem chooseAll : Can K (keepsChoices (X:=X) (I:=I)) := by
  apply Can.key (fun E => (Sum.inr E : File X I)) (fun _ _ => Sum.inr.inj)
  intro E
  have a := Bits.chainBound _ (Bits.selected E) (Size.same K)
  exact (Can.all a fun d => Can.get (ticket (X:=X) d.val)).usingRule fun _ p d t => p ⟨d,t⟩

def throughChoice (E : Bin I → Prop) (c : Bin I) :=
  ∃ d, Bits.chosenAt E d ∧ d.Extends c

omit [Capacity K] in
theorem reached (E : Bin I → Prop) (h : reaches (grows id) E) :
    reaches (grows id) (throughChoice E) := by
  intro c
  obtain ⟨d,u,b⟩ := h c
  obtain ⟨t,k,a⟩ := Bits.predense E d b
  obtain ⟨w,g,l⟩ := Bits.combine a
  exact ⟨w,Bits.Extends.next u g,t,k,l⟩

theorem long {P : (File X I → Prop) → Prop} (h : Can K P) (base : Bin I) :
    ∃ u F, P u ∧ base.Read F ∧ attends u F := by
  obtain ⟨u,w,p,b⟩ := (h.and chooseAll).existsPart
  let A := {E : Bin I → Prop // u (.inr E) ∧ reaches (grows id) E}
  have count : Size K A := (show Size K (Subtype u) from w).via
    (fun E => ⟨_,E.property.1⟩) (fun _ _ e => Subtype.ext (Sum.inr.inj (congrArg Subtype.val e)))
  let T : Schedule (Bin I) (grows id) := {
    tested := fun Y => ∃ E : A, throughChoice E.val = Y
    dense := by rintro _ ⟨E,rfl⟩; exact reached E.val E.property.2 }
  obtain ⟨F,l,v⟩ := First.array T base (fun c => ⟨c,rfl⟩)
    (count.output fun E => throughChoice E.val)
  refine ⟨u,F,p,l,?_⟩
  intro E k m
  obtain ⟨c,a,d,r,g⟩ := v _ ⟨⟨E,k,m⟩,rfl⟩
  exact ⟨d,fun i j z y => a i j z (g _ _ _ y),(Bits.chosenAt_iff _ _).mp r |>.1,b E k d r⟩

end Early

end Event
end
end CountableGround
