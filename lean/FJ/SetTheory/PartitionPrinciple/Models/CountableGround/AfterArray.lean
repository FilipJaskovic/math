import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.DiagramEvents

/-! After the binary array has been chosen, impose countably many
requirements and retain the corresponding witnesses. -/
namespace CountableGround
open DiagramForcing LocalClasses
open DiagramStage.Construction
open LiftedProbe (Order)
open Closure (Bound)
noncomputable section
universe u v
variable {X : Type u} {Y : Type v} {D I A : Type 1} [Order D]

namespace Event

def After (p : X → Prop) (P : (X → Prop) → Cone D → Prop) :=
  Finite.Can (fun s : Slot D p → Prop => ∀ d : Cone D, Along s d → P (kept s) d)

namespace After
variable {p : X → Prop} {P Q : (X → Prop) → Cone D → Prop}

theorem map (h : After p P) (f : ∀ a d, P a d → Q a d) : After p Q :=
  Finite.Can.usingRule h fun _ v d e => f _ _ (v d e)

theorem and (g : After p P) (h : After p Q) :
    After p (fun a d => P a d ∧ Q a d) :=
  (Finite.Can.and g h).usingRule fun _ t d e => ⟨t.1 d e,t.2 d e⟩

theorem fixed (h : ∀ a d, P a d) : After p P :=
  Finite.Can.fixed fun _ d _ => h _ d

theorem get {x : X} (h : p x) : After p (fun a (_ : Cone D) => a x) :=
  (Finite.Can.get (Sum.inl ⟨x,h⟩ : Slot D p)).usingRule fun _ t _ _ => ⟨h,t⟩

theorem all {T : Y → (X → Prop) → Cone D → Prop}
    (s : Bound Nat Y) (h : ∀ i, After p (T i)) :
    After p (fun a d => ∀ i, T i a d) :=
  (Finite.Can.all s h).usingRule fun _ t d e i => t i d e

theorem one {T : X → (X → Prop) → Cone D → Prop}
    (h : ∀ x, p x → After p (T x)) :
    After p (fun a d => ∀ x, a x → T x a d) := by
  have v (b : Subtype p) := h b.val b.property
  have c := Finite.Can.key (Sum.inl : Subtype p → Slot D p) (fun _ _ => Sum.inl.inj) v
  exact c.usingRule fun _ t d e x ⟨g,i⟩ => t ⟨x,g⟩ i d e

theorem seen {T : D → (X → Prop) → Cone D → Prop}
    (h : ∀ r, After p (T r)) :
    After p (fun a d => ∀ r, d.seen r → T r a d) := by
  have c := Finite.Can.key (fun r : D => (Sum.inr (Sum.inl r) : Slot D p))
    (fun _ _ e => Sum.inl.inj (Sum.inr.inj e)) h
  exact c.usingRule fun _ t d e r g => t _ (e.included r g) d e

theorem nonempty : After p (fun _ d => ∃ r : D, d.seen r) :=
  Finite.Can.fixed fun _ _ e => e.used

theorem hit {E : D → Prop} (h : dense E) :
    After p (fun _ d => ∃ r, d.seen r ∧ E r) :=
  (Finite.Can.get (Sum.inr (Sum.inr E) : Slot D p)).usingRule
    fun _ k _ e => e.reaches E k h

theorem sample (r : D) (h : After p P) :
    ∃ (a : X → Prop) (d : Cone D), Bound Nat (Subtype a) ∧ d.seen r ∧ P a d := by
  obtain ⟨s,w,f,e⟩ := (Finite.Can.and h (prepare p r)).existsPart
  obtain ⟨d,v,u⟩ := cone w e
  refine ⟨kept s,d,?_,u,f d v⟩
  obtain ⟨j,inj⟩ := w
  refine ⟨fun x => j ⟨.inl ⟨x.val,Classical.choose x.property⟩,Classical.choose_spec x.property⟩,?_⟩
  intro x y h
  exact Subtype.ext (congrArg (fun t : Subtype p => t.val)
    (Sum.inl.inj (congrArg Subtype.val (inj h))))
end After

end Event
end
end CountableGround
#print axioms CountableGround.Event.After.one
#print axioms CountableGround.Event.After.sample
