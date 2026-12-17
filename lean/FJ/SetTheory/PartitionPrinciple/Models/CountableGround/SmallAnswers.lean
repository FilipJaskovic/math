import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.BinaryEvents

/-! A decision can name an object larger than the row length. Given
a retained affirmative condition, retain a single answer for it. -/
namespace CountableGround
open DiagramForcing LocalClasses
open DiagramStage.Construction
open LiftedProbe (Order)
open Closure (Bound)
noncomputable section
universe u v
variable {X : Type u} {Y : Type v} {D I A : Type 1} [Order D]

namespace Event

variable [ArraySize]
open Closure (Can)
namespace Answers

variable (bits : A → Bin I) (P : A → Prop)

def affirmative (c : Bin I) : Prop := ∃ a, P a ∧ (bits a).Extends c


def test (c : Bin I) : Prop :=
  affirmative bits P c ∨ ∀ d, c.Extends d → ¬affirmative bits P d

theorem reachesTest : reaches (grows id) (test bits P) := by
  intro c
  by_cases h : ∃ d, c.Extends d ∧ affirmative bits P d
  · obtain ⟨d,v,m⟩ := h
    exact ⟨d,v,.inl m⟩
  exact ⟨c,Bits.Extends.self _,.inr (fun d v m => h ⟨d,v,m⟩)⟩

omit [Order D] in
theorem retain {W : A → (Folder X D I → Prop) → Prop}
    (w : ∀ a, Early (W a)) :
    Early fun u : Folder X D I → Prop => ∀ F, attends u F →
      (∃ a, P a ∧ (bits a).Read F) → ∃ a, P a ∧ W a u ∧ (bits a).Read F := by
  have l : Early (fun u : Folder X D I → Prop => ∀ c, u (ticket c) →
      affirmative bits P c → ∃ a, P a ∧ W a u ∧ (bits a).Extends c) := by
    apply Early.key ticket ticketInj
    intro c
    apply Early.given
    rintro ⟨a,h,e⟩
    exact (w a).usingRule fun _ v => ⟨a,h,v,e⟩
  have t := Early.get (Sum.inr (test bits P) : Folder X D I)
  apply (t.and l).usingRule
  rintro u v F d ⟨a,p,h⟩
  obtain ⟨c,r,m,k⟩ := d _ v.1 (reachesTest bits P)
  rcases m with j|n
  · obtain ⟨y,b,t,g⟩ := v.2 _ k j
    exact ⟨y,b,t,fun i z x e => r i z x (g _ _ _ e)⟩
  obtain ⟨d,_,j,g⟩ := Bits.together r h
  exact (n d j ⟨a,p,g⟩).elim

theorem keep : Possible (fun e : State D I =>
    (∃ a, P a ∧ (bits a).Read e.F) → ∃ a, has e a ∧ P a ∧ (bits a).Read e.F) := by
  have w := retain (X:=Bag) (D:=D) bits P (W:=fun a u => saved u (key a))
    (fun _ => Early.get _)
  apply w.usingRule
  intro u v F d
  by_cases h : ∃ a, P a ∧ (bits a).Read F
  · obtain ⟨a,b,m,t⟩ := v F d h
    exact (Late.get (b:=scope u) (p:=saved u) m).map fun _ _ j _ => ⟨a,j,b,t⟩
  exact .fixed fun _ _ b => (h b).elim

end Answers

end Event
end
end CountableGround
