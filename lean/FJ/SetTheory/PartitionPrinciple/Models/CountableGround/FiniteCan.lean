import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.FiniteRules

/-! Simultaneous finite-arity requirements. Their normality rule
takes a requirement for each object and imposes it for precisely
those objects admitted to the smaller list. -/
namespace CountableGround
open DiagramStage.Construction
noncomputable section
universe u v
variable {M A B : Type 1} {X : Type u} {Y : Type v}

open Closure (Bound)
namespace Finite

def Can (P : (X → Prop) → Prop) :=
  ∃ f : Rule X, ∀ p, closed f p → P p

variable {P Q : (X → Prop) → Prop}
namespace Can
theorem usingRule (h : Can P) (k : ∀ p, P p → Q p) : Can Q := by
  obtain ⟨f,t⟩ := h
  exact ⟨f,fun p v => k p (t p v)⟩

theorem fixed (h : ∀ p, P p) : Can P :=
  ⟨fun _ _ => none,fun p _ => h p⟩

theorem given {R : Prop} (h : R → Can P) : Can (fun p => R → P p) := by
  by_cases e : R
  · exact (h e).usingRule fun _ a _ => a
  exact fixed fun _ v => (e v).elim

theorem get (x : X) : Can (fun p => p x) :=
  ⟨fun _ _ => some x,fun _ v => v [] (fun _ z => by cases z) 0 x rfl⟩

theorem all {Q : Y → (X → Prop) → Prop} (a : Bound Nat Y) (h : ∀ i, Can (Q i)) :
    Can (fun p => ∀ i, Q i p) := by
  classical
  obtain ⟨t,e⟩ := a
  let encode (i : Y × Nat) := Hull.tag (t i.1) i.2
  have inj : Function.Injective encode := fun _ _ z =>
    let b := Hull.tagEq z
    Prod.ext (e b.1) b.2
  let op (s : List X) (m : Nat) :=
    if k : ∃ i, encode i = m then
      let i := Classical.choose k
      Classical.choose (h i.1) s i.2
    else none
  refine ⟨op,fun p b i => Classical.choose_spec (h i) _ ?_⟩
  intro c u m x z
  apply b c u (encode (i,m)) x
  have a : ∃ u, encode u = encode (i,m) := ⟨_,rfl⟩
  unfold op
  rw [dif_pos a]
  dsimp only
  rw [inj (Classical.choose_spec a)]
  exact z

theorem and (h : Can P) (k : Can Q) : Can (fun p => P p ∧ Q p) := by
  let H (b : Bool) (p : X → Prop) := if b then P p else Q p
  have b : ∀ v, Can (H v) := by rintro (_|_); exact k; exact h
  have z : Bound Nat Bool := ⟨fun i => if i then 1 else 0,by
    rintro (_|_) (_|_) e <;> first | rfl | cases e⟩
  exact (all z b).usingRule fun _ a => ⟨a true,a false⟩

theorem existsPart (h : Can P) : ∃ p, Bound Nat (Subtype p) ∧ P p := by
  obtain ⟨f,w⟩ := h
  exact ⟨_,bound f,w _ (complete f)⟩

theorem one {R : X → (X → Prop) → Prop} (h : ∀ x, Can (R x)) :
    Can (fun p => ∀ x, p x → R x p) := by
  let op (c : List X) (n : Nat) :=
    match c with
    | [] => none
    | x::s => Classical.choose (h x) s n
  refine ⟨op,fun p b x t => Classical.choose_spec (h x) _ ?_⟩
  intro c u m y e
  apply b (x::c) _ m _ e
  intro z w
  rcases List.mem_cons.mp w with rfl|d
  · exact t
  exact u z d

theorem key {R : Y → (X → Prop) → Prop} (f : Y → X) (inj : Function.Injective f)
    (h : ∀ y, Can (R y)) : Can (fun p => ∀ y, p (f y) → R y p) := by
  have u (x : X) : Can (fun p => ∀ y, f y = x → R y p) := by
    by_cases g : ∃ y, f y = x
    · obtain ⟨i,rfl⟩ := g
      exact (h i).usingRule (fun _ k j e => (inj e).symm ▸ k)
    exact fixed fun _ y e => (g ⟨_,e⟩).elim
  exact (one u).usingRule fun _ v y g => v _ g y rfl

end Can
end Finite
end
end CountableGround
#print axioms CountableGround.Finite.Can.existsPart
#print axioms CountableGround.Finite.Can.one
