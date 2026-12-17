import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.ClosureTerms

/-! Combine closure requirements that use a bounded number of
outputs, or depend on one or countably many earlier inputs. -/
namespace CountableGround
open DiagramStage.Construction
noncomputable section
universe u v
variable {M : Type 1} {A : Type _} {B : Type _} {X : Type u} {Y : Type v}

namespace Closure


def Can (M : Type 1) (P : (X → Prop) → Prop) :=
  ∃ f : Rule M X, ∀ p, closed f p → P p

variable {P Q : (X → Prop) → Prop}

namespace Can

theorem usingRule (h : Can M P) (k : ∀ p, P p → Q p) : Can M Q := by
  obtain ⟨f,t⟩ := h
  exact ⟨f,fun p v => k p (t p v)⟩

theorem fixed (h : ∀ p, P p) : Can M P :=
  ⟨fun _ _ => none,fun p _ => h p⟩

theorem given {R : Prop} (h : R → Can M P) : Can M (fun p => R → P p) := by
  by_cases e : R
  · exact (h e).usingRule fun _ a _ => a
  exact fixed fun _ v => (e v).elim

variable [Capacity M]

theorem get (x : X) : Can M (fun p => p x) := by
  obtain ⟨g,_⟩ := (Size.nat (M:=M))
  exact ⟨fun _ _ => some x,fun _ v =>
    v (fun _ => none) (fun _ _ eq => by cases eq) (g 0) x rfl⟩

theorem all {Q : A → (X → Prop) → Prop} (a : Size M A) (h : ∀ i, Can M (Q i)) :
    Can M (fun p => ∀ i, Q i p) := by
  classical
  obtain ⟨t,e⟩ := a.prod (Size.same M)
  let op (s : Nat → Option X) (m : M) :=
    if k : ∃ i, t i = m then
      let i := Classical.choose k
      Classical.choose (h i.1) s i.2
    else none
  refine ⟨op,fun p b i => Classical.choose_spec (h i) p ?_⟩
  intro c w k x z
  apply b c w (t (i,k)) x
  have a : ∃ u, t u = t (i,k) := ⟨_,rfl⟩
  unfold op
  rw [dif_pos a]
  dsimp only
  rw [e (Classical.choose_spec a)]
  exact z

theorem and (h : Can M P) (k : Can M Q) : Can M (fun p => P p ∧ Q p) := by
  let H (b : Bool) (p : X → Prop) := if b then P p else Q p
  have b : ∀ v, Can M (H v) := by rintro (_|_); exact k; exact h
  exact (all Size.bool b).usingRule fun _ a => ⟨a true,a false⟩

theorem existsPart (h : Can M P) : ∃ p, Bound M (Subtype p) ∧ P p := by
  obtain ⟨f,w⟩ := h
  exact ⟨_,bound f,w _ (complete f)⟩

omit [Capacity M] in
theorem one {R : X → (X → Prop) → Prop} (h : ∀ x, Can M (R x)) :
    Can M (fun p => ∀ x, p x → R x p) := by
  let op (c : Nat → Option X) (m : M) :=
    (c 0).bind fun x => Classical.choose (h x) (fun i => c (i+1)) m
  refine ⟨op,fun p b x t => Classical.choose_spec (h x) _ ?_⟩
  intro c u m y e
  let a i := Nat.casesOn (motive:=fun _ => Option X) i (some x) c
  have w : keeps p a := by
    rintro (_|i) z r
    · exact Option.some.inj r ▸ t
    exact u i _ r
  exact b a w m _ e

omit [Capacity M] in
theorem key {R : Y → (X → Prop) → Prop} (f : Y → X) (inj : Function.Injective f)
    (h : ∀ y, Can M (R y)) : Can M (fun p => ∀ y, p (f y) → R y p) := by
  have u (x : X) : Can M (fun p => ∀ y, f y = x → R y p) := by
    by_cases g : ∃ y, f y = x
    · obtain ⟨i,rfl⟩ := g
      exact (h i).usingRule (fun _ k j e => (inj e).symm ▸ k)
    exact fixed fun _ y e => (g ⟨_,e⟩).elim
  exact (one u).usingRule fun _ v y g => v _ g y rfl


omit [Capacity M] in
theorem many {R : (Nat → Option X) → (X → Prop) → Prop}
    (h : ∀ c, Can M (R c)) : Can M (fun p => ∀ c, keeps p c → R c p) := by
  let op (z : Nat → Option X) (m : M) :=
    Classical.choose (h (fun i => z (i*2))) (fun i => z (i*2+1)) m
  refine ⟨op,fun p b c t => Classical.choose_spec (h c) _ ?_⟩
  intro d k m x e
  let y i := if i%2 = 0 then c (i/2) else d (i/2)
  have ok : keeps p y := by
    intro i a r
    unfold y at r
    split at r
    · exact t _ _ r
    exact k _ _ r
  apply b y ok m
  have eq₁ : (fun i => y (i*2)) = c := by
    funext i
    simp only [y,if_pos (show i*2%2 = 0 by omega),show i*2/2 = i by omega]
  have eq₂ : (fun i => y (i*2+1)) = d := by
    funext i
    simp only [y,if_neg (show (i*2+1)%2 ≠ 0 by omega),show (i*2+1)/2 = i by omega]
  unfold op
  rw [eq₁,eq₂]
  exact e

omit [Capacity M] in
theorem sequence {R : (Nat → Y) → (X → Prop) → Prop} (f : Y → X)
    (inj : Function.Injective f) (h : ∀ v, Can M (R v)) :
    Can M (fun p => ∀ v, (∀ i, p (f (v i))) → R v p) := by
  let code (v : Nat → Y) := fun i => some (f (v i))
  have u (c) : Can M (fun p => ∀ v, code v = c → R v p) := by
    by_cases g : ∃ v, code v = c
    · obtain ⟨i,rfl⟩ := g
      refine (h i).usingRule (fun p k v e => ?_)
      have : v = i := funext fun j => inj (Option.some.inj (congrFun e j))
      exact this.symm ▸ k
    exact fixed fun _ v e => (g ⟨_,e⟩).elim
  exact (many u).usingRule fun _ a v k => a (code v)
    (fun i _ e => Option.some.inj e ▸ k i) v rfl

end Can
end Closure
end
end CountableGround
#print axioms CountableGround.Closure.Can.existsPart
#print axioms CountableGround.Closure.Can.sequence
