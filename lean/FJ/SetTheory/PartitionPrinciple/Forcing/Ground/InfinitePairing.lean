import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.CardinalParameters

/-! Cardinal multiplication in the choice ground, including singular sizes.
No assumption about closure under sequences is required. -/

namespace DiagramStage.Construction
noncomputable section

open Zermelo
variable {A B X : Type 1}

private def top (a b : X) := @ite X (earlier a b) (Classical.propDecidable _) b a

private theorem atTop (a b : X) : (earlier a (top a b) ∨ a = top a b) ∧
    (earlier b (top a b) ∨ b = top a b) := by
  unfold top
  split
  · exact ⟨.inl (by assumption),.inr rfl⟩
  next h => exact ⟨.inr rfl,((line a b).resolve_left h).symm.imp_right Eq.symm⟩

private theorem inCut (f : B → X) (i : Function.Injective f) (a : X) :
    Size (Option (Prior earlier a)) {x : B // earlier (f x) a ∨ f x = a} := by
  classical
  apply (Size.same _).via (fun x => if h : earlier (f x.val) a then some ⟨f x.val,h⟩ else none)
  intro x y e
  apply Subtype.ext
  apply i
  dsimp only at e
  split at e <;> split at e
  · exact congrArg Subtype.val (Option.some.inj e)
  · contradiction
  · contradiction
  exact (x.property.resolve_left (by assumption)).trans
    (y.property.resolve_left (by assumption)).symm

private theorem byRank (rank : A → X)
    (h : ∀ a, ¬Size {x : A // earlier (rank x) (rank a) ∨ rank x = rank a} B) :
    Size B A := by
  let z (a : A) := (rank a,a)
  let r := Prod.Lex (@earlier X) (@earlier A)
  have w : WellFounded r := (Prod.lex ⟨_,wf⟩ ⟨_,wf⟩).wf
  apply indexInto (fun a b => r (z a) (z b)) (InvImage.wf z w)
  · intro x y
    dsimp only [r,z]
    rcases line (rank x) (rank y) with l|e|l
    · exact .inl (.left _ _ l)
    · rw [e]
      rcases line x y with t|t|t
      · exact .inl (.right _ t)
      · exact .inr (.inl t)
      exact .inr (.inr (.right _ t))
    exact .inr (.inr (.left _ _ l))
  intro a t
  have cut (x : Prior (fun a b => r (z a) (z b)) a) :
      earlier (rank x.val) (rank a) ∨ rank x.val = rank a := by
    have weak (u v : X × A) (g : r u v) : earlier u.1 v.1 ∨ u.1 = v.1 := by
      cases g with
      | left _ _ l => exact .inl l
      | right => exact .inr rfl
    exact weak _ _ x.property
  apply h a
  refine Size.under ?_ t
  exact (Size.same {x : A // earlier (rank x) (rank a) ∨ rank x = rank a}).via
    (fun x => ⟨x.val,cut x⟩) (fun _ _ e => Subtype.ext
      (congrArg (fun t : {x : A // earlier (rank x) (rank a) ∨ rank x = rank a} => t.val) e))

private theorem down {x y z : X} (a : earlier x y ∨ x = y) (b : earlier y z ∨ y = z) :
    earlier x z ∨ x = z := by
  rcases a with a|rfl
  · rcases b with b|rfl
    · exact .inl (trans a b)
    exact .inl a
  exact b

theorem Pairing.infinite (n : Size B Nat) : Pairing B := by
  apply Classical.byContradiction
  intro bad
  let fails (z : B → Prop) := ∃ D : Type 1, Size D Nat ∧ ¬Pairing D ∧ Size (Prior earlier z) D
  have someBad : ∃ z, fails z := by
    apply Classical.byContradiction
    intro k
    exact noPower B (indexInto earlier wf line fun z h => k ⟨z,B,n,bad,h⟩)
  obtain ⟨z,⟨D,num,err,f,inj⟩,least⟩ := first fails someBad
  let a (x : D) := (f x).val
  have i : Function.Injective a := fun _ _ h => inj (Subtype.ext h)
  let height (s : D × D) := top (a s.1) (a s.2)
  apply err
  refine ⟨num,byRank height ?_⟩
  intro t big
  have lt : earlier (height t) z := by
    unfold height top
    split
    · exact (f t.2).property
    exact (f t.1).property
  let J := Prior earlier (height t)
  let U := {x : D // earlier (a x) (height t) ∨ a x = height t}
  have u : Size (Option J) U := inCut a i _
  let R := {s : D × D // earlier (height s) (height t) ∨ height s = height t}
  have pair : Size (U × U) R := by
    let g (s : R) : U × U :=
      (⟨s.val.1,down (atTop (a s.val.1) (a s.val.2)).1 s.property⟩,
       ⟨s.val.2,down (atTop (a s.val.1) (a s.val.2)).2 s.property⟩)
    exact ⟨g,fun _ _ e => Subtype.ext (Prod.ext
      (congrArg (fun v : U × U => v.1.val) e) (congrArg (fun v : U × U => v.2.val) e))⟩
  have expand {C : Type 1} (p : Pairing C) (q : Size C J) : Size C D := by
    have w := (p.extra q).under u
    exact (p.product w w).under (pair.under big)
  by_cases l : Size Nat J
  · have w := (pairingNat.extra l).under u
    have d := (pairingNat.product w w).under (pair.under big)
    exact err ⟨num,num.under (pairingNat.product d d)⟩
  have j := compareSize l
  have q : Pairing J := Classical.byContradiction fun h =>
    least _ lt ⟨J,j,h,Size.same _⟩
  exact least _ lt ⟨D,num,err,expand q (Size.same _)⟩

#print axioms Pairing.infinite

end
end DiagramStage.Construction
