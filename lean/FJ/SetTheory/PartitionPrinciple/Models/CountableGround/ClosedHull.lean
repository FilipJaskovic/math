import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.SmallHull

/-! The first reduction. Construct an elementary substructure
of size at most the row length, closed under any
prescribed coding of countable sequences. -/
namespace CountableGround
open DiagramStage.Construction
open HorizontalSuffix (Thin)
open Material (Matrix)
noncomputable section
namespace Hull
variable {X Y I : Type 1} {n : Nat}

variable {M : Type 1} [Capacity M]
omit [Capacity M] in
theorem imageBound (u : Size M Y) (f : Y → X) : Size M {x : X // ∃ y, f y = x} := by
  refine u.image (fun y => ⟨f y,y,rfl⟩) ?_
  rintro ⟨x,y,rfl⟩
  exact ⟨y,rfl⟩

theorem combineBound {p q : X → Prop} (a : Size M (Subtype p)) (b : Size M (Subtype q)) :
    Size M {x : X // p x ∨ q x} := by
  refine (a.sum b).image (Sum.elim (fun y => ⟨_,.inl y.property⟩)
    (fun y => ⟨_,.inr y.property⟩)) ?_
  rintro ⟨x,h|h⟩
  · exact ⟨.inl ⟨x,h⟩,rfl⟩
  exact ⟨.inr ⟨x,h⟩,rfl⟩

variable (r : X → X → Prop) (z : X) (c : (Nat → X) → X)

theorem outputBound {p : X → Prop} (s : Size M (Subtype p)) :
    Size M (Subtype (outputs r z p)) := by
  let arg (n : Nat) := Matrix (n+1) × (Fin n → Subtype p)
  have w (n) : Size M (arg n) := (Size.nat.under (matrices _)).prod
    (s.family ⟨Fin.val,fun _ _ h => Fin.ext h⟩)
  apply (Size.nat.pair w).image (fun a =>
    ⟨_,a.1,a.2.1,a.2.2,rfl⟩)
  rintro ⟨x,n,f,v,rfl⟩
  exact ⟨⟨n,f,v⟩,rfl⟩

def codes (p : X → Prop) (x : X) := ∃ v : Nat → Subtype p, c (fun i => (v i).val) = x

def step (s p : X → Prop) (x : X) := s x ∨ outputs r z p x ∨ codes c p x

def closed (c : (Nat → X) → X) (p : X → Prop) := ∀ v, (∀ i, p (v i)) → p (c v)

include z in
theorem first {s : X → Prop} (u : Size RowLength (Subtype s)) :
    ∃ p, Size RowLength (Subtype p) ∧ (∀ x, s x → p x) ∧ elementary r p ∧ closed c p := by
  let op := step r z c s
  have small (p : X → Prop) (t : Size RowLength (Subtype p)) :
      Size RowLength (Subtype (op p)) :=
    combineBound u (combineBound (outputBound r z t)
      (imageBound t.seq (fun v => c (fun i => (v i).val))))
  refine ⟨Collection.all (rounds RowLength) op,Collection.small (rounds RowLength) op small,fun x l =>
    Collection.below (rounds RowLength) op (rounds RowLength).start _ (.inl l),tv r z ?_,?_⟩
  · rintro x ⟨n,f,v,w⟩
    have q := (Task.short (L:=Fin n) ⟨Fin.val,fun _ _ e => Fin.ext e⟩).image
      (fun i => (v i).val)
    obtain ⟨a,t⟩ := Collection.catches (rounds RowLength) op q
    have e (i : Fin n) := t _ ⟨i,trivial,rfl⟩ (v i).property
    exact Collection.below (rounds RowLength) op a _ (.inr (.inl ⟨n,f,fun i => ⟨_,e i⟩,w⟩))
  intro v w
  obtain ⟨a,t⟩ := Collection.catches (rounds RowLength) op (Thin.nat.image v)
  exact Collection.below (rounds RowLength) op a _ (.inr (.inr ⟨fun i => ⟨_,t _ ⟨i,trivial,rfl⟩ (w i)⟩,rfl⟩))

end Hull
end
end CountableGround

#print axioms CountableGround.Hull.first
