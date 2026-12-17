import FJ.SetTheory.PartitionPrinciple.Forcing.Permutations

/-!
Discharging the fill and permutation hypotheses for placements.
No restriction on the two overlapping supports is needed.
-/
namespace DiagramForcing
open LiftedProbe (Order Join leOfEq)
open LiftedProbe.Order (trans)
open HorizontalProbe (Monoid)
open DiagramStage (System)
open DiagramStage.System (endpt root source fits)
open DiagramSelection
noncomputable section

variable {T P G I : Type 1} [Monoid T] [Order P] [Mul P] [System P T]
open DiagramStage.Construction (Size Capacity)
variable {kind : I → Bool} {M X Y N : Type 1}

open Point

theorem smallOn (h : Size M X) (a : X → I → Prop)
    (k : ∀ {x i j}, a x i → a x j → i = j) : Size M {i // ∃ x, a x i} := by
  apply h.via (fun i => Classical.choose i.property)
  intro i j e
  exact Subtype.ext (k (Classical.choose_spec i.property)
    ((congrArg (fun x => a x j.val) e.symm).mp (Classical.choose_spec j.property)))

theorem reserve.fills (r : reserve M kind) (h : Size M (T ⊕ P)) :
    Fillable P T kind := by
  intro a c k e
  obtain ⟨z,b,t,d⟩ := r h (smallOn h a k) color Subtype.val
  have dis : ∀ {x y i}, a y i → z x ≠ i := fun {x y i} w => d x ⟨i,y,w⟩
  let m : T ⊕ P → I → Prop := fun x i => a x i ∨ (¬ (∃ j, a x j)) ∧ z x = i
  refine ⟨⟨1,m,?_,?_,?_,?_⟩,rfl,fun w => .inl w⟩
  · intro x
    refine ⟨fun _ => ?_,fun _ => openOne _⟩
    by_cases w : ∃ j, a x j
    · obtain ⟨j,u⟩ := w
      exact ⟨j,.inl u⟩
    · exact ⟨z x,.inr ⟨w,rfl⟩⟩
  · rintro x i (w|⟨_,rfl⟩)
    · exact c w
    · exact t x
  · rintro x i j (w|⟨l,rfl⟩) (u|⟨f,rfl⟩)
    · exact k w u
    · exact (f ⟨i,w⟩).elim
    · exact (l ⟨j,u⟩).elim
    · rfl
  · rintro x y i (w|⟨_,p⟩) (u|⟨_,q⟩)
    · exact e w u
    · exact (dis w q).elim
    · exact (dis u p).elim
    · exact b (p.trans q.symm)

variable [Capacity M]

theorem twoSmall {s t : I → Prop} (a : Size M (Subtype s)) (b : Size M (Subtype t)) :
    Size M {i // s i ∨ t i} := by
  refine (a.sum b).image (Sum.elim (fun x => ⟨x.val,.inl x.property⟩)
    (fun y => ⟨y.val,.inr y.property⟩)) ?_
  rintro ⟨i,(h|h)⟩
  · exact ⟨.inl ⟨i,h⟩,rfl⟩
  · exact ⟨.inr ⟨i,h⟩,rfl⟩

theorem reserve.room (r : reserve M kind) (h : Size M (T ⊕ P)) :
    Tile.Room P T (Perm kind) kind := by
  have small : ∀ t : Tile P T I kind, Size M (Subtype t.contains) :=
    fun t => smallOn h t.puts t.single
  constructor
  · intro t x y
    obtain ⟨z,k,c,d⟩ := r (small t) (twoSmall (small t) (twoSmall (small x) (small y)))
      (fun j => kind j.val) Subtype.val
    obtain ⟨g,f⟩ := Perm.exchange Subtype.val z (fun _ _ e => Subtype.ext e) k
      (fun j => (c j).symm) (fun i j e => d j ⟨i.val,.inl i.property⟩ e.symm)
    refine ⟨g,fun i w => ?_⟩
    have e : g • i = z ⟨i,w⟩ := f ⟨i,w⟩
    rw [e]
    exact ⟨fun u => d _ ⟨_,.inl u⟩ rfl,fun u => d _ ⟨_,.inr (.inl u)⟩ rfl,
      fun u => d _ ⟨_,.inr (.inr u)⟩ rfl⟩
  · intro s t f c e
    obtain ⟨g,u⟩ := r.extend (twoSmall (small s) (small t)) Subtype.val (f ∘ Subtype.val)
      (fun _ _ a => Subtype.ext a)
      (fun i j a => Subtype.ext (e _ _ i.property j.property a))
      (fun i => c _ i.property)
    exact ⟨g,fun i p => u ⟨i,p⟩⟩
end
end DiagramForcing
#print axioms DiagramForcing.reserve.fills
#print axioms DiagramForcing.reserve.room
