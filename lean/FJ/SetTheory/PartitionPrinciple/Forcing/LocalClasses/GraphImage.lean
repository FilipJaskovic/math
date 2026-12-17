import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.FrozenReversal

/-!
Keep the actual five graphs visible when changing from indices to labels.
The finite tags are part of the value on the left of the last graph.
-/
namespace Assemble
open DiagramForcing.Ground DiagramSelection
variable {I J A B M : Type 1}

def relabel (f : I → A) (g : J → B) (R : I → J → Prop) (a : A) (b : B) :=
  ∃ i j, R i j ∧ f i = a ∧ g j = b

variable {X : I → Prop} {Y : J → Prop} {R : I → J → Prop}

theorem Injects.relabelled (t : Injects X Y R) {f : I → A} {g : J → B}
    (fi : Function.Injective f) (gi : Function.Injective g) :
    Injects (image X f) (image Y g) (relabel f g R) := by
  constructor
  · intro a
    constructor
    · rintro ⟨i,h,rfl⟩
      obtain ⟨j,k⟩ := (t.defined i).mp h
      exact ⟨_,i,j,k,rfl,rfl⟩
    rintro ⟨_,i,j,h,rfl,_⟩
    exact ⟨i,(t.defined i).mpr ⟨j,h⟩,rfl⟩
  · rintro _ _ ⟨_,j,h,_,rfl⟩
    exact ⟨j,t.within h,rfl⟩
  · rintro _ _ _ ⟨i,j,h,rfl,rfl⟩ ⟨i',j',k,e,rfl⟩
    cases fi e
    exact congrArg g (t.function h k)
  rintro _ _ _ ⟨i,j,h,rfl,rfl⟩ ⟨i',j',k,rfl,e⟩
  cases gi e
  exact congrArg f (t.unique h k)

variable (f : I → A)

def rename (x : I → Prop) := image x f

theorem rename_inj (fi : Function.Injective f) : Function.Injective (rename f) := by
  intro x y e
  funext i
  have back (a : I → Prop) : rename f a (f i) ↔ a i := by
    constructor
    · rintro ⟨j,t,h⟩
      exact (fi h) ▸ t
    exact fun t => ⟨i,t,rfl⟩
  rw [← propext (back x),← propext (back y),e]

def packet (f : I → A) (x : Packet DiagramForcing.Two PUnit.{2} I) : Packet DiagramForcing.Two PUnit.{2} A :=
  ⟨x.tag,fun u => f (x.data u)⟩

theorem packet_inj (fi : Function.Injective f) : Function.Injective (packet f) := by
  intro x y e
  exact Packet.ext (congrArg (fun z : Packet DiagramForcing.Two PUnit.{2} A => z.tag) e)
    (fun u => fi (congrArg (fun z => z.data u) e))

theorem imageUnion (P O : I → Prop) :
    image (fun i => P i ∨ O i) f = fun a => image P f a ∨ image O f a := by
  funext a
  apply propext
  constructor
  · rintro ⟨i,h|h,rfl⟩
    · exact .inl ⟨i,h,rfl⟩
    exact .inr ⟨i,h,rfl⟩
  rintro (⟨i,h,rfl⟩|⟨i,h,rfl⟩)
  · exact ⟨i,.inl h,rfl⟩
  exact ⟨i,.inr h,rfl⟩

theorem imagePair (O : I → Prop) :
    image (twoCopies O) (packet f) = twoCopies (image O f) := by
  funext a
  apply propext
  constructor
  · rintro ⟨x,h,rfl⟩ u
    exact ⟨_,h u,rfl⟩
  intro h
  obtain ⟨i,u,s⟩ := h PUnit.unit
  exact ⟨⟨a.tag,fun _ => i⟩,fun _ => u,Packet.ext rfl (fun ⟨⟩ => s)⟩

theorem disjointImages (fi : Function.Injective f) {P O : I → Prop}
    (disj : ∀ i, O i → ¬P i) : ∀ a, image O f a → ¬image P f a := by
  rintro a ⟨i,h,rfl⟩ ⟨j,k,e⟩
  exact disj _ h ((fi e) ▸ k)

/-- Only on occupied inputs do we require agreement with a prescribed
relation. Its other rows have no role in naming the classes. -/
theorem imageClasses (X : I → Prop) (r : I → I → Prop) (R : A → A → Prop)
    (row : ∀ i, X i → rename f (r i) = R (f i)) :
    image (image X r) (rename f) = image (image X f) R := by
  funext a
  apply propext
  constructor
  · rintro ⟨_,⟨i,h,rfl⟩,rfl⟩
    exact ⟨_,⟨i,h,rfl⟩,(row i h).symm⟩
  rintro ⟨_,⟨i,h,rfl⟩,rfl⟩
  exact ⟨_,⟨i,h,rfl⟩,row i h⟩

end Assemble
#print axioms Assemble.Injects.relabelled
#print axioms Assemble.imageClasses
