import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.ChoiceOrder
import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Capacity

/-! Given a bound B, cut a wellordering of its power set just before
the first point whose predecessors do not fit in B. This gives an
initial ordinal strictly larger than B. -/
namespace DiagramStage.Construction
noncomputable section
universe u v w x
variable {A : Type u} {B : Type v} {C : Type w} {D : Type x}

open Zermelo

theorem noPower (B : Type v) : ¬Size B (B → Prop) := by
  rintro ⟨f,i⟩
  let s : B → Prop := fun b => ∀ t, f t = b → ¬t b
  have h : s (f s) := by
    intro t e k
    obtain rfl := i e
    exact k s rfl k
  exact h s rfl h

abbrev Prior (r : A → A → Prop) (a : A) := {x // r x a}

/-- Transfinite recursion into a target larger than every initial segment. -/
theorem indexInto (r : A → A → Prop) (w : WellFounded r)
    (line : ∀ a b, r a b ∨ a = b ∨ r b a)
    (high : ∀ a, ¬Size (Prior r a) C) : Size C A := by
  have new (a : A) (u : ∀ b, r b a → C) : ∃ c : C, ∀ b h, u b h ≠ c := by
    apply Classical.byContradiction
    intro k
    apply high a
    refine (Size.same (Prior r a)).image (fun x => u x.val x.property) ?_
    intro c
    apply Classical.byContradiction
    exact fun none => k ⟨c,fun b h e => none ⟨⟨b,h⟩,e⟩⟩
  let add := fun a u => Classical.choose (new a u)
  let f : A → C := w.fix (C:=fun _ => C) add
  have avoids (a b : A) (h : r b a) : f b ≠ f a := by
    have t : f a = add a (fun x _ => f x) := WellFounded.fix_eq w add a
    rw [t]
    exact Classical.choose_spec (new a (fun x _ => f x)) b h
  refine ⟨f,?_⟩
  intro x y h
  rcases line x y with l|e|p
  · exact (avoids y x l h).elim
  · exact e
  exact (avoids x y p h.symm).elim

theorem compareSize (h : ¬Size B C) : Size C B :=
  indexInto (@earlier B) wf line fun _ small => h (((Size.same B).sub _).under small)

structure AboveSize (B : Type v) where
  key : B → Prop
  bound : Size B (Prior earlier key)

namespace AboveSize
theorem ext {x y : AboveSize B} (h : x.key = y.key) : x = y := by
  cases x
  cases y
  cases h
  rfl

def prior (x y : AboveSize B) := earlier x.key y.key

theorem before (x : AboveSize B) : Size B (Prior prior x) :=
  x.bound.via (fun u => ⟨u.val.key,u.property⟩)
    (fun _ _ h => Subtype.ext (ext (congrArg Subtype.val h)))

theorem tooLarge (B : Type v) : ¬Size B (AboveSize B) := by
  intro small
  by_cases e : ∃ a : B → Prop, ¬Size B (Prior earlier a)
  · obtain ⟨a,h,k⟩ := first _ e
    apply h
    refine small.via (fun u => ⟨u.val, Classical.byContradiction (k u.val u.property)⟩) ?_
    exact fun _ _ v => Subtype.ext (congrArg key v)
  apply noPower B
  refine small.via (fun a => ⟨a,Classical.byContradiction (fun n => e ⟨a,n⟩)⟩) ?_
  exact fun _ _ h => congrArg key h

theorem total (x y : AboveSize B) : prior x y ∨ x = y ∨ prior y x :=
  (line x.key y.key).imp id (fun h => h.imp ext id)

theorem wfPrior : WellFounded (@prior B) :=
  InvImage.wf key wf

theorem fits (e : ¬Size B C) : Size C (AboveSize B) :=
  indexInto prior wfPrior total fun x k => e ((before x).under k)


theorem least (f : AboveSize B → Prop) (e : ∃ x, f x) :
    ∃ a, f a ∧ ∀ b, prior b a → ¬f b := by
  obtain ⟨a,h⟩ := e
  induction a using wfPrior.induction with
  | h i ih =>
    by_cases k : ∃ j, prior j i ∧ f j
    · obtain ⟨j,l,m⟩ := k
      exact ih j l m
    exact ⟨i,h,fun j l m => k ⟨j,l,m⟩⟩

theorem anyPoint (B : Type v) : Nonempty (AboveSize B) := by
  obtain ⟨a,h⟩ := first (fun _ : B → Prop => True) ⟨fun _ => False,trivial⟩
  have n : ∀ x : Prior earlier a, False := fun x => h.2 x.val x.property trivial
  exact ⟨a,fun x => (n x).elim,fun x => (n x).elim⟩

end AboveSize

structure Pairing (B : Type v) : Prop where
  numbers : Size B Nat
  pairs : Size B (B × B)

variable (p : Pairing B)
include p
theorem Pairing.product (a : Size B A) (c : Size B C) : Size B (A × C) := by
  obtain ⟨f,h⟩ := a
  obtain ⟨g,k⟩ := c
  exact p.pairs.via (fun z => (f z.1,g z.2))
    (fun _ _ e => Prod.ext (h (Prod.mk.inj e).1) (k (Prod.mk.inj e).2))

theorem Pairing.extra (a : Size B A) : Size B (Option A) := by
  obtain ⟨f,h⟩ := p.numbers
  obtain ⟨g,k⟩ := a
  apply p.pairs.via (fun x => match x with
    | none => (f 0,f 0)
    | some u => (f 1,g u))
  rintro (_|x) (_|y) e
  · rfl
  · exact (Nat.zero_ne_one (h (Prod.mk.inj e).1)).elim
  · exact (Nat.zero_ne_one (h (Prod.mk.inj e).1.symm)).elim
  exact congrArg some (k (Prod.mk.inj e).2)

namespace AboveSize

theorem later (a : AboveSize B) : ∃ b, prior a b := by
  classical
  apply Classical.byContradiction
  intro k
  apply tooLarge B
  have eq (x : AboveSize B) (h : ¬prior x a) : x = a :=
    ((total _ _).resolve_left h).resolve_right (fun e => k ⟨x,e⟩)
  apply (p.extra (before a)).via (fun x =>
    if h : prior x a then some ⟨x,h⟩ else none)
  intro x y e
  dsimp only at e
  split at e <;> split at e
  · exact congrArg Subtype.val (Option.some.inj e)
  · contradiction
  · contradiction
  · exact (eq x (by assumption)).trans (eq y (by assumption)).symm


theorem boundedBy {J : Type u} (b : Size B J) (f : J → AboveSize B) : ∃ a, ∀ n, prior (f n) a := by
  apply Classical.byContradiction
  intro no
  have occurs (x : AboveSize B) : ∃ n, prior x (f n) := by
    obtain ⟨y,k⟩ := later p x
    apply Classical.byContradiction
    intro h
    apply no
    refine ⟨y,fun n => ?_⟩
    rcases total x (f n) with l|e|w
    · exact (h ⟨n,l⟩).elim
    · exact e ▸ k
    exact trans w k
  let pos x := Classical.choose (occurs x)
  let row (x : AboveSize B) : Prior prior (f (pos x)) :=
    ⟨x,Classical.choose_spec (occurs x)⟩
  have small : Size B (Σ n, Prior prior (f n)) := by
    apply (p.product b (Size.same B)).via
      (fun t => (t.1,Classical.choose (before (f t.1)) t.2))
    rintro ⟨i,u⟩ ⟨j,v⟩ e
    have h : i = j := (Prod.mk.inj e).1
    subst j
    exact congrArg (Sigma.mk i) (Classical.choose_spec (before (f i)) (Prod.mk.inj e).2)
  apply tooLarge B
  exact small.image (fun s => s.2.val) fun x => ⟨⟨pos x,row x⟩,rfl⟩

theorem bounded (f : Nat → AboveSize B) : ∃ a, ∀ n, prior (f n) a :=
  boundedBy p p.numbers f

theorem timesBound : Size (AboveSize B) (AboveSize B × B) := by
  let r := Prod.Lex (@prior B) (@earlier B)
  have w : WellFounded r := (Prod.lex ⟨_,wfPrior⟩ ⟨_,wf⟩).wf
  have l : ∀ a b, r a b ∨ a = b ∨ r b a := by
    rintro ⟨x,i⟩ ⟨y,j⟩
    rcases total x y with k|rfl|k
    · exact .inl (.left _ _ k)
    · rcases line i j with h|rfl|h
      · exact .inl (.right _ h)
      · exact .inr (.inl rfl)
      exact .inr (.inr (.right _ h))
    exact .inr (.inr (.left _ _ k))
  apply indexInto r w l
  rintro ⟨a,b⟩ h
  obtain ⟨c,k⟩ := later p a
  have low (z : Prior r (a,b)) : prior z.val.1 c := by
    rcases z with ⟨⟨x,y⟩,s⟩
    cases s with
    | left _ _ t => exact trans t k
    | right => exact k
  have bound : Size B (Prior r (a,b)) := by
    apply (p.product (before c) (Size.same B)).via (fun z => (⟨z.val.1,low z⟩,z.val.2))
    intro i j e
    exact Subtype.ext (Prod.ext (congrArg Subtype.val (Prod.mk.inj e).1) (Prod.mk.inj e).2)
  exact tooLarge B (bound.under h)

end AboveSize
end
end DiagramStage.Construction
#print axioms DiagramStage.Construction.AboveSize.timesBound
#print axioms DiagramStage.Construction.AboveSize.bounded
