import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.InitialOrder
import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Supports

/-! A regular length with small proper initial segments. Use a wellorder
of the dependent sum of all types in the lowest universe. Cutting at
the first non-small segment avoids any continuum hypothesis. -/
namespace DiagramStage.Construction
noncomputable section
open Zermelo
universe u
variable {M : Type 1} {A : Type u}

abbrev AlphabetOfTypes := Σ J : Type, J

theorem unboundedTypes : ¬Tiny AlphabetOfTypes := by
  rintro ⟨J,h⟩
  apply noPower J
  exact h.via (fun s => ⟨J → Prop,s⟩) (fun _ _ e => eq_of_heq (Sigma.mk.inj e).2)

structure RowLength where
  key : AlphabetOfTypes
  bound : Tiny (Prior earlier key)

namespace RowLength

theorem ext {x y : RowLength} (h : x.key = y.key) : x = y := by
  cases x; cases y; cases h; rfl

def prior (x y : RowLength) := earlier x.key y.key

theorem before (x : RowLength) : Tiny (Prior prior x) :=
  x.bound.via (fun z => ⟨z.val.key,z.property⟩)
    (fun _ _ e => Subtype.ext (ext (congrArg Subtype.val e)))

theorem high : ¬Tiny RowLength := by
  intro h
  by_cases e : ∃ a : AlphabetOfTypes, ¬Tiny (Prior earlier a)
  · obtain ⟨a,b,c⟩ := first _ e
    apply b
    refine h.via (fun x => ⟨x.val,Classical.byContradiction (c x.val x.property)⟩) ?_
    exact fun _ _ v => Subtype.ext (congrArg key v)
  apply unboundedTypes
  refine h.via (fun a => ⟨a,Classical.byContradiction (fun n => e ⟨a,n⟩)⟩) ?_
  exact fun _ _ v => congrArg key v

theorem contains (J : Type) : Size RowLength J :=
  compareSize fun v => high ⟨J,v⟩

theorem total (x y : RowLength) : prior x y ∨ x = y ∨ prior y x :=
  (line x.key y.key).imp id (fun h => h.imp ext id)

theorem wfPrior : WellFounded prior := InvImage.wf key wf

theorem least (p : RowLength → Prop) (a : ∃ x, p x) :
    ∃ x, p x ∧ ∀ y, prior y x → ¬p y := by
  obtain ⟨x,h⟩ := a
  induction x using wfPrior.induction with
  | h i ih =>
    by_cases k : ∃ j, prior j i ∧ p j
    · obtain ⟨j,l,m⟩ := k
      exact ih j l m
    exact ⟨i,h,fun j l m => k ⟨j,l,m⟩⟩

def start : RowLength := Classical.choose (contains Nat) 0

theorem later (a : RowLength) : ∃ b, prior a b := by
  classical
  apply Classical.byContradiction
  intro k
  have eq (x : RowLength) (h : ¬prior x a) : x = a :=
    ((total _ _).resolve_left h).resolve_right (fun e => k ⟨x,e⟩)
  apply high
  apply (before a).option.via (fun x =>
    if h : prior x a then some ⟨x,h⟩ else none)
  intro x y e
  dsimp only at e
  split at e <;> split at e
  · exact congrArg Subtype.val (Option.some.inj e)
  · contradiction
  · contradiction
  · exact (eq x (by assumption)).trans (eq y (by assumption)).symm

theorem bounded (s : Tiny A) (f : A → RowLength) : ∃ a, ∀ n, prior (f n) a := by
  apply Classical.byContradiction
  intro no
  have occurs (x : RowLength) : ∃ n, prior x (f n) := by
    obtain ⟨y,k⟩ := later x
    apply Classical.byContradiction
    intro h
    apply no
    refine ⟨y,fun n => ?_⟩
    rcases total x (f n) with l|e|w
    · exact (h ⟨n,l⟩).elim
    · exact e ▸ k
    exact trans w k
  have small : Tiny (Σ n, Prior prior (f n)) := s.indexed fun n => before (f n)
  apply high
  exact small.image (fun p => p.2.val) fun x =>
    ⟨⟨_,x,Classical.choose_spec (occurs x)⟩,rfl⟩

theorem indexes (h : ¬Tiny A) : Size A RowLength :=
  indexInto prior wfPrior total fun x l => h ((before x).under l)

/-- Order by a bound, breaking ties using a fixed wellorder. -/
theorem stratify (f : A → RowLength)
    (small : ∀ a, Tiny {x // prior (f x) a}) : Size RowLength A := by
  let q := Prod.Lex prior (@earlier A)
  let r (x y : A) := q (f x,x) (f y,y)
  have w : WellFounded q := (Prod.lex ⟨_,wfPrior⟩ ⟨_,wf⟩).wf
  have l : ∀ a b, r a b ∨ a = b ∨ r b a := by
    intro i j
    unfold r
    rcases total (f i) (f j) with k|e|k
    · exact .inl (.left _ _ k)
    · rw [e]
      rcases line i j with h|h|h
      · exact .inl (.right _ h)
      · exact .inr (.inl h)
      exact .inr (.inr (.right _ h))
    exact .inr (.inr (.left _ _ k))
  apply indexInto r (InvImage.wf (fun x => (f x,x)) w) l
  intro x h
  obtain ⟨z,t⟩ := later (f x)
  have weak {a b : RowLength} {i j : A} (k : q (a,i) (b,j)) : prior a b ∨ a = b := by
    cases k with
    | left _ _ g => exact .inl g
    | right => exact .inr rfl
  have lt (s : Prior r x) : prior (f s.val) z := by
    rcases weak s.property with a|a
    · exact trans a t
    exact a.symm ▸ t
  exact high (((small z).via (fun s : Prior r x => ⟨s.val,lt s⟩)
    (fun _ _ e => Subtype.ext (congrArg (fun i : {y // prior (f y) z} => i.val) e))).under h)

theorem shortSequences {A : Type u} (s : Tiny A) : Size RowLength (A → RowLength) := by
  let f (x : A → RowLength) := Classical.choose (bounded s x)
  apply stratify f
  intro a
  have low (t : {x // prior (f x) a}) (i : A) : prior (t.val i) a :=
    trans (Classical.choose_spec (bounded s t.val) i) t.property
  apply (s.functions (before a)).via (fun t i => ⟨t.val i,low t i⟩)
  exact fun _ _ e => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun e i))

theorem smallSets : Size RowLength (Pool RowLength) := by
  let witness (p : Pool RowLength) := bounded p.property (fun x => x.val)
  let f (p : Pool RowLength) := Classical.choose (witness p)
  apply stratify f
  intro a
  have low (s : {p // prior (f p) a}) (x : RowLength) (h : s.val.val x) : prior x a :=
    trans (Classical.choose_spec (witness s.val) ⟨x,h⟩) s.property
  apply ((before a).functions (Tiny.base Prop)).via
    (fun s i => s.val.val i.val)
  intro s t e
  refine Subtype.ext (Subtype.ext (funext fun i => propext ⟨fun k => ?_,fun k => ?_⟩))
  · exact (congrFun e ⟨i,low s i k⟩).mp k
  exact (congrFun e ⟨i,low t i k⟩).mpr k

theorem capacity : Capacity RowLength where
  numbers := contains Nat
  streams := shortSequences (Tiny.base Nat)
  room _ := contains
  pool _ := smallSets

end RowLength

instance (κ : Type 1) : FitsRows RowLength κ := ⟨fun u => (RowLength.high u).elim⟩

theorem Capacity.large {M κ : Type 1} [Capacity M] [FitsRows M κ] :
    DiagramForcing.Ample κ M := by
  intro J h f t
  have s : Size J M := ⟨f,t⟩
  have a := FitsRows.small (κ:=κ) (Tiny.base J |>.under s)
  exact noPower Nat (((h a).under s).under (Size.prop (M:=M)).seq)

theorem Size.rows {M : Type 1} (h : ¬Tiny M) : Size M RowLength :=
  RowLength.indexes h

end
end DiagramStage.Construction

#print axioms DiagramStage.Construction.RowLength.capacity
