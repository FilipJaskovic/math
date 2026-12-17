import FJ.SetTheory.PartitionPrinciple.Diagrams.Suffixes.Countable

/-! Working inside the final monoid, record the generators of an
ordered list of operations. Each operation depends on countably many
prior ones. No operation is moved across another. -/
namespace HorizontalSuffix
open LiftedProbe HorizontalProbe HorizontalWords
open Order (trans)
open Monoid (assoc oneMul mulOne cancel leIff)
noncomputable section

variable {T U V : Type 1} [Monoid T] [Monoid U] [Monoid V]

variable {I : Type 1} [Order I]


namespace Part
variable {C D : Part T}
def sub (C D : Part T) : Prop := ∀ {x}, C.mem x → D.mem x
theorem eq (a : sub C D) (b : sub D C) : C = D := by
  cases C
  cases D
  congr 1
  exact funext fun _ => propext ⟨a,b⟩

def grow (C : Part T) (s : T → Prop) : Part T := span (fun x => C.mem x ∨ s x)
theorem before (s : T → Prop) : sub C (C.grow s) := fun h => Words.letter (Or.inl h)
theorem after {s : T → Prop} {x : T} (h : s x) : (C.grow s).mem x :=
  Words.letter (Or.inr h)
theorem lifted {s : T → Prop} (a : sub C D) (b : ∀ x, s x → D.mem x) :
    sub (C.grow s) D := included (fun {x} h => h.elim (fun h => a h) (b x))

end Part

def lt (i j : I) := i ≤ j ∧ i ≠ j

theorem ltSide {i j k : I} (a : i ≤ j) (b : lt j k) : lt i k :=
  ⟨trans a b.1, by rintro rfl; exact b.2 (Order.antisymm b.1 a)⟩

theorem ltDown {i j k : I} (a : lt i j) (b : j ≤ k) : lt i k :=
  ⟨trans a.1 b,by rintro rfl; exact a.2 (Order.antisymm a.1 b)⟩

structure Operations (I T : Type 1) [Order I] [Monoid T] where
  founded : WellFounded (@lt I _)
  line : ∀ i j : I, i ≤ j ∨ j ≤ i
  initial : T
  gen : I → T → Prop
  small : ∀ i, Thin (gen i)
  deps : I → I → Prop
  localDeps : ∀ i, Thin (deps i)
  prior : ∀ {i j}, deps i j → lt j i

namespace Operations
variable (O : Operations I T) {s t : I → Prop} {i j : I} {x y : T}

def symbols (s : I → Prop) (x : T) := x = O.initial ∨ ∃ i, s i ∧ O.gen i x
def group (s : I → Prop) : Part T := Part.span (O.symbols s)
def past (i : I) := O.group (fun j => lt j i)
def thru (i : I) := O.group (fun j => j ≤ i)
def Required (i : I) (C : Part T) :=
  C.mem O.initial ∧ ∀ j, O.deps i j → ∀ x, O.gen j x → C.mem x

structure Sound : Prop where
  covers : ∀ x, (O.group (fun _ => True)).mem x
  birth : ∀ i, Pair (O.past i) (O.thru i)
  extend : ∀ {i C D}, Pair C D → D.sub (O.past i) → O.Required i C →
    Pair (C.grow (O.gen i)) (D.grow (O.gen i))

theorem thin (a : Thin s) : Thin (O.group s).mem :=
  Part.countSpan ((Thin.single _).union (a.fibers (fun i _ => O.small i)))

theorem leaf (s : I → Prop) : (O.group s).mem O.initial := Part.Words.letter (Or.inl rfl)

theorem generator (h : s i) (k : O.gen i x) : (O.group s).mem x :=
  Part.Words.letter (Or.inr ⟨_,h,k⟩)

theorem groupSub {C : Part T} (h : C.mem O.initial)
    (k : ∀ i, s i → ∀ x, O.gen i x → C.mem x) : (O.group s).sub C := by
  apply Part.included
  rintro _ (rfl|⟨i,a,b⟩)
  · exact h
  exact k _ a _ b

theorem monotone (a : ∀ i, s i → t i) : (O.group s).sub (O.group t) :=
  O.groupSub (O.leaf _) (fun i h _ k => O.generator (a i h) k)

theorem adj (s : I → Prop) (i : I) :
    O.group (fun j => s j ∨ j = i) = (O.group s).grow (O.gen i) := by
  apply Part.eq
  · apply O.groupSub (Part.before _ (O.leaf s))
    rintro _ (h|rfl) x k
    · exact Part.before _ (O.generator h k)
    exact Part.after k
  apply Part.lifted
  · exact O.monotone (fun _ h => Or.inl h)
  exact fun x k => O.generator (s:=fun j => s j ∨ j = i) (i:=i) (Or.inr rfl) k

theorem picks (h : (O.group s).mem x) :
    ∃ J : I → Prop, Thin J ∧ (∀ i, J i → s i) ∧ (O.group J).mem x := by
  change Part.Words (O.symbols s) x at h
  induction h with
  | one   => exact ⟨fun _ => False,⟨fun _ => none,fun _ h => h.elim⟩,
      fun _ h => h.elim,(O.group _).unit⟩
  | letter h =>
    rcases h with rfl|⟨i,a,b⟩
    · exact ⟨fun _ => False,⟨fun _ => none,fun _ h => h.elim⟩,
        fun _ h => h.elim,O.leaf _⟩
    exact ⟨_,Thin.single i,by rintro _ rfl; exact a,O.generator rfl b⟩
  | product _ _ a b =>
    obtain ⟨l,u,m,v⟩ := a
    obtain ⟨r,w,n,t⟩ := b
    exact ⟨_,u.union w,fun _ a => a.elim (m _) (n _),
      (O.group _).mul (O.monotone (fun _ => Or.inl) v) (O.monotone (fun _ => Or.inr) t)⟩

theorem covering {s' : T → Prop} (h : O.Sound) (a : Thin s') :
    ∃ J : I → Prop, Thin J ∧ (∀ x, s' x → (O.group J).mem x) ∧
      ∀ i j, J i → O.deps i j → J j := by
  classical
  let F := fun x => Classical.choose (O.picks (h.covers x))
  have p := fun x => Classical.choose_spec (O.picks (h.covers x))
  have u : Thin (fun i => ∃ x, s' x ∧ F x i) := a.fibers (fun x _ => (p x).1)
  obtain ⟨J,t,c,d⟩ := Closure.select _ O.deps u O.localDeps
  exact ⟨J,t,fun x b => O.monotone (s:=F x) (fun i r => c i ⟨x,b,r⟩) (p x).2.2,d⟩


def upto (s : I → Prop) (i : I) := fun j => s j ∧ j ≤ i
def below (s : I → Prop) (i : I) := fun j => s j ∧ lt j i

theorem cut (x : T) (h : (O.group s).mem x) (a : ∀ j, s j → t j) (b : t i) :
    ∃ j, t j ∧ i ≤ j ∧ (O.group (upto s j)).mem x := by
  change Part.Words (O.symbols s) x at h
  induction h generalizing i with
  | one => exact ⟨_,b,Order.rfl,(O.group _).unit⟩
  | letter h =>
    rcases h with rfl|⟨j,p,k⟩
    · exact ⟨_,b,Order.rfl,O.leaf _⟩
    rcases O.line i j with u|u
    · exact ⟨_,a _ p,u,O.generator (s:=upto s j) ⟨p,Order.rfl⟩ k⟩
    exact ⟨_,b,Order.rfl,O.generator (s:=upto s i) ⟨p,u⟩ k⟩
  | product _ _ f g =>
    obtain ⟨j,m,u,v⟩ := f b
    obtain ⟨k,n,w,p⟩ := g m
    exact ⟨_,n,trans u w,(O.group _).mul
      (O.monotone (fun _ h => ⟨h.1,trans h.2 w⟩) v) p⟩

theorem cutPair (b : s i) (a : ∀ j, t j → s j)
    (h : ∀ j, s j → i ≤ j → Pair (O.group (upto t j)) (O.group (upto s j))) :
    Pair (O.group t) (O.group s) := by
  refine ⟨O.monotone a,?_⟩
  intro x y u v
  obtain ⟨j,m,f,g⟩ := O.cut _ u (fun _ => id) b
  obtain ⟨k,n,w,p⟩ := O.cut _ v a m
  have r := (h _ n (trans f w)).right
    (O.monotone (fun _ h => ⟨h.1,trans h.2 w⟩) g) p
  exact O.monotone (fun _ h => h.1) r

theorem cutStep (a : s i) : O.group (upto s i) =
    (O.group (below s i)).grow (O.gen i) := by
  rw [←O.adj]
  apply congrArg O.group
  funext j
  apply propext
  constructor
  · intro h
    by_cases e : j = i
    · exact Or.inr e
    exact Or.inl ⟨h.1,h.2,e⟩
  rintro (⟨p,k,_⟩|rfl)
  · exact ⟨p,k⟩
  exact ⟨a,Order.rfl⟩

theorem pastStep (i : I) : O.thru i = (O.past i).grow (O.gen i) := by
  unfold thru past
  rw [←O.adj]
  apply congrArg O.group
  funext j
  exact propext ⟨fun p => Classical.or_iff_not_imp_right.mpr fun n => ⟨p,n⟩,
    by rintro (k|rfl); exact k.1; exact Order.rfl⟩

theorem thruClosed (h : O.Sound) (i : I) : Pair (O.thru i) (O.thru i) := by
  rw [O.pastStep]
  exact h.extend ⟨fun x => x,Part.relative (h.birth i)⟩ (fun x => x)
    ⟨O.leaf _,fun j d x r => O.generator (O.prior d) r⟩

end Operations
end
end HorizontalSuffix
#print axioms HorizontalSuffix.Operations.covering
#print axioms HorizontalSuffix.Operations.cutPair
