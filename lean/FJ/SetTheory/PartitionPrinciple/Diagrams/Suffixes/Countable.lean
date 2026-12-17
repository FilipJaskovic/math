import FJ.SetTheory.PartitionPrinciple.Diagrams.Suffixes.Suffixes

/-! Countability in the choice ground. Use partial lists so that the
empty set and empty generating families need no padding element. -/
namespace HorizontalSuffix
open LiftedProbe HorizontalProbe HorizontalWords
open Order (trans)
open Monoid (assoc oneMul mulOne cancel leIff)
noncomputable section

variable {T U V : Type 1} [Monoid T] [Monoid U] [Monoid V]

universe u v

def Thin {X : Type u} (s : X → Prop) :=
  ∃ a : Nat → Option X, ∀ x, s x → ∃ n, a n = some x

namespace Thin
variable {X : Type u} {Y : Type v} {s t : X → Prop} {f : X → Y → Prop}

private def code (m n : Nat) := (m+n)*(m+n)+m

private theorem bound {m n i j : Nat} (e : code m n = code i j) : m+n ≤ i+j := by
  apply Classical.byContradiction
  intro h
  have b : i+j+1 ≤ m+n := by omega
  have t := Nat.mul_le_mul b b
  unfold code at e
  rw [Nat.mul_succ,Nat.succ_mul] at t
  omega

private theorem split (r : Nat → Nat → Option X) :
    ∃ a : Nat → Option X, ∀ i j, a (code i j) = r i j := by
  classical
  let u (k : Nat) : Prop := ∃ y : Nat × Nat, k = code y.1 y.2
  let v (k : Nat) (h : u k) := Classical.choose h
  refine ⟨fun k => if h : u k then r (v k h).1 (v k h).2 else none,?_⟩
  intro i j
  have p : u (code i j) := ⟨(i,j),rfl⟩
  dsimp only
  rw [dif_pos p]
  let a := v (code i j) p
  have e : code i j = code a.1 a.2 := Classical.choose_spec p
  have b := Nat.le_antisymm (bound e) (bound e.symm)
  unfold code at e
  rw [b] at e
  have h : i = a.1 := Nat.add_left_cancel e
  have k : j = a.2 := by omega
  exact (congrArg (fun z => r z a.2) h.symm).trans (congrArg (r i) k.symm)

theorem single (x : X) : Thin (fun y => y = x) :=
  ⟨fun _ => some x,by rintro _ rfl; exact ⟨0,rfl⟩⟩

theorem nat : Thin (fun _ : Nat => True) := ⟨some,fun n _ => ⟨n,rfl⟩⟩

theorem shrink (a : Thin s) (h : ∀ x, t x → s x) : Thin t := by
  obtain ⟨l,p⟩ := a
  exact ⟨l,fun x k => p x (h x k)⟩

theorem union (a : Thin s) (b : Thin t) : Thin (fun x => s x ∨ t x) := by
  obtain ⟨u,p⟩ := a
  obtain ⟨v,q⟩ := b
  obtain ⟨r,c⟩ := split (fun i => if i = 0 then u else v)
  refine ⟨r,?_⟩
  rintro x (h|h)
  · obtain ⟨j,e⟩ := p x h
    exact ⟨code 0 j,(c 0 j).trans e⟩
  obtain ⟨j,e⟩ := q x h
  exact ⟨code 1 j,(c 1 j).trans e⟩

theorem fibers (a : Thin s) (b : ∀ x, s x → Thin (f x)) :
    Thin (fun y => ∃ x, s x ∧ f x y) := by
  classical
  obtain ⟨u,p⟩ := a
  let g : Nat → Nat → Option Y := fun i =>
    match u i with
    | none => fun _ => none
    | some x => if h : s x then Classical.choose (b x h) else fun _ => none
  obtain ⟨r,c⟩ := split g
  refine ⟨r,?_⟩
  rintro y ⟨x,h,k⟩
  obtain ⟨i,e⟩ := p x h
  obtain ⟨j,t⟩ := Classical.choose_spec (b x h) y k
  refine ⟨code i j,(c _ _).trans ?_⟩
  unfold g
  rw [e]
  exact (congrFun (dif_pos h) j).trans t


theorem seq {l : Nat → X → Prop} (t : ∀ i, Thin (l i)) : Thin (fun x => ∃ i, l i x) := by
  exact (nat.fibers (f:=l) (fun i _ => t i)).shrink (fun _ ⟨i,h⟩ => ⟨i,trivial,h⟩)

theorem image (a : Thin s) (g : X → Y) : Thin (fun y => ∃ x, s x ∧ y = g x) :=
  a.fibers (fun x _ => single (g x))

theorem total {x : X} (a : Thin s) : ∃ u : Nat → X, ∀ y, s y → ∃ i, y = u i := by
  obtain ⟨u,p⟩ := a
  refine ⟨fun i => (u i).getD x,?_⟩
  intro y h
  obtain ⟨i,e⟩ := p y h
  exact ⟨i,by dsimp only; rw [e]; rfl⟩

end Thin

namespace Closure
variable {X : Type 1} (op : (X → Prop) → X → Prop) (s : X → Prop)

def stage : Nat → X → Prop
  | 0 => s
  | n+1 => fun x => stage n x ∨ op (stage n) x

def union (x : X) := ∃ n, stage op s n x

theorem start {x} (h : s x) : union op s x := ⟨0,h⟩

theorem later {m n} (a : m ≤ n) {x} (b : stage op s m x) : stage op s n x := by
  induction a with
  | refl => exact b
  | step _ k => exact Or.inl k

theorem thin (a : Thin s) (h : ∀ t, Thin t → Thin (op t)) : Thin (union op s) := by
  apply Thin.seq
  intro n
  induction n with
  | zero => exact a
  | succ n h' => exact h'.union (h _ h')

/-- Iterating the dependency lists from countably many seeds. -/
theorem select (d : X → X → Prop) (a : Thin s) (b : ∀ i, Thin (d i)) :
    ∃ J : X → Prop, Thin J ∧ (∀ i, s i → J i) ∧ ∀ i j, J i → d i j → J j := by
  let f := fun (t : X → Prop) j => ∃ i, t i ∧ d i j
  refine ⟨union f s,thin f s a (fun _ t => t.fibers (fun i _ => b i)),fun _ => start f s,?_⟩
  rintro i j ⟨n,p⟩ h
  exact ⟨n+1,Or.inr ⟨i,p,h⟩⟩

end Closure

open Closure

theorem Part.countSpan {s : T → Prop} (h : Thin s) : Thin (span s).mem := by
  let op := fun (t : T → Prop) u => ∃ x, t x ∧ ∃ y, t y ∧ u = x*y
  let base := fun x => x = 1 ∨ s x
  have g : Thin (union op base) := thin _ _ ((Thin.single _).union h)
    (fun _ t => t.fibers (fun x _ => t.image (fun y => x*y)))
  apply g.shrink
  intro x k
  change Words s x at k
  induction k with
  | one => exact start _ _ (Or.inl rfl)
  | letter k => exact start _ _ (Or.inr k)
  | @product x y _ _ a b =>
    obtain ⟨i,m⟩ := a
    obtain ⟨j,n⟩ := b
    exact ⟨max i j+1, Or.inr ⟨x,later _ _ (Nat.le_max_left _ _) m,
      y,later _ _ (Nat.le_max_right _ _) n,rfl⟩⟩

end
end HorizontalSuffix
#print axioms HorizontalSuffix.Closure.select
#print axioms HorizontalSuffix.Part.countSpan
