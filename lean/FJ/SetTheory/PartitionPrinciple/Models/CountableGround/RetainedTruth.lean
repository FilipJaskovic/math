import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.RetainedFormula

/-! Every formula over the resulting world comes from a retained
formula, with its literals recoded simultaneously. -/
namespace CountableGround
open DiagramForcing LocalClasses
open DiagramStage.Construction
open LiftedProbe (Order)
open Closure (Bound)
noncomputable section
variable [DiagramStage.Construction.ArraySize]
universe u v
variable {X : Type u} {Y : Type v} {D I A : Type 1} [Order D]

namespace Event

variable {Z : Type 2}

open SymmetricTree Tree Name
variable {P C ι α : Type 1} [Order P]

namespace Stage
variable {e : State D I} {L : Stage D I P C} {s : ι → Option C} {x : ι → Name C}
  {t : α → Option C} {y : α → Name C} {a b : Name C}
variable {S : Shelf C}
open Shelf
variable {n : Nat}


def present (L : Stage D I P C) {v : Fin n → S.Old} (l : selected e v) :
    Fin n → L.Model S e := fun i => L.showName (S:=S) (e:=e) (a:=(v i).val)
      ⟨(v i).property,l i⟩

theorem presentPush (L : Stage D I P C) {v : Fin n → S.Old} (l : selected e v)
    (u : Used S e a) :
    L.present (l.push (a:=⟨a,u.old⟩) u.active) = push (L.present l) (L.showName u) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ k => simp only [present,push,Fin.cases_succ]

theorem term (h : Calm L S e) (t : Expr (localShelf S e) n) :
    ∃ x : Expr S n, has₁ e x ∧ ∀ v, ∀ l : selected e v,
      ∃ u : Used S e (x.name v).val, L.showName u = t.eval (L.present l) := by
  induction t with
  | lit a =>
    obtain ⟨x,u,d⟩ := L.full h.shape (interpret (L.on e) a)
    exact ⟨.lit ⟨x,u.old⟩,(h.symbols n).lit _ u.active,fun _ _ => ⟨u,d.symm⟩⟩
  | var i =>
    exact ⟨.var i,(h.symbols n).var _,fun v l => ⟨⟨(v i).property,l i⟩,rfl⟩⟩
  | tuple a b t r =>
    obtain ⟨x,k,g⟩ := t
    obtain ⟨y,m,f⟩ := r
    refine ⟨.tuple x y,(h.symbols n).tuple x y k m,?_⟩
    intro v l
    obtain ⟨u,c⟩ := g v l
    obtain ⟨w,d⟩ := f v l
    refine ⟨u.pair w h.shape,?_⟩
    rw [Expr.eval,← c,← d]
    exact L.showPair h.shape u w

theorem formula (h : Calm L S e) (q : Ask (localShelf S e) n) :
    ∃ f : Ask S n, has₁ e f ∧ ∀ v, ∀ l : selected e v,
      (L.finds e (f.force L.basis v) ↔ q.holds (L.present l)) := by
  induction q with
  | mem a b =>
    obtain ⟨x,k,g⟩ := term h a
    obtain ⟨y,m,f⟩ := term h b
    refine ⟨.mem x y,(h.symbols _).mem _ _ k m,?_⟩
    intro v l
    obtain ⟨u,c⟩ := g v l
    obtain ⟨w,d⟩ := f v l
    rw [Ask.holds,← c,← d,showMem]
    exact h.mem _ _ u.active w.active
  | eq a b =>
    obtain ⟨x,k,g⟩ := term h a
    obtain ⟨y,m,f⟩ := term h b
    refine ⟨.eq x y,(h.symbols _).eq _ _ k m,?_⟩
    intro v l
    obtain ⟨u,c⟩ := g v l
    obtain ⟨w,d⟩ := f v l
    rw [Ask.holds,← c,← d,showSame]
    exact h.eq _ _ u.active w.active
  | both a b t r =>
    obtain ⟨x,k,g⟩ := t
    obtain ⟨y,m,f⟩ := r
    refine ⟨.both x y,(h.symbols _).both _ _ k m,?_⟩
    intro v l
    rw [Ask.holds,← g v l,← f v l]
    constructor
    · rintro ⟨p,t,c,d⟩
      exact ⟨⟨p,t,c⟩,⟨p,t,d⟩⟩
    rintro ⟨⟨p,t,c⟩,⟨q,r,d⟩⟩
    obtain ⟨w,b,i,j⟩ := (L.filter e).common _ _ t r
    exact ⟨w,b,x.up i c,y.up j d⟩
  | neg a t =>
    obtain ⟨f,m,g⟩ := t
    refine ⟨.neg f,(h.symbols _).neg _ m,?_⟩
    intro v l
    rw [Ask.holds,← g v l]
    exact h.neg _ m _ l
  | ex a t =>
    obtain ⟨f,m,g⟩ := t
    refine ⟨.ex f,(h.symbols _).ex _ m,?_⟩
    intro v l
    rw [Ask.holds]
    constructor
    · intro w
      obtain ⟨x,r,k⟩ := h.witness _ m _ l w
      have u : Used S e x.val := ⟨x.property,r⟩
      have z := (g _ (l.push r)).mp k
      rw [L.presentPush l u] at z
      exact ⟨_,z⟩
    rintro ⟨z,k⟩
    obtain ⟨x,u,rfl⟩ := L.full h.shape z
    rw [← L.presentPush l u] at k
    obtain ⟨p,b,d⟩ := (g _ (l.push (a:=⟨x,u.old⟩) u.active)).mpr k
    exact ⟨p,b,⟨x,u.old⟩,d⟩

end Stage
end Event
end
end CountableGround
#print axioms CountableGround.Event.Stage.formula
