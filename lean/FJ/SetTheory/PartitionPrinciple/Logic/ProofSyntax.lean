import FJ.SetTheory.PartitionPrinciple.Models.SeparationStatement

/-! The language has no function symbols, so substitution amounts to
renaming variables, with identifications allowed. A binder always adds
the variable at position zero. -/
namespace ChoiceProofs
namespace Formula

variable {n m : Nat}

def lift (f : Fin n → Fin m) : Fin (n+1) → Fin (m+1) :=
  Fin.cases 0 (fun i => (f i).succ)

def rename : {n m : Nat} → (Fin n → Fin m) → Formula n → Formula m
  | _,_,f,.mem i j => .mem (f i) (f j)
  | _,_,f,.eq i j => .eq (f i) (f j)
  | _,_,f,.and p q => .and (rename f p) (rename f q)
  | _,_,f,.neg p => .neg (rename f p)
  | _,_,f,.ex p => .ex (rename (lift f) p)

def atVar (p : Formula (n+1)) (i : Fin n) : Formula n :=
  rename (Fin.cases i id) p

def weaken (p : Formula n) : Formula (n+1) := rename Fin.succ p

def imp (p q : Formula n) := (p.and q.neg).neg
def iff (p q : Formula n) := (p.imp q).and (q.imp p)
def or (p q : Formula n) := (p.neg.and q.neg).neg
def all (p : Formula (n+1)) := p.neg.ex.neg

def close : {n : Nat} → Formula n → Formula 0
  | 0,p => p
  | _+1,p => close p.all

end Formula

namespace Logic
open Formula
variable {n m : Nat} {E : Relation} {v : Fin n → Nat}

abbrev Sentence := Formula 0

def trueIn (E : Relation) (p : Sentence) := holds E p Fin.elim0

theorem extended (v : Fin n → Nat) (x : Nat) (i : Fin n) :
    extend v x i.succ = v i := by simp [extend]

theorem first (v : Fin n → Nat) (x : Nat) : extend v x 0 = x := rfl

theorem holds_rename (p : Formula n) (f : Fin n → Fin m) (u : Fin m → Nat) :
    holds E (rename f p) u ↔ holds E p (u ∘ f) := by
  induction p generalizing m with
  | mem => rfl
  | eq => rfl
  | and p q a b => exact and_congr (a f u) (b f u)
  | neg p a => exact not_congr (a f u)
  | ex p a =>
    have h (x : Nat) : extend u x ∘ lift f = extend (u ∘ f) x := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => simp only [Function.comp_apply,lift,Fin.cases_succ,extended]
    simp only [rename,holds,a,h]

theorem holds_atVar (p : Formula (n+1)) (i : Fin n) :
    holds E (p.atVar i) v ↔ holds E p (extend v (v i)) := by
  have h : v ∘ (Fin.cases i id : Fin (n+1) → Fin n) = extend v (v i) := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ k => simp only [Function.comp_apply,Fin.cases_succ,id_eq,extended]
  rw [atVar,holds_rename,h]

theorem holds_weaken (p : Formula n) (x : Nat) :
    holds E p.weaken (extend v x) ↔ holds E p v := by
  rw [weaken,holds_rename]
  exact iff_of_eq (congrArg (holds E p) (funext (extended v x)))

theorem holds_imp (p q : Formula n) :
    holds E (p.imp q) v ↔ (holds E p v → holds E q v) := by
  simp only [imp,holds]
  exact ⟨fun h a => Classical.byContradiction fun b => h ⟨a,b⟩,
    fun h k => k.2 (h k.1)⟩

theorem holds_iff (p q : Formula n) :
    holds E (p.iff q) v ↔ (holds E p v ↔ holds E q v) := by
  simp only [Formula.iff,holds,holds_imp]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩

theorem holds_or (p q : Formula n) :
    holds E (p.or q) v ↔ (holds E p v ∨ holds E q v) := by
  simp only [Formula.or,holds]
  exact ⟨fun h => Classical.or_iff_not_imp_left.mpr (fun a =>
    Classical.byContradiction fun b => h ⟨a,b⟩),
    fun h k => h.elim k.1 k.2⟩

theorem holds_all (p : Formula (n+1)) :
    holds E p.all v ↔ ∀ x, holds E p (extend v x) := by
  simp only [Formula.all,holds]
  exact ⟨fun h x => Classical.byContradiction fun k => h ⟨x,k⟩,
    fun h ⟨x,k⟩ => k (h x)⟩

theorem holds_close (p : Formula n) :
    trueIn E p.close ↔ ∀ w, holds E p w := by
  induction n with
  | zero =>
    exact ⟨fun h w => (show (Fin.elim0 : Fin 0 → Nat) = w from
      funext (fun j => Fin.elim0 j)) ▸ (show holds E p Fin.elim0 from h),
      fun h => h _⟩
  | succ n ih =>
    rw [close,ih]
    constructor
    · intro h w
      have a : extend (w ∘ Fin.succ) (w 0) = w := by
        funext j
        cases j using Fin.cases with
        | zero => rfl
        | succ i => exact extended ..
      exact a ▸ (holds_all _).mp (h _) (w 0)
    exact fun h _ => (holds_all _).mpr fun _ => h _

end Logic
end ChoiceProofs

