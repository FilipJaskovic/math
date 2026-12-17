import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.WorldSyntax

/-! Every formula used by Material.Sets has a finite description
with parameters from the stock. A free variable is read at position
zero, and a binder pushes a new position in front of it. -/
namespace SymmetricTree
open Tree Name
noncomputable section
variable {C : Type 1}
namespace Shelf
variable {S : Shelf C} {on : C → Prop}

variable {n : Nat}

open Material (Vars Formula Term bind)
variable {Δ : Type 2} {ρ : Vars (S.World on) Δ}

def covers (ρ : Vars (S.World on) Δ) (w : Δ → Fin n → S.World on) :=
  ∀ x, ρ x → ∃ i, ∀ z, x z = w z i

theorem extra {w : Δ → Fin n → S.World on} (k : covers ρ w) :
    covers (bind ρ) (fun z => push (w z.1) z.2) := by
  rintro f (rfl|⟨x,v,rfl⟩)
  · exact ⟨0,fun _ => rfl⟩
  obtain ⟨i,t⟩ := k _ v
  exact ⟨i.succ,fun z => by simp only [push,Fin.cases_succ,t]⟩

theorem expression {x : Δ → S.World on} (k : Term ρ x)
    {w : Δ → Fin n → S.World on} (a : covers ρ w) :
    ∃ e : Expr S n, ∀ z, x z = e.eval (w z) := by
  induction k with
  | param u =>
    induction u using byName with | m y b =>
    exact ⟨.lit ⟨y,b⟩,fun _ => rfl⟩
  | var r =>
    obtain ⟨i,h⟩ := a _ r
    exact ⟨.var i,h⟩
  | pair _ _ e f =>
    obtain ⟨x,t⟩ := e
    obtain ⟨y,l⟩ := f
    exact ⟨.tuple x y,fun z => by simp only [Expr.eval,t z,l z]⟩

open Ask
private theorem implies {α β : Prop} : (α → β) ↔ ¬ (α ∧ ¬ β) :=
  ⟨fun k x => x.2 (k x.1),fun h a => Classical.byContradiction (fun b => h ⟨a,b⟩)⟩

theorem formula {p : Δ → Prop} (k : Formula ρ p)
    {w : Δ → Fin n → S.World on} (a : covers ρ w) :
    ∃ e : Ask S n, ∀ z, p z ↔ e.holds (w z) := by
  induction k generalizing n with
  | mem h j =>
    obtain ⟨x,t⟩ := expression h a
    obtain ⟨y,l⟩ := expression j a
    exact ⟨.mem x y,fun z => by simp only [holds,t z,l z]⟩
  | eq h j =>
    obtain ⟨x,t⟩ := expression h a
    obtain ⟨y,l⟩ := expression j a
    exact ⟨.eq x y,fun z => by simp only [holds,t z,l z]⟩
  | and _ _ h j =>
    obtain ⟨x,t⟩ := h a
    obtain ⟨y,l⟩ := j a
    exact ⟨.both x y,fun z => by simp only [holds,t z,l z]⟩
  | imp _ _ h j =>
    obtain ⟨x,t⟩ := h a
    obtain ⟨y,l⟩ := j a
    exact ⟨.neg (.both x (.neg y)),fun z => by simp only [holds,t z,l z]; exact implies⟩
  | or _ _ h j =>
    obtain ⟨x,t⟩ := h a
    obtain ⟨y,l⟩ := j a
    refine ⟨.neg (.both (.neg x) (.neg y)),fun z => ?_⟩
    simp only [holds,t z,l z]
    exact ⟨fun r k => r.elim k.1 k.2,fun k => Classical.byContradiction fun u =>
      k ⟨fun g => u (.inl g),fun g => u (.inr g)⟩⟩
  | iff _ _ h j =>
    obtain ⟨x,t⟩ := h a
    obtain ⟨y,l⟩ := j a
    refine ⟨.both (.neg (.both x (.neg y))) (.neg (.both y (.neg x))),fun z => ?_⟩
    simp only [t z,l z,holds]
    exact ⟨fun a => ⟨implies.mp a.mp,implies.mp a.mpr⟩,
      fun a => ⟨implies.mpr a.1,implies.mpr a.2⟩⟩
  | neg _ h =>
    obtain ⟨x,t⟩ := h a
    exact ⟨.neg x,fun z => by simp only [holds,t z]⟩
  | ex _ h =>
    obtain ⟨x,t⟩ := h (extra a)
    exact ⟨.ex x,fun z => exists_congr (fun y => t (z,y))⟩
  | all _ h =>
    obtain ⟨x,t⟩ := h (extra a)
    refine ⟨.neg (.ex (.neg x)),fun z => ?_⟩
    rw [holds,holds]
    constructor
    · rintro g ⟨y,u⟩
      exact u ((t (z,y)).mp (g y))
    exact fun g y => (t (z,y)).mpr (Classical.byContradiction (fun b => g ⟨y,b⟩))

theorem unary {q : S.World on → Prop} (h : Formula Material.current q) :
    ∃ e : Ask S 1, ∀ z, q z ↔ e.holds (fun _ => z) :=
  formula h (w:=fun z _ => z) (by rintro _ rfl; exact ⟨0,fun _ => rfl⟩)

end Shelf
end
end SymmetricTree

#print axioms SymmetricTree.Shelf.unary
