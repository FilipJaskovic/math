import FJ.SetTheory.PartitionPrinciple.Models.ModelTagBound
import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.WorldZF

/-! Definable operations on the sets of a material model.

Expressions are certified by the first-order formula for their graph.
In particular, a Lean function between two collections of model elements
does not, by itself, count as a map of the model. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] {Γ : Type u} {ρ : Vars V Γ}

/-- The internal set axioms used in this part of the argument. -/
class Base (V : Type u) [Language V] : Prop where
  zf : ZF V

/-- Definability with a specified list of free variables. -/
structure Expr (ρ : Vars V Γ) (f : Γ → V) : Prop where
  graph : Formula (bind ρ) (fun s => s.2 = f s.1)

abbrev Fn (f : V → V) :=
  ∀ {Γ : Type _} {ρ : Vars V Γ} {x}, Expr ρ x → Expr ρ (fun s => f (x s))

abbrev Fn₂ (f : V → V → V) :=
  ∀ {Γ : Type _} {ρ : Vars V Γ} {x y}, Expr ρ x → Expr ρ y →
    Expr ρ (fun s => f (x s) (y s))

abbrev Pred (p : V → Prop) :=
  ∀ {Γ : Type _} {ρ : Vars V Γ} {x}, Expr ρ x → Formula ρ (fun s => p (x s))

abbrev Pred₂ (p : V → V → Prop) :=
  ∀ {Γ : Type _} {ρ : Vars V Γ} {x y}, Expr ρ x → Expr ρ y →
    Formula ρ (fun s => p (x s) (y s))

variable {x y z : Γ → V} {p q : Γ → Prop}

theorem liftForm (d : Formula ρ p) : Formula (bind ρ) (fun s => p s.1) :=
  shiftFormula d (fun g h => .inr ⟨g,h,rfl⟩)

namespace Expr

theorem term (t : Term ρ x) : Expr ρ x := ⟨.eq .last t.prev⟩
theorem const (a : V) : Expr ρ (fun _ => a) := term (.param a)
theorem last : Expr (bind ρ) (fun s => s.2) := term .last

theorem prev (u : Expr ρ x) : Expr (bind ρ) (fun s => x s.1) :=
  ⟨shiftFormula u.graph (shiftBind (f:=Prod.fst) (fun g h => .inr ⟨g,h,rfl⟩))⟩

theorem subst {P : Γ → V → Prop} (a : Expr ρ x)
    (t : Formula (bind ρ) (fun s => P s.1 s.2)) :
    Formula ρ (fun s => P s (x s)) :=
  (Formula.ex (ρ:=ρ) (p:=fun s v => v = x s ∧ P s v) (.and a.graph t)).change fun _ =>
    ⟨fun ⟨_,h,d⟩ => h ▸ d,fun d => ⟨_,rfl,d⟩⟩

theorem eq (a : Expr ρ x) (b : Expr ρ y) :
    Formula ρ (fun s => x s = y s) :=
  a.subst (P:=fun s v => v = y s) b.graph

theorem mem (a : Expr ρ x) (b : Expr ρ y) :
    Formula ρ (fun s => x s ∈ y s) :=
  a.subst (P:=fun s v => v ∈ y s)
    (b.prev.subst (P:=fun s v => s.2 ∈ v) (.mem Term.last.prev .last))

theorem pair (a : Expr ρ x) (b : Expr ρ y) :
    Expr ρ (fun s => Language.pair (x s) (y s)) :=
  ⟨a.prev.subst (P:=fun s v => s.2 = Language.pair v (y s.1))
    (b.prev.prev.subst (P:=fun s v => s.1.2 = Language.pair s.2 v)
      (.eq Term.last.prev.prev (.pair Term.last.prev .last)))⟩

theorem edge (a : Expr ρ x) (b : Expr ρ y) (c : Expr ρ z) :
    Formula ρ (fun s => Material.edge (x s) (y s) (z s)) := (b.pair c).mem a

theorem byMem [Sets V] (c : Formula (bind ρ) (fun s => s.2 ∈ x s.1)) :
    Expr ρ x := by
  have b := shiftFormula c (shiftBind (σ:=bind ρ) (f:=Prod.fst)
    (fun g h => .inr ⟨g,h,rfl⟩))
  exact ⟨(Formula.all (ρ:=bind ρ) (p:=fun s v => v ∈ s.2 ↔ v ∈ x s.1)
    (.iff (.mem .last Term.last.prev) b)).change fun _ =>
    ⟨fun h => Sets.ext h, fun h t => by rw [h]⟩⟩

theorem prod [Sets V] (a : Expr ρ x) (b : Expr ρ y) :
    Expr ρ (fun s => Sets.prod (x s) (y s)) := by
  apply byMem
  apply Formula.change _ (fun _ => prod_mem.symm)
  exact .ex (.ex (.and (last.prev.mem a.prev.prev.prev)
    (.and (last.mem b.prev.prev.prev) (last.prev.prev.eq (last.prev.pair last)))))

theorem sub (a : Expr ρ x) (b : Expr ρ y) :
    Formula ρ (fun s => Material.sub (x s) (y s)) :=
  .all (.imp (last.mem a.prev) (last.mem b.prev))

theorem power [Sets V] (a : Expr ρ x) : Expr ρ (fun s => Sets.power (x s)) :=
  byMem ((last.sub a.prev).change fun _ => power_mem.symm)

end Expr

theorem isDefined {p : V → Prop} (q : Pred p) : Defined p := fun x => q (.term x)
theorem isDefined₂ {p : V → V → Prop} (q : Pred₂ p) : Defined₂ p :=
  fun x y => q (.term x) (.term y)


end
end Material.Cardinals
