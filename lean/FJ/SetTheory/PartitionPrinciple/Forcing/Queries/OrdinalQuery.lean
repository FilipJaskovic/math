import FJ.SetTheory.PartitionPrinciple.Forcing.Queries.QueryRules

/-! The set of occupied codes need not be in the ground.
Its enumeration, including the default on an exhausted set, can
be read from queries for occupation by a recursion in the ground. -/

namespace DiagramForcing
open LiftedProbe (Order)
open DiagramSelection LocalClasses
noncomputable section
variable {I κ : Type 1}
variable {Ω A B : Type 1} {σ : Ω → I → κ → Bool}


namespace Query
variable {M : Type 1}
structure Orders (M : Type 1) where
  before : M → M → Prop
  wf : WellFounded before
  priority : M → M → Prop

namespace Orders
variable (o : Orders M) (s : M → Query I κ) (i : M)
  (prev : ∀ j, o.before j i → M → Query I κ)

def free (x : M) := (s x).both (all {j // o.before j i}
  (fun j => (prev j.val j.property x).neg))

def best (x : M) := (o.free s i prev x).both (all M
  (fun y => (o.free s i prev y).neg.either (.fact (o.priority x y))))

def step (x : M) := (o.best s i prev x).either
  ((Query.fact (I:=I) (κ:=κ) (x = i)).both
    (all M (fun y => (o.free s i prev y).neg)))

def atCode := o.wf.fix (C:=fun _ => M → Query I κ) (o.step s) i

theorem unfolds : o.atCode s i = o.step s i (fun j _ => o.atCode s j) :=
  WellFounded.fix_eq ..

end Orders
end Query

namespace Rule
variable {M : Type 1} (r : Initial M) (o : Assemble.WellOrdered M)
def orders : Query.Orders M := ⟨r.lt,r.wf,o.le⟩

variable {V : Ω → M → Prop} (v : ∀ x, Rule σ (fun u => V u x))

theorem free (u : Ω) (i : M) (ih : ∀ j, r.lt j i → ∀ x,
    ((orders r o).atCode (fun z => (v z).tree) j x).holds (σ u) ↔ r.enumerate (V u) j = x)
    (x : M) :
    ((orders r o).free (fun z => (v z).tree) i
      (fun j _ => (orders r o).atCode (fun z => (v z).tree) j) x).holds (σ u) ↔
    r.free (V u) i (fun j _ => r.enumerate (V u) j) x := by
  unfold Query.Orders.free
  rw [Query.holds_both, Query.holds_all, (v x).correct]
  apply and_congr Iff.rfl
  constructor
  · intro h j l a
    exact h ⟨j,l⟩ ((ih j l x).mpr a)
  intro h j e
  exact h j.val j.property ((ih _ j.property _).mp e)


open Classical in
theorem leastOrDefault (use : r.pick = o.take) (i : M) (g : M → Prop)
    (x : M) :
    ((g x ∧ ∀ y, ¬g y ∨ o.le x y) ∨ (x = i ∧ ∀ y, ¬g y)) ↔
      (if h : ∃ z, g z then (r.pick g h).val else i) = x := by
  rw [use]
  split
  · rename_i l
    constructor
    · rintro (⟨m,t⟩|⟨_,t⟩)
      · exact o.antisymm (o.first g l _ m)
          ((t _).resolve_left (fun k => k (o.take g l).property))
      obtain ⟨y,h⟩ := l
      exact (t y h).elim
    intro h
    subst x
    exact .inl ⟨(o.take g l).property,fun y =>
      (Classical.em (g y)).elim (fun t => .inr (o.first g l y t)) (fun t => .inl t)⟩
  rename_i bad
  exact ⟨fun z => z.elim (fun h => (bad ⟨x,h.1⟩).elim) (fun e => e.1.symm),
    fun y => .inr ⟨y.symm,fun z h => bad ⟨z,h⟩⟩⟩

theorem enum_correct (use : r.pick = o.take) (u : Ω) (i : M) :
    ∀ x, ((orders r o).atCode (fun z => (v z).tree) i x).holds (σ u) ↔
      r.enumerate (V u) i = x := by
  induction i using r.wf.induction with
  | h i ih =>
    intro x
    have e : r.enumerate (V u) i = r.step (V u) i (fun j _ => r.enumerate (V u) j) :=
      WellFounded.fix_eq ..
    rw [Query.Orders.unfolds,e]
    unfold Query.Orders.step Query.Orders.best Initial.step
    rw [Query.holds_either, Query.holds_both, Query.holds_all,
      Query.holds_both, Query.holds_all]
    refine Iff.trans ?_ (leastOrDefault r o use _ _ _)
    have t := free r o v u i ih
    exact or_congr
      (and_congr (t x) (forall_congr' fun y => Query.holds_either.trans
        (or_congr (not_congr (t y)) Iff.rfl)))
      (and_congr Iff.rfl (forall_congr' fun y => not_congr (t y)))

def lookup (use : r.pick = o.take) (i x : M) :
    Rule σ (fun u => r.slots.next (V u) i = x) :=
  ⟨(orders r o).atCode (fun z => (v z).tree) i x,fun u => enum_correct r o v use u i x⟩

end Rule
end
end DiagramForcing

open DiagramForcing.Rule
#print axioms lookup
