import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.ExtensionalTrees

/-! A forcing name is a set of condition and name pairs.
The unconditional guard stands for the adjoined top condition.
Support and evaluation are defined recursively on the whole tree. -/
namespace SymmetricTree
open DiagramSelection
noncomputable section
open Tree
namespace Name
variable {C G D : Type 1} [Group G] [Action G C]

def enabled (on : C → Prop) : Option C → Prop
  | .none => True
  | .some c => on c

def val (on : C → Prop) : Name C → Pure
  | node ι a x => node {i : ι // enabled on (a i)} (fun _ => PUnit.unit)
    (fun i => val on (x i.val))

variable {x y : Name C} {ι : Type 1} {on : C → Prop}

theorem val_respects (h : x ≈ₜ y) : val on x ≈ₜ val on y := by
  induction x generalizing y with
  | node ι a u ih =>
    cases y with
    | node α b v =>
      obtain ⟨k,l⟩ := matching.mp h
      apply matching.mpr
      constructor
      · rintro ⟨i,e⟩
        obtain ⟨j,r,g⟩ := k i
        exact ⟨⟨j,r ▸ e⟩,rfl,ih i g⟩
      rintro ⟨j,e⟩
      obtain ⟨i,r,g⟩ := l j
      exact ⟨⟨i,r.symm ▸ e⟩,rfl,ih i g⟩

def all (x : ι → Name C) : Name C := node ι (fun _ => none) x

theorem val_all {x : ι → Name C} {v : ι → Pure} (e : ∀ i, val on (x i) ≈ₜ v i) :
    val on (all x) ≈ₜ node ι (fun _ => PUnit.unit) v :=
  matching.mpr ⟨fun i => ⟨i.val,rfl,e i.val⟩,fun i => ⟨⟨i,trivial⟩,rfl,e i⟩⟩

theorem val_both : val on (both none x y) ≈ₜ both PUnit.unit (val on x) (val on y) := by
  apply val_all
  intro i
  cases i <;> exact Eqv.refl _

theorem val_pair : val on (pair none x y) ≈ₜ pair PUnit.unit (val on x) (val on y) :=
  val_both.trans (both_match val_both val_both)

def constant (u : Pure) : Name C := u.map (fun _ => none)

theorem val_constant (u : Pure) : val on (constant u) ≈ₜ u := by
  induction u with
  | node ι a x ih =>
    have e : a = fun _ => PUnit.unit := funext fun _ => rfl
    rw [e]
    exact val_all ih

def move (g : G) (x : Name C) := x.map (Option.map (g • ·))

variable (Fix : D → G → Prop)
def Supported (x : Name C) :=
  ∃ s : List D, ∀ g, (∀ r ∈ s, Fix r g) → move g x ≈ₜ x

def HS (Fix : D → G → Prop) : Name C → Prop
  | node ι a x => Supported Fix (node ι a x) ∧ ∀ i, HS Fix (x i)

theorem supported (h : HS Fix x) : Supported Fix x := by
  cases x
  exact h.1

theorem move_constant (g : G) (u : Pure) : move g (constant (C:=C) u) ≈ₜ constant u := by
  induction u with
  | node ι a x ih => exact same ih

theorem HS_constant (u : Pure) : HS Fix (constant (C:=C) u) := by
  induction u with
  | node ι a x ih =>
    exact ⟨⟨[],fun g _ => move_constant g (node ι a x)⟩,ih⟩

theorem move_pair (g : G) (x y : Name C) :
    move g (pair none x y) = pair none (move g x) (move g y) :=
  map_pair _ _ _ _

theorem HS_both (u : HS Fix x) (v : HS Fix y) : HS Fix (both none x y) := by
  obtain ⟨s,h⟩ := supported Fix u
  obtain ⟨t,k⟩ := supported Fix v
  constructor
  · refine ⟨s++t,?_⟩
    intro g a
    change move g (both none x y) ≈ₜ both none x y
    unfold move
    rw [map_both]
    exact both_match (h g (fun i z => a i (List.mem_append.mpr (.inl z))))
      (k g (fun i z => a i (List.mem_append.mpr (.inr z))))
  intro i
  cases i
  · exact u
  exact v

theorem HS_pair (u : HS Fix x) (v : HS Fix y) : HS Fix (pair none x y) :=
  HS_both Fix (HS_both Fix u u) (HS_both Fix u v)

end Name
end
end SymmetricTree

#print axioms SymmetricTree.Name.val_respects
#print axioms SymmetricTree.Name.HS_constant
#print axioms SymmetricTree.Name.HS_pair
