import Init

/-! Internal set operations. Formulas for Separation have a finite
derivation from equality, membership, ordered pairs, parameters and
first-order connectives. All quantifiers range over the given V.
An ambient predicate on V does not by itself give a set of the model. -/

namespace Material
universe u
variable {V : Type u}

class Language (V : Type u) extends Membership V V where
  pair : V → V → V
  pair_eq : ∀ {x y a b : V}, pair x y = pair a b → x = a ∧ y = b

open Language
variable [Language V]

abbrev Vars (V Γ : Type u) := (Γ → V) → Prop
variable {Γ : Type u} {ρ : Vars V Γ}

def current : Vars V V := fun f => f = id

def bind (ρ : Vars V Γ) : Vars V (Γ × V) :=
  fun f => f = Prod.snd ∨ ∃ g, ρ g ∧ f = fun x => g x.1

inductive Term (ρ : Vars V Γ) : (Γ → V) → Prop
  | param (x : V) : Term ρ (fun _ => x)
  | var {f} : ρ f → Term ρ f
  | pair {x y} : Term ρ x → Term ρ y → Term ρ (fun z => Language.pair (x z) (y z))

inductive Formula : {Γ : Type u} → Vars V Γ → (Γ → Prop) → Prop
  | mem {Γ : Type u} {ρ : Vars V Γ} {x y : Γ → V} :
      Term ρ x → Term ρ y → Formula ρ (fun z => x z ∈ y z)
  | eq {Γ : Type u} {ρ : Vars V Γ} {x y : Γ → V} :
      Term ρ x → Term ρ y → Formula ρ (fun z => x z = y z)
  | and {Γ : Type u} {ρ : Vars V Γ} {p q : Γ → Prop} :
      Formula ρ p → Formula ρ q → Formula ρ (fun z => p z ∧ q z)
  | imp {Γ : Type u} {ρ : Vars V Γ} {p q : Γ → Prop} :
      Formula ρ p → Formula ρ q → Formula ρ (fun z => p z → q z)
  | or {Γ : Type u} {ρ : Vars V Γ} {p q : Γ → Prop} :
      Formula ρ p → Formula ρ q → Formula ρ (fun z => p z ∨ q z)
  | iff {Γ : Type u} {ρ : Vars V Γ} {p q : Γ → Prop} :
      Formula ρ p → Formula ρ q → Formula ρ (fun z => p z ↔ q z)
  | neg {Γ : Type u} {ρ : Vars V Γ} {p : Γ → Prop} :
      Formula ρ p → Formula ρ (fun z => ¬p z)
  | all {Γ : Type u} {ρ : Vars V Γ} {p : Γ → V → Prop} :
      Formula (bind ρ) (fun z => p z.1 z.2) → Formula ρ (fun z => ∀ x, p z x)
  | ex {Γ : Type u} {ρ : Vars V Γ} {p : Γ → V → Prop} :
      Formula (bind ρ) (fun z => p z.1 z.2) → Formula ρ (fun z => ∃ x, p z x)

namespace Term
theorem start : Term (current (V:=V)) (fun x => x) := .var rfl
theorem last : Term (bind ρ) (fun x => x.2) := .var (.inl rfl)
theorem prev {f : Γ → V} (a : Term ρ f) : Term (bind ρ) (fun x => f x.1) := by
  induction a with
  | param x => exact .param x
  | var h => exact .var (.inr ⟨_,h,rfl⟩)
  | pair _ _ x y => exact .pair x y

end Term

def sub (a b : V) := ∀ x, x ∈ a → x ∈ b

class Sets (V : Type u) [Language V] where
  ext : ∀ {x y : V}, (∀ z, z ∈ x ↔ z ∈ y) → x = y
  prod : V → V → V
  prod_mem : ∀ {z x y : V}, z ∈ prod x y ↔ ∃ a b, a ∈ x ∧ b ∈ y ∧ z = pair a b
  power : V → V
  power_mem : ∀ {t x : V}, t ∈ power x ↔ sub t x
  separate : ∀ {p : V → Prop}, Formula current p →
    ∀ x : V, ∃ y : V, ∀ z, z ∈ y ↔ z ∈ x ∧ p z

def edge (r a b : V) : Prop := pair a b ∈ r

theorem Formula.edge {f x y : Γ → V} (a : Term ρ f) (b : Term ρ x) (c : Term ρ y) :
    Formula ρ (fun z => Material.edge (f z) (x z) (y z)) :=
  .mem (.pair b c) a

abbrev Defined (p : V → Prop) :=
  ∀ {Γ : Type _} {ρ : Vars V Γ} {x}, Term ρ x → Formula ρ (fun z => p (x z))

abbrev Defined₂ (p : V → V → Prop) :=
  ∀ {Γ : Type _} {ρ : Vars V Γ} {x y}, Term ρ x → Term ρ y →
      Formula ρ (fun z => p (x z) (y z))

open Sets
variable [Sets V]

theorem product {x y a b : V} : pair x y ∈ prod a b ↔ x ∈ a ∧ y ∈ b := by
  rw [prod_mem]
  constructor
  · rintro ⟨u,v,h,k,e⟩
    obtain ⟨rfl,rfl⟩ := pair_eq e
    exact ⟨h,k⟩
  exact fun ⟨h,k⟩ => ⟨x,y,h,k,rfl⟩

theorem formSet {p : V → Prop} (a : V) (h : Defined p) :
    ∃ x : V, ∀ z, z ∈ x ↔ z ∈ a ∧ p z :=
  separate (h Term.start) a

def Table (a b r : V) (p : V → V → Prop) :=
  sub r (prod a b) ∧ ∀ x y, edge r x y ↔ x ∈ a ∧ y ∈ b ∧ p x y

theorem formTable {p : V → V → Prop} (a b : V) (h : Defined₂ p) :
    ∃ r : V, Table a b r p := by
  let P (z : V) := ∃ x y, z = pair x y ∧ p x y
  have d : Formula current P :=
    .ex (.ex (.and (.eq Term.start.prev.prev (.pair Term.last.prev .last))
      (h Term.last.prev .last)))
  obtain ⟨r,t⟩ := separate d (prod a b)
  refine ⟨r,fun z e => ((t z).mp e).1,?_⟩
  intro x y
  rw [edge,t,product]
  constructor
  · rintro ⟨⟨i,j⟩,l,m,e,v⟩
    obtain ⟨rfl,rfl⟩ := pair_eq e
    exact ⟨i,j,v⟩
  exact fun ⟨i,j,v⟩ => ⟨⟨i,j⟩,x,y,rfl,v⟩

end Material
#print axioms Material.formTable
