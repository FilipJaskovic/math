import Std

/-!
A membership structure for the semantic version of Theorems A and B.
The term and formula predicates specify the scope of Separation,
Collection and Replacement. All maps between sets are internal graphs.
-/
namespace Material
universe u
variable {V : Type u}

class Language (V : Type u) extends Membership V V where
  pair : V → V → V
  pair_eq : ∀ {x y a b : V}, pair x y = pair a b → x = a ∧ y = b

open Language
variable [Language V] {Γ : Type u}

abbrev Vars (V Γ : Type u) := (Γ → V) → Prop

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

def sub (a b : V) := ∀ x, x ∈ a → x ∈ b

class Sets (V : Type u) [Language V] where
  ext : ∀ {x y : V}, (∀ z, z ∈ x ↔ z ∈ y) → x = y
  prod : V → V → V
  prod_mem : ∀ {z x y : V}, z ∈ prod x y ↔ ∃ a b, a ∈ x ∧ b ∈ y ∧ z = pair a b
  power : V → V
  power_mem : ∀ {t x : V}, t ∈ power x ↔ sub t x
  separate : ∀ {p : V → Prop}, Formula current p →
    ∀ x : V, ∃ y : V, ∀ z, z ∈ y ↔ z ∈ x ∧ p z

open Sets
variable [Sets V]

def edge (r a b : V) : Prop := pair a b ∈ r

abbrev Defined₂ (p : V → V → Prop) :=
  ∀ {Γ : Type _} {ρ : Vars V Γ} {x y}, Term ρ x → Term ρ y →
      Formula ρ (fun z => p (x z) (y z))

def el (x : V) := fun y : V => y ∈ x

def single (r : V) := ∀ a b c, edge r a b → edge r a c → b = c

def distinct (r : V) := ∀ a b c, edge r a c → edge r b c → a = b

structure Maps (p q : V → Prop) (r : V) : Prop where
  defined : ∀ x, p x ↔ ∃ y, edge r x y
  within : ∀ x y, edge r x y → q y
  unique : single r

structure Injection (p q : V → Prop) (r : V) : Prop extends Maps p q r where
  separates : distinct r

def Onto (q : V → Prop) (r : V) := ∀ y, q y → ∃ x, edge r x y

def embeds (a b : V) := ∃ r, sub r (prod a b) ∧ Injection (el a) (el b) r

def bijects (a b : V) := ∃ r, sub r (prod a b) ∧ Injection (el a) (el b) r ∧ Onto (el b) r

def surjects (a b : V) := ∃ r, sub r (prod a b) ∧ Maps (el a) (el b) r ∧ Onto (el b) r

def PP (V : Type u) [Language V] [Sets V] := ∀ a b : V, surjects a b → embeds b a

-- The order relation here is reflexive. Least elements range over
-- subsets in the structure.
structure OrderOn (a l : V) : Prop where
  antisymm : ∀ x y, x ∈ a → y ∈ a → edge l x y → edge l y x → x = y
  least : ∀ x, sub x a → (∃ y, y ∈ x) → ∃ y, y ∈ x ∧ ∀ z, z ∈ x → edge l y z

def Selects (a b : V) :=
  ∀ P : V → V → Prop, Defined₂ P →
    (∀ x, x ∈ a → ∃ y, y ∈ b ∧ P x y) →
    ∃ r, Maps (el a) (el b) r ∧ ∀ x y, edge r x y → P x y

def ChoiceWO (V : Type u) [Language V] :=
  ∀ W l : V, OrderOn W l → ∀ Y : V, Selects W Y

-- Tagged sums and a partition that contradicts the product formula.
def indexed (I f : V) := ∃ b, sub f (prod I b) ∧ Maps (el I) (el b) f

def sumOf (I f X : V) := ∀ z, z ∈ X ↔
  ∃ i t b, i ∈ I ∧ edge f i t ∧ b ∈ t ∧ z = pair i b

def FB (V : Type u) [Language V] [Sets V] :=
  ∀ I f g X Y : V, indexed I f → indexed I g →
    (∀ i t u, edge f i t → edge g i u → bijects t u) →
    sumOf I f X → sumOf I g Y → bijects X Y

def children (r i t : V) := ∀ z, z ∈ t ↔ edge r z i

def BadPartition (B H : V) := bijects (prod H H) H ∧
  (∃ r, sub r (prod B H) ∧ Maps (el B) (el H) r ∧ Onto (el H) r ∧
    ∀ i, i ∈ H → ∃ U, children r i U ∧ bijects U H) ∧
  ¬embeds B (prod H H)

-- The pairing primitive is required to give Kuratowski pairs.
class Pairing (V : Type u) [Language V] where
  two : V → V → V
  mem : ∀ {x y t}, t ∈ two x y ↔ t = x ∨ t = y
  eq : ∀ x y, pair x y = two (two x x) (two x y)
  merge : ∀ x y : V, ∃ w, sub x w ∧ sub y w

def Separates (V : Type u) [Language V] :=
  ∀ {p : V → Prop}, Formula current p →
    ∀ x : V, ∃ y : V, ∀ z, z ∈ y ↔ z ∈ x ∧ p z

def Powers (V : Type u) [Language V] :=
  ∀ x : V, ∃ y : V, ∀ z, z ∈ y ↔ sub z x

def Binary (p : V → V → Prop) := Formula (bind current) (fun z => p z.1 z.2)

def Collects (V : Type u) [Language V] :=
  ∀ {p : V → V → Prop}, Binary p → ∀ a : V, ∃ b : V,
    ∀ u, u ∈ a → (∃ v, p u v) → ∃ v, v ∈ b ∧ p u v

def Replaces (V : Type u) [Language V] :=
  ∀ {p : V → V → Prop}, Binary p → ∀ x : V,
    (∀ z, z ∈ x → ∀ v w, p z v → p z w → v = w) →
    ∃ y : V, ∀ w, w ∈ y ↔ ∃ z, z ∈ x ∧ p z w

def Unions (V : Type u) [Language V] :=
  ∀ x : V, ∃ y : V, ∀ z, z ∈ y ↔ ∃ a, a ∈ x ∧ z ∈ a

def Foundation (V : Type u) [Language V] :=
  ∀ x : V, (∃ z, z ∈ x) → ∃ z, z ∈ x ∧ ∀ w, w ∈ z → w ∉ x

def Infinity (V : Type u) [Language V] := ∃ x : V,
  (∃ e, e ∈ x ∧ ∀ z, z ∉ e) ∧
    ∀ a, a ∈ x → ∃ b, b ∈ x ∧ ∀ z, z ∈ b ↔ z ∈ a ∨ z = a

structure ZF (V : Type u) [Language V] : Prop where
  ext : ∀ {a b : V}, (∀ z, z ∈ a ↔ z ∈ b) → a = b
  empty : ∃ e : V, ∀ x, x ∉ e
  pair : ∀ x y : V, ∃ w : V, ∀ z, z ∈ w ↔ z = x ∨ z = y
  union : Unions V
  power : Powers V
  infinity : Infinity V
  foundation : Foundation V
  separation : Separates V
  collection : Collects V
  replacement : Replaces V

end Material
