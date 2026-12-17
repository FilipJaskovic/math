import ComparatorChallenges.PartitionPrinciple.Material

/-!
The wellordered cardinals in the comparison triples are represented by
sets in the model. The multiplicity of a seed is the greatest number
of disjoint copies indexed by a wellorderable set.
-/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] {Γ : Type u}

class Base (V : Type u) [Language V] : Prop where
  zf : ZF V

structure Expr (ρ : Vars V Γ) (f : Γ → V) : Prop where
  graph : Formula (bind ρ) (fun s => s.2 = f s.1)

abbrev Fn (f : V → V) :=
  ∀ {Γ : Type _} {ρ : Vars V Γ} {x}, Expr ρ x → Expr ρ (fun s => f (x s))

section
variable [Base V]

def nil : V := Classical.choose (Base.zf (V:=V)).empty

def two (x y : V) : V := Classical.choose (Base.zf.pair x y)

def one : V := two (nil : V) nil

def un (a : V) : V := Classical.choose (Base.zf.union a)

def join (a b : V) : V := un (two a b)

variable [Sets V]

def plus (a b : V) : V := join (prod one a) (prod (two one one) b)

def pick (p : V → Prop) : V :=
  open Classical in if h : ∃ x, p x then Classical.choose h else nil

def ev (f x : V) : V := pick (fun y => edge f x y ∧ ∀ z, edge f x z → z = y)

def collect (p : V → Prop) : V := pick (fun a => ∀ z, z ∈ a ↔ p z)

def cut (a : V) (p : V → Prop) := collect fun z => z ∈ a ∧ p z

def image (a : V) (f : V → V) := collect fun z => ∃ x, x ∈ a ∧ z = f x

def total (I : V) (A : V → V) :=
  un (image I (fun i => image (A i) (fun x => pair i x)))

end

variable [Sets V] [Base V]

scoped infix:50 " ≼ " => Material.embeds
scoped infixr:70 " ⊗ " => Material.Sets.prod
scoped infixr:65 " ⊕ₛ " => Material.Cardinals.plus

-- Mutual injection inside the model. The solution proves Cantor–Bernstein in Same.bij.
structure Same (a b : V) : Prop where
  fwd : a ≼ b
  bwd : b ≼ a

scoped infix:50 " ≈ₛ " => Material.Cardinals.Same

def WO (x : V) := ∃ r, OrderOn x r

def Inh (x : V) := ∃ z, z ∈ x

structure Width (X A : V) : Prop where
  wo : WO A
  le : A ≼ X
  bound : ∀ {U}, WO U → U ≼ X → U ≼ A

structure Copies (X B A : V) : Prop where
  wo : WO A
  le : A ⊗ B ≼ X
  bound : ∀ {U}, WO U → U ⊗ B ≼ X → U ≼ A

def seg (A l x : V) : V := cut A (fun y => ¬edge l x y)

def row (X : V) (F : V → V) (i : V) := cut X (fun x => F x = i)

def Projects (B H r : V) :=
  Maps (el B) (el H) r ∧ Onto (el H) r ∧
    ∀ i, i ∈ H → row B (ev r) i ≈ₛ H

def normal (H B a b c : V) := a ⊕ₛ (b ⊗ H) ⊕ₛ (c ⊗ B)

structure Profile (B H X d e f : V) : Prop where
  width : Width X d
  mid : Copies X H e
  top : Copies X B f
  nf : X ≈ₛ normal H B d e f

-- The possible totals for one fixed assignment of cardinalities.
def Realizes (I : V) (F : V → V) (X : V) : Prop :=
  ∃ G : V → V, Fn G ∧ (∀ i, i ∈ I → G i ≈ₛ F i) ∧ total I G ≈ₛ X

def lower (T I : V) (P A : V → V) := total T (fun t => row I P t ⊗ A t)

def capacity (T : V) (D E : V → V) := total T (fun t => D t ⊗ E t)

structure Prescription (H I : V) (F : V → V) (T : V) (P A D E : V → V) : Prop where
  ord : WO T
  label : Fn P
  rep : Fn A
  first : Fn D
  second : Fn E
  valid : ∀ i, i ∈ I → P i ∈ T
  assigned : ∀ i, i ∈ I → F i ≈ₛ A (P i)
  indices : ∀ t, t ∈ T → Copies (row I P t) H (D t)
  summands : ∀ t, t ∈ T → Copies (A t) H (E t)

-- A family of wellorderable sets can be indexed by any set.
def RowOrders (I : V) (F : V → V) (r : V) :=
  indexed I r ∧ ∀ i, i ∈ I → sub (ev r i) (F i ⊗ F i) ∧ OrderOn (F i) (ev r i)

structure MemberChoice (V : Type u) [Language V] [Sets V] [Base V] : Prop where
  orders : ∀ I f : V, indexed I f → (∀ i, i ∈ I → WO (ev f i)) →
    ∃ r, RowOrders I (ev f) r
  choose : ∀ I f : V, indexed I f → (∀ i, i ∈ I → WO (ev f i) ∧ Inh (ev f i)) →
    ∃ c, indexed I c ∧ ∀ i, i ∈ I → ev c i ∈ ev f i
  sum : ∀ I f g X Y : V, indexed I f → indexed I g →
    (∀ i x y, edge f i x → edge g i y → WO x ∧ bijects x y) →
    sumOf I f X → sumOf I g Y → bijects X Y

-- Ordinals, exponentiation and arbitrarily long chains of sums.
def functions (I A : V) := cut (power (I ⊗ A)) (Maps (el I) (el A))

def Omega (o : V) := ∃ N : Nat → V, Function.Injective N ∧
  (∀ x, x ∈ o ↔ ∃ n, x = N n) ∧
  ∀ n z, z ∈ N n ↔ ∃ i, i < n ∧ z = N i

def TransitiveSet (X : V) := ∀ x, x ∈ X → sub x X

structure FirstUncountable (o K : V) : Prop where
  naturals : Omega o
  transitive : TransitiveSet K
  ordinals : ∀ x, x ∈ K → TransitiveSet x
  short : ∀ x, x ∈ K → x ≼ o
  long : ¬K ≼ o
  order : WO K
  bound : ∀ A, WO A → ¬K ≼ A → A ≼ o

structure NextOrdinal (A K : V) : Prop where
  transitive : TransitiveSet K
  ordinals : ∀ x, x ∈ K → TransitiveSet x
  short : ∀ x, x ∈ K → x ≼ A
  long : ¬K ≼ A
  order : WO K
  bound : ∀ T, WO T → ¬K ≼ T → T ≼ A

def Paired (X Y : V) : Prop :=
  ∃ I f g U W, indexed I f ∧ indexed I g ∧
    (∀ i s t, edge f i s → edge g i t → bijects s t) ∧
    sumOf I f U ∧ sumOf I g W ∧ bijects U X ∧ bijects W Y

structure PowerLaws (B H K : V) : Prop where
  order : WO K
  parents : sub H (power K)
  children : sub B (power K)
  scale : ∀ L, WO L → K ≼ L →
    ∃ T, Width (power L) T ∧ functions L H ≈ₛ power L ∧
      functions L B ≈ₛ power L ∧ power L ≈ₛ T ⊗ B
  criterion : ∀ T, Width (power K) T → (power K ≈ₛ B ↔ T ≼ B)

def Chain (I l J H g : V) : Prop :=
  indexed I g ∧
  (∀ i, i ∈ I → indexed J (ev g i) ∧ ∀ j, j ∈ J → bijects (ev (ev g i) j) H) ∧
  ∀ i j X Y, i ∈ I → j ∈ seg I l i → sumOf J (ev g j) X → sumOf J (ev g i) Y →
    X ≼ Y ∧ ¬Y ≼ X

def Below (X Y : V) := ∃ J, WO J ∧ X ≼ J ⊗ Y

def EqualDegree (X Y : V) := Below X Y ∧ Below Y X

end
end Material.Cardinals
