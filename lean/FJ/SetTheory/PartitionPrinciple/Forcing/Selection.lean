import Std

/-!
From a countable list of representative symmetries and stabilizers
fixing later diagrams to a covariant choice of a coset. All statements
concern the algebra of ordinary actions. No choice is taken in a symmetric
model, and no forcing relation is defined here.
-/
namespace DiagramForcing
/-- Two indices at the universe level of the diagram alphabets. -/
inductive Two : Type 1 where
  | lo | hi
  deriving DecidableEq
end DiagramForcing

namespace DiagramSelection

class Group (G : Type 1) extends Mul G, Inv G, OfNat G 1 where
  assoc : ∀ a b c : G, a*b*c = a*(b*c)
  left : ∀ g : G, 1*g = g
  right : ∀ g : G, g*1 = g
  left_inv : ∀ g : G, Inv.inv g * g = 1
  right_inv : ∀ g : G, g * Inv.inv g = 1

class Action (G X : Type 1) [Group G] extends SMul G X where
  ident : ∀ x : X, (1 : G) • x = x
  compose : ∀ (a b : G) (x : X), (a*b) • x = a • (b • x)

variable {G Ω I : Type 1} [Group G] [Action G Ω] [Action G I]
open Group Action

theorem cancelAct (g : G) (x : I) : Inv.inv g • (g • x) = x := by
  rw [← compose, left_inv, ident]

theorem undoAct (g : G) (x : I) : g • (Inv.inv g • x) = x := by
  rw [← compose, right_inv, ident]

theorem actInjective (g : G) {x y : I} (h : g • x = g • y) : x = y := by
  simpa only [cancelAct] using congrArg (Inv.inv g • ·) h

theorem shift (a b : G) : a*(Inv.inv a*b) = b := by
  rw [← assoc, right_inv, left]

/-- A cut is a bound on the bits of the Cohen rows that are inspected.
Only countable directedness of the cuts is used here. -/
class Cuts (κ : Type 1) extends LE κ where
  start : κ
  trans : ∀ {a b c : κ}, a ≤ b → b ≤ c → a ≤ c
  bound : ∀ s : Nat → κ, ∃ t, ∀ i, s i ≤ t

variable {κ : Type 1} [Cuts κ]

/-- Abstract input at one component. 'tail' is the union of the
pointwise fixers of its cofinal chain. 'exhaust' lists cosets, possibly
with repetitions. The sites are chosen along that chain. -/
structure Template (G I : Type 1) [Group G] [Action G I] where
  tail : G → Prop
  combined : ∀ k l, tail k → tail l → tail (k*l)
  rep : Nat → G
  exhaust : ∀ g, ∃ m k, tail k ∧ g = rep m * k
  site : Nat → Nat → I
  eventually : ∀ k, tail k → ∀ m, ∃ N, ∀ n ≥ N, k • site m n = site m n
  moves : ∀ m, ¬tail (rep m) → ∀ n, rep m • site m n ≠ site m n

structure Test (G Ω I κ : Type 1) [Group G] [Action G Ω] [Action G I] extends Template G I where
  bit : Ω → I → κ → Bool
  distinct : ∀ F i j, i ≠ j → ∃ ξ, bit F i ξ ≠ bit F j ξ
  covariant : ∀ (g : G) F i ξ, bit (g • F) (g • i) ξ = bit F i ξ

/-- Actual initial segments. At a bounded cut no arbitrary unbounded
row or equivalence class of unbounded rows enters the pattern. -/
def prefixAt (b : κ) (r : κ → Bool) : {ξ // ξ ≤ b} → Bool := fun ξ => r ξ.val

def ev (v w : Nat → κ → Bool) : Prop :=
  ∃ N, ∀ n ≥ N, v n = w n

def evSetoid (κ : Type 1) : Setoid (Nat → κ → Bool) where
  r := ev
  iseqv := by
    constructor
    · exact fun v => ⟨0,fun _ _ => rfl⟩
    · rintro v w ⟨N,h⟩
      exact ⟨N,fun n hn => (h n hn).symm⟩
    · rintro u v w ⟨N,h⟩ ⟨M,j⟩
      exact ⟨max N M,fun n hn =>
        (h n (Nat.le_trans (Nat.le_max_left ..) hn)).trans
          (j n (Nat.le_trans (Nat.le_max_right ..) hn))⟩

abbrev Pattern (κ : Type 1) [Cuts κ] :=
  (b : κ) × (Nat → Quotient (evSetoid {ξ // ξ ≤ b}))

namespace Test

variable (t : Test G Ω I κ)

def pattern (F : Ω) (b : κ) (g : G) : Pattern κ :=
  ⟨b,fun m => Quotient.mk (evSetoid _) fun n => prefixAt b (t.bit F (g • t.site m n))⟩

theorem unchanged (F : Ω) (b : κ) (g k : G) (hk : t.tail k) :
    t.pattern F b (g*k) = t.pattern F b g := by
  apply congrArg (Sigma.mk b)
  funext m
  apply Quotient.sound
  obtain ⟨N,h⟩ := t.eventually k hk m
  refine ⟨N,?_⟩
  intro n hn
  simp only [compose, h n hn]

theorem translate (F : Ω) (b : κ) (a g : G) :
    t.pattern (a • F) b (a*g) = t.pattern F b g := by
  unfold pattern
  simp only [compose, show ∀ i, t.bit (a • F) (a • i) = t.bit F i from
    fun i => funext (t.covariant a F i)]

private noncomputable def lim (s : Nat → κ) := Classical.choose (Cuts.bound s)

private theorem limLe (s : Nat → κ) (n : Nat) : s n ≤ lim s :=
  Classical.choose_spec (Cuts.bound s) n

theorem boundFour (f : Nat → Nat → Nat → Nat → κ) :
    ∃ z, ∀ i j m n, f i j m n ≤ z := by
  let v := fun i j m => lim (f i j m)
  let w := fun i j => lim (v i j)
  let u := fun i => lim (w i)
  exact ⟨lim u,fun i j m n => Cuts.trans (limLe (f i j m) n)
    (Cuts.trans (limLe (v i j) m) (Cuts.trans (limLe (w i) j) (limLe u i)))⟩

private theorem distinguish (F : Ω) : ∃ b : κ, ∀ i j m n,
    prefixAt b (t.bit F (t.rep i • t.site m n)) = prefixAt b (t.bit F (t.rep j • t.site m n)) →
      t.rep i • t.site m n = t.rep j • t.site m n := by
  classical
  have pick : ∀ x y, ∃ ξ, t.bit F x ξ = t.bit F y ξ → x = y := by
    intro x y
    by_cases h : x = y
    · exact ⟨Cuts.start,fun _ => h⟩
    obtain ⟨ξ,ne⟩ := t.distinct F x y h
    exact ⟨ξ, fun e => (ne e).elim⟩
  let f := fun i j m n => Classical.choose
    (pick (t.rep i • t.site m n) (t.rep j • t.site m n))
  obtain ⟨b,hb⟩ := boundFour f
  refine ⟨b,?_⟩
  intro i j m n e
  apply Classical.choose_spec (pick (t.rep i • t.site m n) (t.rep j • t.site m n))
  exact congrFun e ⟨_,hb i j m n⟩

def distinguishes (F : Ω) (b : κ) : Prop := ∀ i j m n,
    prefixAt b (t.bit F (t.rep i • t.site m n)) = prefixAt b (t.bit F (t.rep j • t.site m n)) →
      t.rep i • t.site m n = t.rep j • t.site m n

theorem agreeAt (F : Ω) (b : κ) (hb : t.distinguishes F b) : ∀ g h,
    t.pattern F b g = t.pattern F b h → ∀ m,
      ∃ N, ∀ n ≥ N, g • t.site m n = h • t.site m n := by
  intro g h eq m
  obtain ⟨i,k,hk,rfl⟩ := t.exhaust g
  obtain ⟨j,l,hl,rfl⟩ := t.exhaust h
  rw [t.unchanged F b _ _ hk,t.unchanged F b _ _ hl] at eq
  obtain ⟨N,hN⟩ := Quotient.exact (congrFun (eq_of_heq (Sigma.mk.inj eq).2) m)
  obtain ⟨D,hD⟩ := t.eventually k hk m
  obtain ⟨E,hE⟩ := t.eventually l hl m
  refine ⟨max N (max D E),?_⟩
  intro n hn
  obtain ⟨hnN,hDE⟩ := Nat.max_le.mp hn
  obtain ⟨hnD,hnE⟩ := Nat.max_le.mp hDE
  rw [compose,compose,hD n hnD,hE n hnE]
  exact hb i j m n (hN n hnN)

/-- Equality of all truncated observations at a sufficiently large cut
gives agreement on all but finitely many sites of each probe row. -/
theorem agree (F : Ω) : ∃ b : κ, ∀ g h,
    t.pattern F b g = t.pattern F b h → ∀ m,
      ∃ N, ∀ n ≥ N, g • t.site m n = h • t.site m n := by
  obtain ⟨b,hb⟩ := t.distinguish F
  exact ⟨b,t.agreeAt F b hb⟩

def separates (F : Ω) (b : κ) : Prop :=
  ∀ g h, t.pattern F b g = t.pattern F b h → ∃ k, t.tail k ∧ h = g*k

theorem separatesAt (F : Ω) (b : κ) (test : t.distinguishes F b) :
    t.separates F b := by
  have hb := t.agreeAt F b test
  intro g h eq
  obtain ⟨m,k,hk,em⟩ := t.exhaust (Inv.inv g*h)
  have tail : t.tail (t.rep m) := by
    apply Classical.byContradiction
    intro hrep
    obtain ⟨N,hN⟩ := hb g h eq m
    obtain ⟨D,hD⟩ := t.eventually k hk m
    let n := max N D
    have hn := hN n (Nat.le_max_left ..)
    rw [← shift g h, em, compose, compose, hD n (Nat.le_max_right ..)] at hn
    exact t.moves m hrep n (actInjective g hn.symm)
  exact ⟨_,t.combined _ _ tail hk,by rw [← em,shift]⟩

theorem existsCut (F : Ω) : ∃ b, t.separates F b := by
  obtain ⟨b,hb⟩ := t.distinguish F
  exact ⟨b,t.separatesAt F b hb⟩

theorem cutInvariant (F : Ω) (a : G) : t.separates (a • F) = t.separates F := by
  funext b
  apply propext
  constructor
  · intro h g g' eq
    obtain ⟨k,hk,he⟩ := h (a*g) (a*g') (by rw [t.translate, t.translate, eq])
    refine ⟨k,hk,?_⟩
    have e := congrArg (fun x => Inv.inv a*x) he
    simp only [assoc a g k, ← assoc (Inv.inv a) a, left_inv, left] at e
    exact e
  · intro h g g' eq
    obtain ⟨k,hk,he⟩ := h (Inv.inv a*g) (Inv.inv a*g') (by
      rw [← t.translate F b a, ← t.translate F b a (Inv.inv a*g'), shift, shift, eq])
    refine ⟨k,hk,?_⟩
    have e := congrArg (fun x => a*x) he
    simp only [← assoc a, right_inv, left] at e
    exact e

/-- A fixed choice rule. In the application use the least element
in a ground wellorder, evaluated in the same Cohen extension. -/
abbrev Pick (X : Type 1) := ∀ p : X → Prop, (∃ x, p x) → {x // p x}

theorem pickEq {X : Type 1} (p : Pick X) {u v : X → Prop} (eq : u = v)
    (hu : ∃ x, u x) (hv : ∃ x, v x) : (p u hu).val = (p v hv).val := by
  cases eq
  rfl

/-- Only the array is read at evaluation time. All routes will use
the same choice rules and the same sites, fixed in advance. -/
noncomputable def selected (pc : Pick κ) (pp : Pick (Pattern κ)) (pg : Pick G) (F : Ω) : G :=
  let b := (pc (t.separates F) (t.existsCut F)).val
  let A := fun P => ∃ g, t.pattern F b g = P
  let z := pp A ⟨_,(1 : G),rfl⟩
  (pg _ z.property).val

/-- The selector is equivariant up to the pointwise tail fixers. -/
theorem selector (pc : Pick κ) (pp : Pick (Pattern κ)) (pg : Pick G) (a : G) (F : Ω) :
    ∃ k, t.tail k ∧ t.selected pc pp pg (a • F) = a*t.selected pc pp pg F*k := by
  let cut := fun F => pc (t.separates F) (t.existsCut F)
  have cove : ∀ a F, (cut (a • F)).val = (cut F).val :=
    fun (a : G) F => pickEq pc (t.cutInvariant F a) _ _
  let has := fun F P => ∃ g, t.pattern F (cut F).val g = P
  have ne : ∀ F, ∃ P, has F P := fun F => ⟨_,(1 : G),rfl⟩
  have hase : ∀ (a : G) F, has (a • F) = has F := by
    intro a F
    funext P
    apply propext
    constructor
    · rintro ⟨g,he⟩
      refine ⟨Inv.inv a*g,?_⟩
      rw [← t.translate F _ a,shift,← cove a F,he]
    · rintro ⟨g,he⟩
      exact ⟨a*g,by rw [t.translate,cove,he]⟩
  let pat := fun F => pp (has F) (ne F)
  have pate : ∀ (a : G) F, (pat (a • F)).val = (pat F).val :=
    fun a F => pickEq pp (hase a F) _ _
  have hs : ∀ F, t.pattern F (cut F).val (t.selected pc pp pg F) = (pat F).val :=
    fun F => (pg _ (pat F).property).property
  apply (cut (a • F)).property
  rw [hs (a • F),t.translate,cove,hs,pate]

end Test

end DiagramSelection
#print axioms DiagramSelection.Test.selector
