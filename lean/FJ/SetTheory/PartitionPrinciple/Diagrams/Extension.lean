import FJ.SetTheory.PartitionPrinciple.Diagrams.Horizontal
import FJ.SetTheory.PartitionPrinciple.Diagrams.Heads

/-!
A horizontal probe as the endomorphism monoid of a one-object word
category. The symbols need only be a cancellative left action with
directed old divisors, and a coefficient map compatible with that
action. No assumptions about the new monoid enter the construction.
-/
namespace HorizontalWords
open HorizontalProbe LiftedProbe ProbeWords Word
open Monoid
open Order (trans)
variable {T S : Type 1} [Monoid T]

class Joins (T : Type 1) [Monoid T] : Prop where
  inter : ∀ {x y : T}, Compatible x y → ∃ j, Join x y j

theorem proper {x y : T} (h : x*y = 1) : x = 1 :=
  Order.antisymm (trans (append x y) (leOfEq h)) (initial _)

theorem smaller {x y : T} (h : x*y ≤ x) : y = 1 := by
  have h' : x*y ≤ x*1 := by rw [mulOne]; exact h
  exact Order.antisymm ((cancelLe x).mp h') (initial _)

class Symbols (T S : Type 1) [Monoid T] where
  boundary : T
  stop : T
  nontrivial : boundary ≠ 1
  long : stop ≠ 1
  left : T → S → S
  key : S → T
  unit : ∀ p, left 1 p = p
  mul : ∀ x y p, left (x*y) p = left x (left y p)
  inject : ∀ {x p q}, left x p = left x q → p = q
  lift : ∀ x p, key (left x p) = x * key p
  directed : ∀ {x y p q}, left x p = left y q →
    ∃ (c : T) (w : S), x ≤ c ∧ y ≤ c ∧ left x p = left c w

open Symbols (left key)
variable [Symbols T S]

abbrev b (T S : Type 1) [Monoid T] [Symbols T S] := Symbols.boundary (T := T) (S := S)
abbrev e (T S : Type 1) [Monoid T] [Symbols T S] := Symbols.stop (T := T) (S := S)
def coefficient (T : Type 1) [Monoid T] [Symbols T S] (p : S) : T := key p * e T S

theorem coeff (x : T) (p : S) : coefficient T (left x p) = x * coefficient T p := by
  rw [coefficient,coefficient,Symbols.lift,assoc]

theorem tooLong (p : S) : ¬coefficient T p ≤ (key p : T) :=
  fun h => Symbols.long (S := S) (smaller h)

theorem separated (p q : S) : left (coefficient T p) q ≠ p := by
  intro eq
  have h := congrArg (key (T := T)) eq
  rw [Symbols.lift] at h
  exact tooLong p (leIff.mpr ⟨_,h.symm⟩)

inductive Point (T S : Type 1) : Type 1 where
  | base

abbrev root (T S : Type 1) := Point.base (T := T) (S := S)

instance alphabet : Alphabet (Point T S) where
  Old _ _ := T
  Letter _ _ := S
  unit _ := 1
  comp := fun x y => x*y
  act := fun x p => left x p
  gate := fun p f g => f = b T S ∧ g = coefficient T p

instance laws : Laws (Point T S) where
  unitComp := oneMul
  compUnit := mulOne
  compAssoc := assoc
  unitAct := Symbols.unit (T := T)
  compAct := Symbols.mul (T := T)
  compCancel := cancel
  actCancel := Symbols.inject (T := T)
  gateUnique := by
    intro _ _ z t p f g f' g' h k
    cases z
    cases t
    exact ⟨rfl,heq_of_eq (h.1.trans k.1.symm),heq_of_eq (h.2.trans k.2.symm)⟩
  gateAct := by
    intro _ _ _ _ x p f g h
    exact ⟨h.1,(congrArg (x * ·) h.2).trans (coeff x p).symm⟩
  gateBack := by
    intro _ _ _ _ x p f g h
    exact ⟨_,⟨h.1,rfl⟩,h.2.trans (coeff x p)⟩
  separation := by
    intro _ _ _ p f g h q
    change left (g : T) q ≠ p
    rw [h.2]
    exact separated p q
  proper := by
    intro _ _ _ p f g h x k
    exact Symbols.nontrivial (S := S) (h.1.symm.trans (proper k))

structure Element (T S : Type 1) [Monoid T] [Symbols T S] where
  word : Word (root T S) (root T S)
  normal : Normal word

namespace Element

variable {f g h : Element T S} {x y z : T} {p q : S}

theorem ext (e : f.word = g.word) : f = g := by
  cases f
  cases g
  cases e
  rfl

def original (S : Type 1) [Symbols T S] (x : T) : Element T S :=
  ⟨last x,lastNormal _⟩
def symbol (T : Type 1) [Monoid T] [Symbols T S] (p : S) : Element T S :=
  ⟨more (y := root T S) p (last (Alphabet.unit _)),by rw [← putUnit]; exact putNormal _ (lastNormal _)⟩

instance one : One (Element T S) := ⟨original S 1⟩
noncomputable instance mul : Mul (Element T S) :=
  ⟨fun u v => ⟨run u.word v.word,runNormal _ v.normal⟩⟩

theorem origInject (h : original S x = original S y) : x = y :=
  last.inj (congrArg word h)
theorem symInject (h : symbol T p = symbol T q) : p = q :=
  eq_of_heq (more.inj (congrArg word h)).2.1
theorem product (f g : Element T S) : (f*g).word = run f.word g.word := rfl
theorem origPre (x : T) (f : Element T S) : (original S x*f).word = pre x f.word := rfl
theorem origMul (x y : T) : original S x*original S y = original S (x*y) := rfl
theorem origSym (x : T) (p : S) : original S x * symbol T p = symbol T (left x p) := rfl

theorem split (f : Element T S) : (∃ x, f = original S x) ∨
    ∃ (p : S) (v : Element T S), f.word = more p v.word := by
  rcases f with ⟨w,n⟩
  cases w with
  | last x => exact Or.inl ⟨x,rfl⟩
  | more p w =>
    cases ‹Point T S›
    exact Or.inr ⟨p,⟨w,((moreNormal p).mp n).1⟩,rfl⟩

theorem fixed (p : S) (v : Element T S) :
    (symbol T p * v).word = put p v.word := by
  change put (x := root T S) (y := root T S) p (pre (Alphabet.unit _) v.word) = _
  rw [preUnit]

theorem crossing (p : S) :
    symbol T p * original S (b T S) = original S (coefficient T p) := by
  have k : Alphabet.gate (x := root T S) (y := root T S) (z := root T S)
      p (b T S) (coefficient T p) := ⟨rfl,rfl⟩
  apply ext
  rw [fixed]
  have u := putGate k (last (Alphabet.unit _))
  simp only [pre,Laws.compUnit] at u
  exact u

theorem oldFactor (h : original S x * f = original S y) :
    ∃ z, f = original S z ∧ y = x*z := by
  rcases split f with ⟨z,rfl⟩ | ⟨p,u,e⟩
  · exact ⟨z,rfl,(origInject h).symm⟩
  have n := congrArg word h
  rw [origPre,e] at n
  contradiction

theorem wordDiv {v : Element T S} :
    DivWord (x := root T S) (y := root T S) x v.word ↔
      ∃ w, v = original S x * w := by
  constructor
  · intro h
    obtain ⟨u,n,e⟩ := DivWord.normal h v.normal
    exact ⟨⟨u,n⟩,ext e⟩
  · rintro ⟨a,rfl⟩
    exact ⟨a.word,rfl⟩

theorem red {v : Element T S} {p : S} :
    (∃ w, Red (x := root T S) (y := root T S) p v.word w) ↔ ∃ f, v = original S (b T S) * f := by
  constructor
  · rintro ⟨w,t,c,o,u,h,e',_⟩
    cases t
    apply wordDiv.mp
    rw [← h.1]
    exact ⟨u,e'⟩
  · rintro ⟨f,rfl⟩
    exact ⟨_,root T S,b T S,coefficient T p,f.word,⟨rfl,rfl⟩,rfl,rfl⟩

theorem headForm {v : Element T S} (h : f.word = more p v.word) :
    (¬∃ z, v = original S (b T S) * z) ∧ f = symbol T p*v ∧ len v.word < len f.word := by
  have n := f.normal
  rw [h] at n
  have n' := ((moreNormal _).mp n).2
  refine ⟨fun e => n' (red.mpr e),ext ?_,?_⟩
  · rw [h,fixed,putNo n']
  · rw [h]; exact Nat.lt_succ_self _

theorem cancelNew (k : f*g = f * h) : g = h := by
  exact ext (runInj f.word (congrArg word k))

theorem assocNew (f g h : Element T S) : f*g*h = f*(g*h) :=
  ext (runAssoc _ _ _)

theorem noOne (p : S) (v : Element T S) : symbol T p * v ≠ 1 := by
  intro h
  by_cases k : ∃ z, v = original S (b T S) * z
  · obtain ⟨z,rfl⟩ := k
    rw [← assocNew,crossing] at h
    obtain ⟨u,_,eq⟩ := oldFactor (y := 1) h
    have a := proper eq.symm
    exact tooLong p (trans (leOfEq a) (initial _))
  have q := congrArg word h
  rw [fixed,putNo (fun r => k (red.mp r))] at q
  contradiction

theorem conical (a : f*g = 1) : f = 1 := by
  rcases split f with ⟨x,rfl⟩ | ⟨p,v,h⟩
  · obtain ⟨_,_,eq⟩ := oldFactor (y := 1) a
    rw [proper eq.symm]; rfl
  · rw [(headForm h).2.1,assocNew] at a
    exact False.elim (noOne _ _ a)

theorem rightId (f : Element T S) : f * 1 = f := ext f.normal

noncomputable instance monoid : Monoid (Element T S) where
  le f g := ∃ r, g = f*r
  leIff := Iff.rfl
  oneMul f := ext (preUnit f.word)
  mulOne f := ext f.normal
  assoc := assocNew
  cancel := cancelNew
  rfl := by intro f; exact ⟨1,(rightId f).symm⟩
  trans := by
    rintro f g h ⟨v,rfl⟩ ⟨w,rfl⟩
    exact ⟨_,assocNew _ _ _⟩
  antisymm := by
    rintro f g ⟨u,rfl⟩ ⟨v,k⟩
    have z : f*1 = f*(u*v) := (rightId f).trans (k.trans (assocNew _ _ _))
    rw [conical (cancelNew z.symm)]
    exact (rightId f).symm

theorem originalLE : original S x ≤ original S y ↔ x ≤ y := by
  constructor
  · intro h
    obtain ⟨_,e⟩ := leIff.mp h
    obtain ⟨_,_,eq⟩ := oldFactor e.symm
    exact leIff.mpr ⟨_,eq⟩
  · intro h
    obtain ⟨z,rfl⟩ := leIff.mp h
    exact leIff.mpr ⟨original S z,rfl⟩

theorem origLetter : original S x ≤ symbol T p ↔ ∃ q : S, p = left x q := by
  constructor
  · intro h
    obtain ⟨g,hg⟩ := leIff.mp h
    have hw := congrArg word hg
    rw [origPre] at hw
    have d : DivWord (x := root T S) (y := root T S) x (symbol T p).word := ⟨_,hw⟩
    exact DivWord.more_iff.mp d
  · rintro ⟨q,rfl⟩
    exact leIff.mpr ⟨symbol T q,rfl⟩

theorem plain (p : S) {v : Element T S} (n : ¬original S (b T S) ≤ v) :
    (symbol T p * v).word = more p v.word := by
  rw [fixed,putNo (fun r => n (leIff.mpr (red.mp r)))]

def isOld (f : Element T S) : Prop := ∃ x, f = original S x
def isSymbol (f : Element T S) : Prop := ∃ p, f = symbol T p

noncomputable instance step [Joins T] : Step (Element T S) where
  b := original S (b T S)
  prior := isOld
  symbol := isSymbol
  length w := len w.word
  base := ⟨_,rfl⟩
  proper := by
    intro k
    have h := originalLE (x := b T S) (y := 1) |>.mp k
    exact Symbols.nontrivial (S := S) (Order.antisymm h (initial _))
  multiply := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨x*y,rfl⟩
  quotient := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ k
    obtain ⟨z,rfl⟩ := leIff.mp (originalLE.mp k)
    exact ⟨original S z,⟨_,rfl⟩,rfl⟩
  least := by
    rintro _ _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ ⟨z,rfl⟩ xz yz
    obtain ⟨j,h⟩ := Joins.inter (x := x) (y := y)
      ⟨z,originalLE.mp xz,originalLE.mp yz⟩
    refine ⟨original S j,⟨_,rfl⟩,originalLE.mpr h.left,originalLE.mpr h.right,?_⟩
    rintro _ ⟨t,rfl⟩ xt yt
    exact originalLE.mpr (h.least (originalLE.mp xt) (originalLE.mp yt))
  cases w := by
    rcases split w with o | ⟨p,v,h⟩
    · exact Or.inl o
    obtain ⟨a,k,c⟩ := headForm h
    exact Or.inr ⟨symbol T p,v,⟨p,rfl⟩,fun e => a (leIff.mp e),k,c⟩
  crossed := by
    rintro _ ⟨p,rfl⟩
    exact ⟨_,crossing p⟩
  fresh := by
    rintro _ v ⟨p,rfl⟩ k ⟨x,e⟩
    have z := congrArg word e
    rw [plain p k] at z
    contradiction
  retain := by
    rintro _ _ u v ⟨p,rfl⟩ ⟨q,rfl⟩ ku kv h
    have z := congrArg word h
    rw [plain p ku,plain q kv] at z
    have a : p = q := eq_of_heq (more.inj z).2.1
    rw [a]
  divides := by
    rintro _ _ v ⟨x,rfl⟩ ⟨p,rfl⟩ n h
    have d := wordDiv.mpr (leIff.mp h)
    rw [plain p n] at d
    exact origLetter.mpr (DivWord.more_iff.mp d)
  directed := by
    rintro _ _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ ⟨p,rfl⟩ xp yp
    obtain ⟨q,rfl⟩ := origLetter.mp xp
    obtain ⟨t,k⟩ := origLetter.mp yp
    obtain ⟨c,w,xc,yc,h⟩ := Symbols.directed k
    exact ⟨original S c,⟨_,rfl⟩,originalLE.mpr xc,originalLE.mpr yc,
      origLetter.mpr ⟨w,h⟩⟩

theorem extension [Joins T] (co : Compatible f g) : ∃ j, Join f g j :=
  intersection co

end Element
end HorizontalWords

#print axioms HorizontalWords.Element.monoid
#print axioms HorizontalWords.Element.step
#print axioms HorizontalWords.Element.extension
