import FJ.SetTheory.PartitionPrinciple.Diagrams.Extension

/-!
The direct-limit alphabet and the inserted horizontal position. We
start with an arbitrary old left cancellative conical monoid admitting
conditional joins, two nonidentity elements, and a bounded increasing
sequence starting at 1. No injectivity of the transitions is needed.
-/
namespace HorizontalWords
open HorizontalProbe LiftedProbe Monoid
open Order (trans)
variable {T : Type 1} [Monoid T]

noncomputable def div {x y : T} (h : x ≤ y) := Classical.choose (leIff.mp h)
theorem mulDiv {x y : T} (h : x ≤ y) : x * div h = y :=
  (Classical.choose_spec (leIff.mp h)).symm

theorem divId (x : T) (h : x ≤ x) : div h = 1 :=
  cancel ((mulDiv h).trans (mulOne _).symm)

theorem divTrans {x y z : T} (h : x ≤ y) (k : y ≤ z) :
    div (trans h k) = div h * div k := by
  apply cancel (x := x)
  rw [mulDiv,←assoc,mulDiv,mulDiv]

structure Path (T : Type 1) [Monoid T] where
  cut : Nat → T
  h : T
  b : T
  e : T
  properB : b ≠ 1
  properE : e ≠ 1
  first : cut 0 = 1
  up : ∀ {i j}, i ≤ j → cut i ≤ cut j
  bound : ∀ i, cut i ≤ h

namespace Path
variable (A : Path T) {i j k : Nat}

noncomputable def along (a : i ≤ j) := div (A.up a)
noncomputable def finish (i : Nat) := div (A.bound i)

theorem consecutive (a : i ≤ j) (l : j ≤ k) :
    A.along (Nat.le_trans a l) = A.along a * A.along l :=
  divTrans (A.up a) (A.up l)

theorem terminal (a : i ≤ j) : A.finish i = A.along a * A.finish j :=
  divTrans (A.up a) (A.bound j)

def same (p q : Nat × T) : Prop :=
  ∃ (k : Nat) (a : p.1 ≤ k) (l : q.1 ≤ k), p.2 * A.along a = q.2 * A.along l

theorem chain {p q r : Nat × T} (a : A.same p q) (l : A.same q r) : A.same p r := by
  obtain ⟨i,pi,qi,ei⟩ := a
  obtain ⟨j,qj,rj,ej⟩ := l
  have u := Nat.le_max_left i j
  have v := Nat.le_max_right i j
  refine ⟨max i j,Nat.le_trans pi u,Nat.le_trans rj v,?_⟩
  rw [A.consecutive pi u,A.consecutive rj v,←assoc,←assoc r.2,ei,←ej,
    assoc,assoc,←A.consecutive qi u,←A.consecutive qj v]

def setoid : Setoid (Nat × T) where
  r := A.same
  iseqv := by
    refine ⟨fun p => ⟨p.1,Nat.le_refl _,Nat.le_refl _,rfl⟩,?_,fun h k => A.chain h k⟩
    rintro p q ⟨k,u,v,e⟩
    exact ⟨k,v,u,e.symm⟩

abbrev Letter := Quotient A.setoid

def atStage (i : Nat) (x : T) : A.Letter := Quotient.mk A.setoid (i,x)
theorem atEq {x y : T} :
    A.atStage i x = A.atStage j y ↔
      ∃ (k : Nat) (a : i ≤ k) (l : j ≤ k), x * A.along a = y * A.along l :=
  ⟨fun e => Quotient.exact e, fun k => Quotient.sound (s := A.setoid) (a := (i,x)) (b := (j,y)) k⟩

theorem later (x : T) (l : i ≤ j) :
    A.atStage i x = A.atStage j (x*A.along l) := by
  refine A.atEq.mpr ⟨j,l,Nat.le_refl _,?_⟩
  have h : A.along (Nat.le_refl j) = 1 := divId _ _
  rw [h,mulOne]

def prepend (x : T) : A.Letter → A.Letter :=
  Quotient.lift (fun p => A.atStage p.1 (x*p.2)) (by
    rintro p q ⟨k,u,v,e⟩
    refine A.atEq.mpr ⟨k,u,v,?_⟩
    rw [assoc,assoc,e])

theorem pre (x y : T) : A.prepend x (A.atStage i y) = A.atStage i (x*y) := rfl

noncomputable def coeff : A.Letter → T :=
  Quotient.lift (fun p => p.2 * A.finish p.1) (by
    rintro p q ⟨k,u,v,e⟩
    rw [A.terminal u,A.terminal v,←assoc,←assoc,e])

theorem coeffAt (x : T) : A.coeff (A.atStage i x) = x * A.finish i := rfl

theorem preCancel {x : T} {p q : A.Letter} (h : A.prepend x p = A.prepend x q) :
    p = q := by
  induction p using Quotient.inductionOn with
  | _ p =>
    induction q using Quotient.inductionOn with
    | _ q =>
      obtain ⟨k,u,v,e⟩ := A.atEq.mp h
      rw [assoc,assoc] at e
      exact A.atEq.mpr ⟨k,u,v,cancel e⟩

theorem directed {x y : T} {p q : A.Letter} (h : A.prepend x p = A.prepend y q) :
    ∃ (c : T) (w : A.Letter), x ≤ c ∧ y ≤ c ∧ A.prepend x p = A.prepend c w := by
  induction p using Quotient.inductionOn with
  | _ p =>
    induction q using Quotient.inductionOn with
    | _ q =>
      obtain ⟨k,u,v,l⟩ := A.atEq.mp h
      refine ⟨_,A.atStage k 1,trans (append x p.2) (append _ (A.along u)),?_,?_⟩
      · rw [l]
        exact trans (append _ _) (append _ _)
      · rw [A.pre,mulOne]
        exact A.later _ u

noncomputable instance symbols : Symbols T A.Letter where
  boundary := A.b
  stop := A.e
  nontrivial := A.properB
  long := A.properE
  left := A.prepend
  key := A.coeff
  unit p := by
    induction p using Quotient.inductionOn with
    | _ p =>
      change A.atStage p.1 (1*p.2) = A.atStage p.1 p.2
      rw [oneMul]
  mul x y p := by
    induction p using Quotient.inductionOn with
    | _ p =>
      change A.atStage p.1 (x*y*p.2) = A.atStage p.1 (x*(y*p.2))
      rw [assoc]
  inject := A.preCancel
  lift x p := by
    induction p using Quotient.inductionOn with
    | _ p => exact assoc x p.2 (A.finish p.1)
  directed := A.directed

open Element
abbrev Carrier := Element T A.Letter
noncomputable def ofOld (x : T) : A.Carrier := original A.Letter x
noncomputable def u (i : Nat) : A.Carrier := symbol T (A.atStage i 1)
noncomputable def m := A.u 0

theorem represented (i : Nat) : A.atStage 0 1 = A.atStage i (A.cut i) := by
  rw [A.later 1 (Nat.zero_le i)]
  have g : A.cut 0 * A.along (Nat.zero_le i) = A.cut i := mulDiv _
  rw [A.first] at g
  rw [g]

theorem divides (i : Nat) : A.ofOld (A.cut i) * A.u i = A.m := by
  change symbol T (A.atStage i (A.cut i * 1)) = symbol T (A.atStage 0 1)
  rw [mulOne,A.represented i]

theorem stop : A.m * A.ofOld A.b = A.ofOld (A.h*A.e) := by
  have g : A.cut 0 * A.finish 0 = A.h := mulDiv _
  rw [A.first] at g
  have h : coefficient T (A.atStage 0 1) = A.h*A.e := by
    change 1 * A.finish 0 * A.e = _
    rw [g]
  exact (crossing (A.atStage 0 1)).trans (congrArg A.ofOld h)

theorem stages (x : T) : A.ofOld x ≤ A.m ↔ ∃ i, x ≤ A.cut i := by
  constructor
  · intro k
    obtain ⟨p,h⟩ := origLetter.mp k
    induction p using Quotient.inductionOn with
    | _ p =>
      obtain ⟨j,l,v,d⟩ := A.atEq.mp h
      have g : A.cut 0 * A.along l = A.cut j := mulDiv _
      rw [A.first] at g
      have m' : A.cut j = x*p.2*A.along v := g.symm.trans d
      exact ⟨j,leIff.mpr ⟨p.2*A.along v,m'.trans (assoc _ _ _)⟩⟩
  · rintro ⟨i,k⟩
    exact trans (originalLE.mpr k) (leIff.mpr ⟨A.u i,(A.divides i).symm⟩)

variable [Joins T]

theorem profile :
    Trace (A.ofOld A.h) A.m (A.ofOld (A.h*A.e)) (fun i => A.ofOld (A.cut i)) := by
  rw [←A.stop]
  apply insertion
  · exact ⟨A.atStage 0 1,rfl⟩
  · exact ⟨A.h,rfl⟩
  · change ¬A.m * A.ofOld A.b ≤ A.ofOld A.h
    rw [A.stop]
    exact fun k => A.properE (smaller (originalLE.mp k))
  · rintro x ⟨v,rfl⟩ k
    obtain ⟨i,h⟩ := (A.stages v).mp k
    exact ⟨i,originalLE.mpr h⟩

end Path
end HorizontalWords

#print axioms HorizontalWords.Path.symbols
#print axioms HorizontalWords.Path.stages
#print axioms HorizontalWords.Path.profile
