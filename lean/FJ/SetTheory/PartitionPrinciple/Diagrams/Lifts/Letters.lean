import FJ.SetTheory.PartitionPrinciple.Diagrams.Heads
import FJ.SetTheory.PartitionPrinciple.Diagrams.Probe

/-!
The one-letter alphabet built from the old system. Work with absolute
cuts x,y,... below a fixed root d. A node over z represents a level i
and a cut y such that y p_i = z. Transitions out of a node have common
successors. No injectivity of the transitions is assumed.
-/
namespace LiftedLetters
open LiftedProbe (Order Join)
open ProbeWords (Laws LetterRules)

class Base (X : Type 1) [Order X] where
  O : X → X → Type 1
  idO : (x : X) → O x x
  mul : ∀ {x y z : X}, O x y → O y z → O x z
  steps : ∀ {x y}, O x y → x ≤ y
  left : ∀ {x y} (p : O x y), mul (idO x) p = p
  right : ∀ {x y} (p : O x y), mul p (idO y) = p
  assoc : ∀ {a x y z} (f : O a x) (g : O x y) (h : O y z), mul (mul f g) h = mul f (mul g h)
  cancel : ∀ {x y z} {f : O x y} {g h : O y z}, mul f g = mul f h → g = h
  trivial : ∀ {x} (p : O x x), p = idO x
  join : ∀ {x y z t} (f : O x y) (g : O x z) (a : O y t) (b : O z t),
    mul f a = mul g b →
      ∃ (w : X) (p : O x w) (u : O y w) (v : O z w) (c : O w t),
        Join y z w ∧ p = mul f u ∧ p = mul g v ∧ mul f a = mul p c

open Base

/-- Horizontal and transition data before constructing the alphabet.
'band x y' means the relative step from x to y is a horizontal letter.
'shut y' means its boundary y b lies under the ambient root. -/
class Geometry (X : Type 1) [Order X] [Base X] where
  band : X → X → Prop
  increasing : ∀ {x y}, band x y → x ≤ y
  extend : ∀ {x y z}, O x y → band y z → band x z
  strip : ∀ {x y z}, O x y → band x z → y ≤ z → band y z
  shut : X → Prop
  boundary : X → X
  strict : ∀ {y}, shut y → ¬ boundary y ≤ y
  bridge : ∀ {y}, shut y → O y (boundary y)
  Node : X → Type 1
  cut : ∀ {z}, Node z → X
  proper : ∀ {z} (i : Node z), band (cut i) z
  before : ∀ {z} (_ : Node z), ¬shut z
  follows : ∀ {z}, Node z → Node z → Prop
  here : ∀ {z} (i : Node z), follows i i
  chain : ∀ {z} {i j k : Node z}, follows i j → follows j k → follows i k
  fork : ∀ {z} {i j k : Node z}, follows i j → follows i k →
    ∃ l, follows j l ∧ follows k l
  next : ∀ {z} {i j : Node z}, follows i j → O (cut i) (cut j)
  together : ∀ {z} {i j k : Node z} (a : follows i j) (b : follows j k),
    next (chain a b) = mul (next a) (next b)

open Geometry
variable {X : Type 1} [Order X] [Base X] [Geometry X] {a x y z t : X}

structure Entry (x z : X) where
  node : Node z
  word : O x (cut node)

namespace Entry

def meets (p q : Entry x z) : Prop :=
  ∃ (i : Node z) (u : follows p.node i) (v : follows q.node i),
    mul p.word (next u) = mul q.word (next v)

theorem refl (p : Entry x z) : p.meets p :=
  ⟨p.node,here _,here _,rfl⟩

theorem symm {p q : Entry x z} (h : p.meets q) : q.meets p :=
  let ⟨i,u,v,e⟩ := h
  ⟨i,v,u,e.symm⟩

theorem trans {p q r : Entry x z} (h : p.meets q) (h' : q.meets r) : p.meets r := by
  obtain ⟨i,pi,qi,ei⟩ := h
  obtain ⟨j,qj,rj,ej⟩ := h'
  obtain ⟨k,ik,jk⟩ := fork qi qj
  refine ⟨k,chain pi ik,chain rj jk,?_⟩
  rw [together pi ik, together rj jk, ← assoc, ← assoc r.word, ei, ← ej,
      assoc, assoc, ← together qi ik, ← together qj jk]

def setoid (x z : X) : Setoid (Entry x z) where
  r := meets
  iseqv := ⟨refl, symm, trans⟩

def prepend (f : O x y) (p : Entry y z) : Entry x z := ⟨p.node,mul f p.word⟩

theorem prependMeets (f : O x y) (p q : Entry y z) :
    (prepend f p).meets (prepend f q) ↔ p.meets q := by
  constructor
  · rintro ⟨k,u,v,e⟩
    change mul (mul f p.word) (next u) = mul (mul f q.word) (next v) at e
    rw [assoc,assoc] at e
    exact ⟨k,u,v,cancel e⟩
  · rintro ⟨k,u,v,e⟩
    refine ⟨k,u,v,?_⟩
    change mul (mul f p.word) (next u) = mul (mul f q.word) (next v)
    rw [assoc,assoc,e]

end Entry

abbrev OpenLetter (x z : X) := Quotient (Entry.setoid x z)

def ofEntry (p : Entry x z) : OpenLetter x z := Quotient.mk _ p

def premul (f : O x y) : OpenLetter y z → OpenLetter x z :=
  Quotient.lift (fun p => ofEntry (p.prepend f)) (by
    intro p q h
    exact Quotient.sound ((Entry.prependMeets f p q).mpr h))

theorem premulCancel {f : O x y} {p q : OpenLetter y z} (h : premul f p = premul f q) :
    p = q := by
  induction p using Quotient.inductionOn with
  | _ p =>
    induction q using Quotient.inductionOn with
    | _ q =>
      exact Quotient.sound ((Entry.prependMeets f p q).mp (Quotient.exact h))

theorem premulId (p : OpenLetter x z) : premul (idO x) p = p := by
  induction p using Quotient.inductionOn with
  | _ p =>
    change ofEntry (p.prepend (idO x)) = ofEntry p
    simp only [Entry.prepend,left]

theorem premulAssoc (f : O a x) (g : O x y) (p : OpenLetter y z) :
    premul (mul f g) p = premul f (premul g p) := by
  induction p using Quotient.inductionOn with
  | _ p =>
    change ofEntry (p.prepend (mul f g)) = ofEntry ((p.prepend g).prepend f)
    simp only [Entry.prepend,assoc]


inductive Symbol (x y : X) where
  | closed (s : band x y) (h : shut y) (c : O x (boundary y))
  | fresh (v : OpenLetter x y)

def action (f : O x y) : Symbol y z → Symbol x z
  | .closed s h c => .closed (extend f s) h (mul f c)
  | .fresh v => .fresh (premul f v)

inductive Gate {x y : X} : {z : X} → Symbol x y → O y z → O x z → Prop where
  | cross (s : band x y) (h : shut y) (c : O x (boundary y)) :
      Gate (.closed s h c) (bridge h) c

scoped instance alphabet (X : Type 1) [Order X] [Base X] [Geometry X] :
    ProbeWords.Alphabet X where
  Old := O
  Letter := Symbol
  comp := mul
  unit := idO
  act := action
  gate := Gate

theorem isLetter (p : Symbol x y) : band x y := by
  cases p with
  | closed s => exact s
  | fresh p =>
    induction p using Quotient.inductionOn with
    | _ p => exact extend p.word (proper p.node)

theorem actCancel {f : O x y} {p q : Symbol y z} (h : action f p = action f q) : p = q := by
  cases p <;> cases q <;> simp only [action] at h
  · cases cancel (Symbol.closed.inj h)
    rfl
  · contradiction
  · contradiction
  · exact congrArg Symbol.fresh (premulCancel (Symbol.fresh.inj h))

theorem actUnit (p : Symbol x y) : action (idO x) p = p := by
  cases p <;> simp only [action,left,premulId]

theorem actAssoc (f : O a x) (g : O x y) (p : Symbol y z) :
    action (mul f g) p = action f (action g p) := by
  cases p <;> simp only [action,assoc,premulAssoc]

theorem gateUnique {p : Symbol x y} {b : O y z} {c : O x z}
    {b' : O y t} {c' : O x t} (h : Gate p b c) (k : Gate p b' c') :
    z = t ∧ HEq b b' ∧ HEq c c' := by
  cases h
  cases k
  exact ⟨rfl,HEq.rfl,HEq.rfl⟩

theorem gateAct (f : O a x) {p : Symbol x y} {b : O y z} {c : O x z}
    (h : Gate p b c) : Gate (action f p) b (mul f c) := by
  cases h
  exact .cross _ _ _

theorem gateBack {f : O a x} {p : Symbol x y} {b : O y z} {c : O a z}
    (h : Gate (action f p) b c) : ∃ d, Gate p b d ∧ c = mul f d := by
  cases p with
  | fresh v =>
    simp only [action] at h
    cases h
  | closed s k u =>
    simp only [action] at h
    cases h
    exact ⟨u,.cross s k u,rfl⟩

theorem beyond {p : Symbol x y} {b : O y z} {c : O x z} (h : Gate p b c) : ¬ z ≤ y := by
  cases h with
  | cross s hy => exact strict hy

scoped instance laws (X : Type 1) [Order X] [Base X] [Geometry X] : Laws X where
  unitComp := left
  compUnit := right
  compAssoc := assoc
  unitAct := actUnit
  compAct := actAssoc
  compCancel := cancel
  actCancel := actCancel
  gateUnique := gateUnique
  gateAct := gateAct
  gateBack := gateBack
  separation h q _ := beyond h (increasing (isLetter q))
  proper h u _ := beyond h (steps u)


abbrev DivOld (f : O x y) (g : O x z) := ∃ p, g = mul f p
abbrev DivLetter (f : O x y) (p : Symbol x z) := ∃ q, p = action f q

/-- The identity at the cut gives a tail letter after any representative. -/
theorem entryPrefix (p : Entry x t) :
    DivLetter p.word (Symbol.fresh (ofEntry p)) := by
  refine ⟨Symbol.fresh (ofEntry ⟨p.node,idO _⟩),?_⟩
  change Symbol.fresh (ofEntry p) =
    Symbol.fresh (ofEntry (Entry.prepend p.word ⟨p.node,idO _⟩))
  simp only [Entry.prepend,right]

theorem entryExtended (p : Entry x t) {i : Node t} (h : follows p.node i) :
    ofEntry p = ofEntry ⟨i,mul p.word (next h)⟩ := by
  apply Quotient.sound
  refine ⟨i,h,here _,?_⟩
  change mul p.word (next h) = mul (mul p.word (next h)) (next (here i))
  rw [trivial (next (here i)),right]

theorem openPrefix {f : O x y} {v : OpenLetter x t}
    (h : DivLetter f (Symbol.fresh v)) :
    ∃ r : Entry x t, v = ofEntry r ∧ DivOld f r.word := by
  obtain ⟨p,h⟩ := h
  change Symbol.fresh v = action f p at h
  cases p with
  | closed => contradiction
  | fresh w =>
    induction w using Quotient.inductionOn with
    | _ q => exact ⟨q.prepend f,Symbol.fresh.inj h,q.word,rfl⟩

omit [Geometry X] in
theorem divExtend {f : O x y} {a : O x z} (k : DivOld f a) (b : O z t) :
    DivOld f (mul a b) := by
  obtain ⟨q,rfl⟩ := k
  exact ⟨mul q b,assoc f q b⟩

theorem commonOpen {f : O x y} {g : O x z} {v : OpenLetter x t}
    (h : DivLetter f (Symbol.fresh v)) (k : DivLetter g (Symbol.fresh v)) :
    ∃ (d : X) (u : O x d), DivOld f u ∧ DivOld g u ∧ DivLetter u (Symbol.fresh v) := by
  obtain ⟨p,hp,fp⟩ := openPrefix h
  obtain ⟨q,hq,gq⟩ := openPrefix k
  have m : p.meets q := Quotient.exact (hp.symm.trans hq)
  obtain ⟨i,a,b,e⟩ := m
  refine ⟨cut i,mul p.word (next a),divExtend fp _,?_,?_⟩
  · rw [e]
    exact divExtend gq _
  · rw [hp,entryExtended p a]
    exact entryPrefix ⟨i,mul p.word (next a)⟩

theorem closedPrefix {f : O x y} {c : O x (boundary t)}
    {s : band x t} {h : shut t} (e : y ≤ t) (k : DivOld f c) :
    DivLetter f (Symbol.closed s h c) := by
  obtain ⟨q,rfl⟩ := k
  exact ⟨Symbol.closed (strip f s e) h q,rfl⟩

theorem coefficient {f : O x y} {c : O x (boundary t)}
    {s : band x t} {h : shut t} (k : DivLetter f (Symbol.closed s h c)) :
    y ≤ t ∧ DivOld f c := by
  obtain ⟨q,e⟩ := k
  change Symbol.closed s h c = action f q at e
  cases q with
  | fresh => contradiction
  | closed b _ d => exact ⟨increasing b,d,Symbol.closed.inj e⟩

theorem commonSymbol {f : O x y} {g : O x z} {p : Symbol x t}
    (h : DivLetter f p) (k : DivLetter g p) :
    ∃ (d : X) (u : O x d), DivOld f u ∧ DivOld g u ∧ DivLetter u p := by
  cases p with
  | fresh => exact commonOpen h k
  | closed s ht c =>
    obtain ⟨yt,a,he⟩ := coefficient h
    obtain ⟨zt,b,ke⟩ := coefficient k
    obtain ⟨w,p,u,v,l,j,h1,h2,h3⟩ := join f g a b (he.symm.trans ke)
    exact ⟨w,p,⟨u,h1⟩,⟨v,h2⟩,closedPrefix (j.least yt zt) ⟨l,he.trans h3⟩⟩

omit [Geometry X] in
theorem oldSubjoin {f : O x y} {g : O x z}
    (a : O y t) (b : O z t) (e : mul f a = mul g b) (yz : y ≤ z) :
    ∃ p, g = mul f p := by
  obtain ⟨w,d,u,v,_,j,hu,hv,_⟩ := join f g a b e
  cases j.lowerOfLe yz
  rw [trivial v, right] at hv
  exact ⟨u,hv.symm.trans hu⟩

omit [Geometry X] in
theorem oldComparable {f : O x y} {g : O x z} {u : O x t}
    (e : y ≤ z) (h : DivOld f u) (k : DivOld g u) : DivOld f g := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  exact oldSubjoin a b (ha.symm.trans hb) e

omit [Geometry X] in
theorem oldParallel {f g : O x y} {u : O x z} (h : DivOld f u) (k : DivOld g u) :
    f = g := by
  obtain ⟨a,hg⟩ := oldComparable Order.rfl h k
  exact ((hg.trans (congrArg (mul f) (trivial a))).trans (right f)).symm


theorem sameCut {p q : Symbol x y} {b : O y z} {c : O x z}
    {b' : O y t} {c' : O x t} (h : Gate p b c) (k : Gate q b' c') : z = t := by
  cases h
  cases k
  rfl

theorem fromCoeff {p q : Symbol x y} {b b' : O y z} {c : O x z}
    (h : Gate p b c) (k : Gate q b' c) : p = q := by
  cases h
  cases k
  rfl

theorem oldCross {f : O x y} {p : Symbol x z} {b : O z t} {c : O x t}
    (h : Gate p b c) (e : y ≤ z) (k : DivOld f c) : DivLetter f p := by
  cases h
  exact closedPrefix e k

scoped instance letterRules (X : Type 1) [Order X] [Base X] [Geometry X] :
    LetterRules X where
  oldLe := steps
  newLe := fun p => increasing (isLetter p)
  step := Order.trans
  oldComparable := oldComparable
  oldParallel := oldParallel
  commonPrefix := commonSymbol
  closedPrefix := oldCross
  strict := beyond
  sameCut := sameCut
  fromCoeff := fromCoeff

/-- Specialize the normal word theory and the same-head test to the
direct-limit construction. -/
theorem equalLeading {p q : Symbol x y}
    {v w : ProbeWords.Word y z} (h : ProbeWords.put p v = ProbeWords.put q w) :
    p = q := ProbeWords.parallelLetter h

end LiftedLetters
#print axioms LiftedLetters.laws
#print axioms LiftedLetters.letterRules
#print axioms LiftedLetters.equalLeading
