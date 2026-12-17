import FJ.SetTheory.PartitionPrinciple.Forcing.Names.ArrayOrbit

/-! One formula for each of the four main comparisons. The only
choices at evaluation time are by specified wellorders, including
on subsets that may have appeared in the binary extension. -/

namespace Assemble
open DiagramSelection
noncomputable section

namespace WellOrdered
variable {T : Type 1} (o : WellOrdered T)

def take : Test.Pick T :=
  fun P h => ⟨Classical.choose (o.least P h),(Classical.choose_spec (o.least P h)).1⟩

theorem first (P : T → Prop) (h : ∃ t, P t) (i) (v : P i) :
    o.le (o.take P h).val i :=
  (Classical.choose_spec (o.least P h)).2 i v

theorem determined (s : WellOrdered T) (e : o.le = s.le) : o.take = s.take := by
  funext P h
  apply Subtype.ext
  apply o.antisymm (o.first P h _ (s.take P h).property)
  rw [e]
  exact s.first P h _ (o.take P h).property

end WellOrdered
end
end Assemble

namespace DiagramForcing
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open DiagramSelection LocalClasses
noncomputable section

variable {D I G κ : Type 1} [Order D] [Group G] [Action G I] [Action G D] [OrderedAction G D]
variable {J : Ground D I G} {q : D} {g : G} {F F' : I → κ → Bool}

namespace Ground
variable {H Ω M V A : Type 1} {full : D → Prop} [Group H] [Action H Ω] [Action H I]
  [Action H (Above q)] [OrderedAction H (Above q)]
variable {p : D}

open Assemble (WellOrdered)
open Arrays Rows.Presentation Language

variable [Cuts κ]

/-- Parameters are the *orders*, independently of which subsets
of their domains are present. -/
structure Rules (Z : Data J p q H κ M V A full) where
  cut : WellOrdered κ
  patterns : WellOrdered (Pattern κ)
  stabilizers : ∀ v : Vertex (Above q), WellOrdered (v.stab H).Elem
  records : WellOrdered (A × V × Bits V κ)
  codes : WellOrdered M
  lt : M → M → Prop
  wf : WellFounded lt
  line : ∀ i j, lt i j ∨ i = j ∨ lt j i
  bound : ∀ i, ¬ ∃ f : M → {j // lt j i}, Function.Injective f
  twice : Double M

namespace Rules
variable {Z : Data J p q H κ M V A full} {R : Rows J κ q} {a : Marked J κ}
  (k : Rules Z) (stable : R.stock.Stable) (o : ArrayOrbit Z R a)

def order : Initial M :=
  ⟨k.lt,k.wf,k.line,k.bound,k.codes.take⟩

def route := o.arrays.coding k.order k.cut.take k.patterns.take
  (fun v => (k.stabilizers v).take)

def table := o.arrays.presentation stable k.records.take

def predicates : Grounds o.Member (Above q) (Table J κ) I where
  lowOut := (k.route o).phi (k.table stable o).names (parents Z).names
  lowIn := (k.route o).phi (parents Z).names (domain Z.pos o.arrays.sig R).names
  highOut := (k.route o).phi (k.table stable o).names (top Z.parents Z.pos).names
  highIn := (k.route o).phi (extra Z k.twice).names (domain Z.pos o.arrays.sig R).names


variable (e : a.dia = p)
  (s : Grounds (Z.basis e).Below (Above q) (Table J κ) I)

/-- Each formula is asked about an array, without a chosen generator
of its orbit. The inputs s are the ground forcing tables. -/
structure Sound : Prop where
  lowOut : o.truth (Z.basis e) (fun b => (k.predicates stable b).lowOut) s.lowOut
  lowIn : o.truth (Z.basis e) (fun b => (k.predicates stable b).lowIn) s.lowIn
  highOut : o.truth (Z.basis e) (fun b => (k.predicates stable b).highOut) s.highOut
  highIn : o.truth (Z.basis e) (fun b => (k.predicates stable b).highIn) s.highIn

theorem read (t : k.Sound stable o e s) :
    o.arrays.Readings (o.arrays.via e) (k.table stable o) (k.route o) k.twice s := by
  constructor
  · exact o.read _ _ _ _ _ rfl t.lowOut
  · exact o.read _ _ _ _ _ rfl t.lowIn
  · exact o.read _ _ _ _ _ rfl t.highOut
  exact o.read _ _ _ _ _ rfl t.highIn


theorem first (t : k.Sound stable o e s) (u : o.Member)
    (h : Z.allChildren R.domain) (base : Supports p R.domain)
    (split : Z.choice a.bits R.domain) (check : R.checks u.val)
    (faith : ∀ x y : G, (∀ i : I, x • i = y • i) → x = y) :
    (R.language Z.wide (o.arrays.resolves u) check).casesAt
      (J.has p) (inParents Z) (inOuter Z)
      (atFirst (Z.pos.fix.orbitLists R.stock s) (fun b => b.val.Read u.val)) :=
  o.arrays.first (o.arrays.via e) (k.route o) (k.table stable o) k.twice s faith u check
    (o.arrays.checkCases _ _ _ h base split) (k.read stable o e s t)

variable (base : Supports p R.domain)
  (w : Clauses (Z.basis e).Below (Above q) I I)

def intoFibre := (k.route o).phi (parents Z).names (Z.book o.arrays.sig.toReadout base).names

def fromFibre := (k.route o).phi (Z.book o.arrays.sig.toReadout base).names (parents Z).names

theorem other (u : o.Member)
    (none : Avoids p R.domain Z.far a.bits)
    (yes : a.bits.Dense (Witnessed R.domain Z.near))
    {f : Above q → I → Prop} (b : recorded J R.domain f) (z : determined J R.domain)
    (t : o.truth (Z.basis e) (fun b => k.intoFibre b base) w) :
    Checked (Tokens.simple (inParents Z)) (Tokens.simple f)
      ((Fixing.translateLabels H w).slice (fun c => c.val.Read u.val)) :=
  o.arrays.second (o.arrays.via e) (k.route o) base u
    (o.arrays.checkFibre (k.route o) base none yes).1 w
    (o.read _ _ _ _ _ rfl t) b z


end Rules
end Ground
end
end DiagramForcing
open DiagramForcing.Ground.Rules
#print axioms first
#print axioms other
