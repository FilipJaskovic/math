import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.FullInterpretation

/-! The tests and conclusions in the binary extension for the two
supports together. The output contains only information on fixed sets
and can be read by OneFilter.Recorded.use in the diagram extension. -/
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

open Arrays Rows.Presentation Language

variable {Z : Data J p q H κ M V A full} {R : Rows J κ q} {a : Marked J κ}

open ArrayOrbit OneFilter
variable {r t : D} {H' : Type 1} [Group H'] [Action H' I] [Action H' (Above t)]
  [OrderedAction H' (Above t)] {Z' : Data J r t H' κ M V A full}
  {R' : Rows J κ t} {a' : Marked J κ}
  {f : Above t → I → Prop}

def joint (Z : Data J p q H κ M V A full) (R : Rows J κ q)
    (Z' : Data J r t H' κ M V A full) (R' : Rows J κ t) (P : Bits I κ → Prop) :=
  BinaryTests.required Z R P ∨ BinaryTests.required Z' R' P

theorem joint_dense {P : Bits I κ → Prop} (w : joint Z R Z' R' P) (c : Bits I κ) :
    c.Dense P :=
  w.elim (fun v => BinaryTests.dense v c) (fun v => BinaryTests.dense v c)

/-- Items carried out of the choice ground. The witnesses are old
objects, and the assertions use only the indicated domains. -/
structure Alongside (Z : Data J p q H κ M V A full) (R : Rows J κ q) (a : Marked J κ)
    (Z' : Data J r t H' κ M V A full) (R' : Rows J κ t) (a' : Marked J κ)
    (f : Above t → I → Prop) where
  start : a.dia = p
  openAt : a'.dia = r
  keep : a.bits = a'.bits
  shift : q ≤ t
  stable : R.stock.Stable
  fixed : Supports p R.domain
  children : Z.allChildren R.domain
  split : Z.choice a.bits R.domain
  fixed' : Supports r R'.domain
  none : Avoids r R'.domain Z'.far a'.bits
  yes : a'.bits.Dense (Witnessed R'.domain Z'.near)
  exact : recorded J R'.domain f
  decided : determined J R'.domain
  link : FibreLink (Cone.aboveAt shift) (fun s i => J.has s.val i)
    (inParents Z) (inOuter Z) (inParents Z') f
  faithful : ∀ x y : G, (∀ i : I, x • i = y • i) → x = y

namespace Alongside

variable [Cuts κ] (B : Alongside Z R a Z' R' a' f) (k : Rules Z) (l : Rules Z')
  (s : Grounds (Z.basis B.start).Below (Above q) (Table J κ) I)
  (w : Clauses (Z'.basis B.openAt).Below (Above t) I I)

def mainGraphs := Z.pos.fix.orbitLists R.stock s
def otherGraph := Fixing.translateLabels H' w

def readMain (F : I → κ → Bool) := k.Evaluated B.stable B.start s F

def readOther (F : I → κ → Bool) :=
  evaluated (Z'.basis B.openAt) (fun b : ArrayOrbit Z' R' a' => l.intoFibre b B.fixed')
    w (fun _ _ => True) F

def witnessed (F : I → κ → Bool) :=
  ∃ (v : R.Resolves full F) (z : R.checks F),
    let L := R.language Z.wide v z
    let D := R.ledger Z.wide v z
    Recorded L J.has t D B.shift (J.has p) (inParents Z) (inOuter Z)
      (inParents Z') f (B.mainGraphs s) (B.otherGraph w)
      (fun c => c.val.Read F) (fun c => c.val.Read F)


theorem check (gen : ∀ P, joint Z R Z' R' P → ∃ c : Bits I κ, c.Read F ∧ P c)
    (live : a.bits.Read F) (length : DiagramForcing.Ample κ κ)
    (many : DiagramForcing.Ample κ M)
    (x : B.readMain k s F) (y : B.readOther l w F) :
    Function.Injective F ∧ B.witnessed s w F := by
  obtain ⟨v,z,m⟩ := k.afterBinary B.stable B.start s
    (fun _ h => gen _ (.inl h)) live length many B.children B.fixed B.split B.faithful x
  have seen : a'.bits.Read F := B.keep ▸ live
  obtain ⟨⟨o,h⟩,_⟩ := BinaryTests.collect (Z:=Z') (R:=R')
    (fun _ h => gen _ (.inr h)) B.openAt seen length many
  let u : o.Member := ⟨F,h⟩
  have b := l.other o B.openAt B.fixed' w u B.none B.yes B.exact B.decided
    (atLabels _ _ _ h y)
  refine ⟨?_,v,z,fun _ _ p => p,B.link,m,b⟩
  intro i j ij
  apply Classical.byContradiction
  intro n
  obtain ⟨x,t⟩ := o.arrays.sig.distinct u i j n
  exact t (congrFun ij x)

end Alongside
end Ground
end
end DiagramForcing

open DiagramForcing.Ground
#print axioms joint_dense
#print axioms Alongside.check
