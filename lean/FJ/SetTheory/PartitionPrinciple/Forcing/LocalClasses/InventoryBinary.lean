import FJ.SetTheory.PartitionPrinciple.Forcing.Queries.Inventory
import FJ.SetTheory.PartitionPrinciple.Forcing.Queries.CompleteQueries
import FJ.SetTheory.PartitionPrinciple.Forcing.Names.OldTables

/-! Carry the checks out of the binary extension on the specified
old alphabet. The quantifier over the alphabet never expands. -/

namespace LocalClasses
open LiftedProbe (Order)
open DiagramForcing DiagramForcing.Ground.Arrays
open Language Tokens
noncomputable section

variable {D I W U P : Type 1} [Order D]

def Language.limit (L : Language D I W) (code : U → W) (row : I → U)
    (e : ∀ i, code (row i) = L.row i) : Language D I U where
  named r w := L.named r (code w)
  same r v w := L.same r (code v) (code w)
  read r w := L.read r (code w)
  domain := L.domain
  row := row
  up h a := L.up h a
  later h a := L.later h a
  canonical := by
    intro r i a
    rw [e]
    exact L.canonical a
  appear := by
    intro r w a
    obtain ⟨s,b,i,c,h⟩ := L.appear a
    exact ⟨s,b,i,c,by rw [e]; exact h⟩
  equal a := L.equal a
  decide u v := L.decide u v

def shrink (E : Grounds P D W I) (code : U → W) : Grounds P D U I where
  lowOut p r w := E.lowOut p r (code w)
  lowIn := E.lowIn
  highOut p r w := E.highOut p r (code w)
  highIn := E.highIn

theorem Language.restrict {L : Language D I W} (code : U → W) (row : I → U)
    (e : ∀ i, code (row i) = L.row i) {E : Grounds P D W I} {active : P → Prop}
    {small : I → Prop} {par out : D → I → Prop}
    (h : L.casesAt small par out (atFirst E active)) :
    (L.limit code row e).casesAt small par out (atFirst (shrink E code) active) := by
  have pull {rel : D → W → I → Prop} {Y : Tokens D I} (b : Checked L.tokens Y rel) :
      Checked (L.limit code row e).tokens Y (fun r w => rel r (code w)) :=
    ⟨fun r w u => b.appears r _ u,fun k => b.names k,
      fun x y a c => b.compare x y a c⟩
  rcases h with h | ⟨x,y⟩ | ⟨x,y⟩
  · exact .inl h
  · exact .inr (.inl ⟨pull x,y⟩)
  exact .inr (.inr ⟨pull x,y⟩)

end
end LocalClasses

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

open ProductName Assemble
namespace Alongside
variable (B : Alongside Z R a Z' R' a' f)
  (s : Grounds (Z.basis B.start).Below (Above q) (Table J κ) I)
  (w : Clauses (Z'.basis B.openAt).Below (Above t) I I)
  {d : Cone D}


structure Keys (R : Rows J κ q) (U : Type 1) where
  list : ListOfTables J κ U
  domain : U
  row : I → U
  agrees : R.stock = list.stock
  same : list.atCode domain = R.domain
  rows : ∀ i, list.atCode (row i) = R.row i

variable {U : Type 1} (K : Keys R U)

def inventory : Inventory I κ U (Marked J κ) (Z.basis B.start).Below
    (Z'.basis B.openAt).Below q t where
  over := B.shift
  list := J.has p
  has := J.has
  par := inParents Z
  out := inOuter Z
  alt := inParents Z'
  fibre := f
  mark := ProductName.mark
  entry u i m := (K.list.atCode u i).holds m
  X := K.domain
  row := K.row
  bits c := c.val
  more c := c.val
  main := shrink (B.mainGraphs s) K.list.atCode
  other := B.otherGraph w


theorem oldIndices (u : B.witnessed s w F) :
    ∃ (L : Language (Above q) I U) (D : Ledger L (Marked J κ)),
      (B.inventory s w K).Passed F L D := by
  obtain ⟨v,z,h⟩ := u
  let T := R.language Z.wide v z
  let L := T.limit K.list.atCode K.row K.rows
  let D : Ledger L (Marked J κ) := {
    X := K.domain
    has r := J.has r.val
    mono := fun l _ i => J.mono l i
    diagram m r := m.dia = r.val
    active m := m.Live F
    clause b i m := (K.list.atCode b i).holds m
    spelling _ _ _ := Iff.rfl
    listed := by
      intro r i
      change _ ↔ _ ∧ Sees F r.val (K.list.atCode K.domain i)
      rw [K.same]
      exact Iff.rfl }
  refine ⟨L,D,rfl,rfl,fun _ => Iff.rfl,fun _ _ _ => Iff.rfl,?_,?_⟩
  · exact ⟨fun _ _ => Iff.rfl,fun m w i hm a r l =>
      Sees.up (show Sees F m.dia (K.list.atCode w i) from ⟨m,rfl,hm,a⟩) l⟩
  exact ⟨h.compatible,h.link,Language.restrict K.list.atCode K.row K.rows h.main,h.other⟩

variable [Cuts κ] (k : Rules Z) (l : Rules Z')

theorem pass (gen : ∀ P, binary (R:=R) (R':=R') k l P → ∃ c, c.Read F ∧ P c)
    (live : a.bits.Read F) (length : DiagramForcing.Ample κ κ)
    (many : DiagramForcing.Ample κ M) :
    Function.Injective F ∧
    ∃ (L : Language (Above q) I U) (D : Ledger L (Marked J κ)),
      (B.inventory (k.mainClauses R B.start) (l.goIn R' B.openAt) K).Passed F L D := by
  obtain ⟨i,h⟩ := B.collect k l gen live length many
  exact ⟨i,B.oldIndices _ _ K h⟩

end Alongside
end Ground
end
end DiagramForcing
#print axioms DiagramForcing.Ground.Alongside.pass
