import FJ.SetTheory.PartitionPrinciple.Forcing.Names.NamedReversal

/-! A product name with explicit indices for every old set of clauses.
W is the original set of table codes, C the original marked conditions.
P and P' index the binary clauses at the two different supports. -/

namespace DiagramForcing
open LiftedProbe (Order)
open DiagramSelection LocalClasses
open Ground (Above Packet)
open Ground.Arrays Language Tokens Assemble OneFilter
noncomputable section

variable {D I κ W C P P' : Type 1} [Order D] {q t : D}
    {F : I → κ → Bool} {d : Cone D}
namespace ProductName


structure Inventory (I κ W C P P' : Type 1) (q t : D) where
  over : q ≤ t
  list : I → Prop
  has : D → I → Prop
  par : Above q → I → Prop
  out : Above q → I → Prop
  alt : Above t → I → Prop
  fibre : Above t → I → Prop
  mark : C → Node D I κ
  entry : W → I → C → Prop
  X : W
  row : I → W
  bits : P → Bits I κ
  more : P' → Bits I κ
  main : Grounds P (Above q) W I
  other : Clauses P' (Above t) I I

namespace Inventory
variable (A : Inventory I κ W C P P' q t)

def column (w : W) : (S κ).Raw (Node D I κ) :=
  (L κ).build A.mark (fun m i => A.entry w i m) label

def rows : (Gph (L κ) κ).Raw (Node D I κ) :=
  (Two κ).build A.mark (fun m z => A.entry (A.row z.1) z.2 m)
    (fun z : I × I => (label z.1,label z.2))

def line {X : Type 1} {u : Form} (b : P → Bits I κ) (name : X → u.Raw (Node D I κ))
    (E : Clauses P (Above q) X I) : (Gph u κ).Raw (Node D I κ) :=
  (Form.pair u (L κ)).build (fun p : P × Above q => ⟨b p.1,p.2.val⟩)
    (fun p w => E p.1 p.2 w.1 w.2) (fun w : X × I => (name w.1,label w.2))

def terms : Comparison D I κ (Subtype A.list) where
  X := A.column A.X
  E := A.rows
  oldList := ⟨PUnit.unit,fun i => label i.val⟩
  parents := region A.par
  outer := region A.out
  lowOut := line A.bits A.column A.main.lowOut
  lowIn := line A.bits label A.main.lowIn
  highOut := line A.bits A.column A.main.highOut
  highIn := line A.bits many A.main.highIn
  room := line A.more label A.other

/-- In the binary extension the record is indexed by precisely the
old sets above. Its diagram tests are formed in that extension. -/
structure Passed (F : I → κ → Bool) (T : LocalClasses.Language (Above q) I W)
    (B : Ledger T C) : Prop where
  x : B.X = A.X
  rows : T.row = A.row
  binary : ∀ c, B.active c ↔ (A.mark c).bits.Read F
  table : ∀ w i c, B.clause w i c ↔ A.entry w i c
  literal : B.Spelling (fun c => (A.mark c).dia)
  record : Recorded T A.has t B A.over A.list A.par A.out A.alt A.fibre A.main A.other
    (fun p => (A.bits p).Read F) (fun p => (A.more p).Read F)

end Inventory
end ProductName
end
end DiagramForcing
