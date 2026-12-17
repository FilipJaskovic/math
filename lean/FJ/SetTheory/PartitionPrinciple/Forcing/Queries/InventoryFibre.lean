import FJ.SetTheory.PartitionPrinciple.Forcing.Queries.ParentQueries
import FJ.SetTheory.PartitionPrinciple.Forcing.Queries.InventoryDiagram
import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelReadParent

/-! Interpret the names comparing one fibre with the parent set
using only their recorded binary conditions and fixed clauses. -/

namespace DiagramForcing
open LiftedProbe (Order)
open DiagramSelection LocalClasses
open Ground (Above Packet)
open Ground.Arrays Language Tokens Assemble OneFilter
noncomputable section

variable {D I κ W C P P' : Type 1} [Order D] {q t : D}
    {F : I → κ → Bool} {d : Cone D}

namespace Ground.FibreInventory
open ProductName SymmetricTree
universe u
variable (Y : FibreInventory I κ P q)
    {V : Type u} [Material.Language V] [Material.Sets V] [Material.Pairing V]
    {A : Dictionary} {H r i f g w : V}

def first (A : Dictionary) :=
  A.name (Gph (L κ) κ) (Inventory.line Y.bits label Y.forward)
def second (A : Dictionary) :=
  A.name (Gph (L κ) κ) (Inventory.line Y.bits label Y.backward)
def third (A : Dictionary) :=
  A.name (Gph (ProductName.Two κ) κ) (Inventory.line Y.bits two Y.square)

open Material (Displays Entries Read el edge)

theorem internal (seen : d.seen q) (fi : Function.Injective F) (k : Y.Passed F)
    (v : Visible.closed Y.parents)
    (p : Displays A (L κ) (image (unionAt (d.above q) Y.parents) (reads F)) (el H))
    (s : Displays A (L κ) (image (unionAt (d.above q) Y.target) (reads F))
      (fun z => edge r z i))
    (x : Read (Name.val (on F d) (Y.first A)) f)
    (y : Read (Name.val (on F d) (Y.second A)) g)
    (z : Read (Name.val (on F d) (Y.third A)) w) :
    Material.Injection (el H) (fun z => edge r z i) f ∧
    Material.Injection (fun z => edge r z i) (el H) g ∧
    Material.Injection (el (Material.Sets.prod H H)) (el H) w := by
  have a : ∃ r, d.seen r := ⟨_,seen⟩
  have b := ProductName.injective fi
  have sx : Entries A (L κ) (L κ)
      (relation F d (Inventory.line Y.bits label Y.forward)) f :=
    Read.graph (x.change (A.evaluate _ _ _))
  have sy : Entries A (L κ) (L κ)
      (relation F d (Inventory.line Y.bits label Y.backward)) g :=
    Read.graph (y.change (A.evaluate _ _ _))
  have sz : Entries A (ProductName.Two κ) (L κ)
      (relation F d (Inventory.line Y.bits two Y.square)) w :=
    Read.graph (z.change (A.evaluate _ _ _))
  erw [Inventory.line_eval (F:=F) Y.bits label Y.forward a (label_eval a)] at sx
  erw [Inventory.line_eval (F:=F) Y.bits label Y.backward a (label_eval a)] at sy
  have pair : ∀ x : Visible.Pair I,
      (ProductName.Two κ).eval (on F d) (two x) = Visible.pair (reads F) x :=
    fun x => Prod.ext (label_eval a (x.data .lo)) (label_eval a (x.data .hi))
  erw [Inventory.line_eval (F:=F) Y.bits two Y.square a pair] at sz
  refine ⟨sx.injection p s (Visible.singleGraph _ _ b k.1),
    sy.injection s p (Visible.singleGraph _ _ b k.2.1),?_⟩
  exact sz.injection p.square p (Visible.pairGraph _ _ b v k.2.2)

end Ground.FibreInventory
end
end DiagramForcing
#print axioms DiagramForcing.Ground.FibreInventory.internal
