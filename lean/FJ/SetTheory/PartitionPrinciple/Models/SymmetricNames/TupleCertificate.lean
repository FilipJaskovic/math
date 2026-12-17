import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.Reification
import FJ.SetTheory.PartitionPrinciple.Forcing.Names.NamedReversal

/-! A single ordinary name for the tuple used by Values.finish.
The evaluation theorems quantify over the very same tuple of values.
We do not assume that any old forcing graph is a canonical section. -/
namespace SymmetricTree
open DiagramSelection
noncomputable section

open DiagramForcing Tree

namespace Tree
def Member (v : Pure) : Pure → Prop
  | .node _ _ a => ∃ i, v ≈ₜ a i

theorem Member.respects {a b x y : Pure} (h : a ≈ₜ b) (k : x ≈ₜ y) :
    Member a x → Member b y := by
  cases x with
  | node ι f u =>
    cases y with
    | node α g v =>
      rintro ⟨i,m⟩
      obtain ⟨j,_,e⟩ := (matching.mp k).1 i
      exact ⟨j,h.symm.trans (m.trans e)⟩

end Tree

namespace Dictionary
variable (A : Dictionary) {C : Type 1}

theorem membership (on : C → Prop) (u : Form) (X : (Form.set u).Raw C) (x : u.Val) :
    Member (A.pure u x) (Name.val on (A.name (.set u) X)) ↔
      (Form.set u).eval on X x := by
  have h := A.evaluate on (.set u) X
  constructor
  · intro e
    obtain ⟨i,k⟩ := Member.respects (Eqv.refl _) h e
    have l : x = i.val := A.faithful u k
    exact l.symm ▸ i.property
  intro k
  exact Member.respects (Eqv.refl _) h.symm ⟨⟨x,k⟩,Eqv.refl _⟩

end Dictionary
end
end SymmetricTree

namespace DiagramForcing
open LiftedProbe (Order)
open DiagramSelection
open Ground (Packet)
noncomputable section
open LocalClasses

variable {D I G κ : Type 1} [Order D] [Group G] [Action G I] [Action G D] [OrderedAction G D]
variable {J : Ground D I G} {q : D} {F : I → κ → Bool} {d : Cone D}

open SymmetricTree
namespace ProductName

abbrev block (κ U : Type 1) : Form :=
  .pair (.pair (S κ) (Gph (L κ) κ))
    (.pair (.pair (Many PUnit.{2} U κ) (.pair (S κ) (S κ)))
      (.pair (.pair (Gph (S κ) κ) (Gph (L κ) κ))
        (.pair (Gph (S κ) κ) (.pair (Gph (Many DiagramForcing.Two PUnit.{2} κ) κ) (Gph (L κ) κ)))))

variable {U : Type 1}

def Values.tuple (V : Values (κ → Prop) U) : (block κ U).Val :=
  ((V.X,fun a => V.E a.1 a.2),
   ((⟨PUnit.unit,V.list⟩,(V.parents,V.outer)),
    ((fun a => V.graphs.lowOut a.1 a.2,fun a => V.graphs.lowIn a.1 a.2),
     (fun a => V.graphs.highOut a.1 a.2,
      (fun a => V.graphs.highIn a.1 a.2,fun a => V.graphs.room a.1 a.2)))))

def readTuple (v : (block κ U).Val) : Values (κ → Prop) U where
  X := v.1.1
  E a b := v.1.2 (a,b)
  list := v.2.1.1.data
  parents := v.2.1.2.1
  outer := v.2.1.2.2
  graphs := {
    lowOut a b := v.2.2.1.1 (a,b)
    lowIn a b := v.2.2.1.2 (a,b)
    highOut a b := v.2.2.2.1 (a,b)
    highIn a b := v.2.2.2.2.1 (a,b)
    room a b := v.2.2.2.2.2 (a,b)
  }

theorem readTuple_tuple (v : Values (κ → Prop) U) : readTuple v.tuple = v := rfl

namespace Comparison
variable (T : Comparison D I κ U)

def raw : (block κ U).Raw (Node D I κ) :=
  ((T.X,T.E),((T.oldList,(T.parents,T.outer)),
    ((T.lowOut,T.lowIn),(T.highOut,(T.highIn,T.room)))))

def ordinary (A : Dictionary) : SymmetricTree.Name (Node D I κ) := A.name (block κ U) T.raw

theorem hereditary (A : Dictionary) (h : T.HS J) :
    SymmetricTree.Name.HS (G:=G) J.Fix (T.ordinary A) :=
  A.inherits J.Fix (block κ U) (x:=T.raw)
    ⟨⟨h.X,h.E⟩,⟨h.oldList,h.parents,h.outer⟩,⟨h.lowOut,h.lowIn⟩,h.highOut,h.highIn,h.room⟩

theorem interpretation (A : Dictionary) (F : I → κ → Bool) (d : Cone D) :
    SymmetricTree.Name.val (on F d) (T.ordinary A) ≈ₜ A.pure (block κ U) (T.data F d).tuple :=
  A.evaluate (on F d) (block κ U) T.raw

theorem exact (A : Dictionary) (F : I → κ → Bool) (d : Cone D) (v : Values (κ → Prop) U) :
    SymmetricTree.Name.val (on F d) (T.ordinary A) ≈ₜ A.pure (block κ U) v.tuple ↔
    T.data F d = v := by
  constructor
  · intro h
    exact congrArg readTuple (A.faithful (block κ U) ((T.interpretation A F d).symm.trans h))
  rintro rfl
  exact T.interpretation A F d

end Comparison
end ProductName
end
end DiagramForcing

open DiagramForcing.ProductName.Comparison
#print axioms SymmetricTree.Dictionary.membership
#print axioms hereditary
#print axioms interpretation
#print axioms DiagramForcing.ProductName.Comparison.exact
