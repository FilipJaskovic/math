import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelListChoice
import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelReadPacket

/-! The ten entries of the evaluated ordinary name. Its last
five entries are relations with three different domain types. -/
namespace Material
open SymmetricTree
open Language Sets
universe u
variable {V : Type u} [Language V] [Sets V]
open DiagramForcing
open ProductName
variable [Pairing V] {A : Dictionary} {E κ : Type 1}

def Internal (V : Type u) [Language V] (p : Pure) := ∃ x : V, Read p x
def Tags (A : Dictionary) (V : Type u) [Language V] :=
  Internal V ((A PUnit.{2}).code PUnit.unit) ∧ ∀ t : DiagramForcing.Two, Internal V ((A DiagramForcing.Two).code t)

namespace Internal

theorem fst {a b : Form} {x : (Form.pair a b).Val}
    (h : Internal V (A.pure (.pair a b) x)) : Internal V (A.pure a x.1) := by
  obtain ⟨_,v⟩ := h
  obtain ⟨u,_,s,_,_⟩ := Read.coords (p:=A.pure a x.1) (q:=A.pure b x.2) v
  exact ⟨u,s⟩

theorem snd {a b : Form} {x : (Form.pair a b).Val}
    (h : Internal V (A.pure (.pair a b) x)) : Internal V (A.pure b x.2) := by
  obtain ⟨_,v⟩ := h
  obtain ⟨_,t,_,c,_⟩ := Read.coords (p:=A.pure a x.1) (q:=A.pure b x.2) v
  exact ⟨t,c⟩

theorem list {K : Type 1} {a : Form} {t : (Form.packet K E a).Val}
    (h : Internal V (A.pure (.packet K E a) t)) : Internal V (enumerate A a t.data) := by
  obtain ⟨_,v⟩ := h
  obtain ⟨_,y,_,w,_⟩ := Read.coords (p:=(A K).code t.tag) (q:=enumerate A a t.data) v
  exact ⟨y,w⟩

theorem graph {a b : Form} {R : a.Val → b.Val → Prop}
    (h : Internal V (typedGraph A a b R)) : ∃ r : V, Entries A a b R r := by
  obtain ⟨x,v⟩ := h
  exact ⟨x,v.graph⟩

end Internal

variable {v : Values (κ → Prop) E} {d e : V}

/-- All parts needed after the interpretation. None is chosen on
a varying class or a family indexed by a set of labels. -/
structure Tuple (A : Dictionary) (v : Values (κ → Prop) E) (V : Type u) [Language V] : Prop where
  list : Internal V (enumerate A (L κ) v.list)
  parents : Internal V (A.pure (S κ) v.parents)
  outer : Internal V (A.pure (S κ) v.outer)
  lowOut : Internal V (typedGraph A (S κ) (L κ) v.graphs.lowOut)
  lowIn : Internal V (typedGraph A (L κ) (L κ) v.graphs.lowIn)
  highOut : Internal V (typedGraph A (S κ) (L κ) v.graphs.highOut)
  highIn : Internal V (typedGraph A (Many DiagramForcing.Two PUnit.{2} κ) (L κ) v.graphs.highIn)
  room : Internal V (typedGraph A (L κ) (L κ) v.graphs.room)

theorem Internal.tuple (h : Internal V (A.pure (block κ E) v.tuple)) : Tuple A v V := by
  have data := h.snd.fst
  have g := h.snd.snd
  exact ⟨data.fst.list,data.snd.fst,data.snd.snd,g.fst.fst,g.fst.snd,
    g.snd.fst,g.snd.snd.fst,g.snd.snd.snd⟩

end Material
#print axioms Material.Internal.tuple
