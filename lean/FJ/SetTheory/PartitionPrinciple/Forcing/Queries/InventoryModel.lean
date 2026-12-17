import FJ.SetTheory.PartitionPrinciple.Forcing.Queries.InventoryDiagram
import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelUseTuple

/-! Only two readings of the original product, for membership and for
pairs of labels, accompany the diagram tests. The conclusion is an
internal quotient code in the material structure given by the reads. -/

namespace DiagramForcing
open LiftedProbe (Order)
open DiagramSelection LocalClasses
open Ground (Above Packet)
open Ground.Arrays Language Tokens Assemble OneFilter
noncomputable section

variable {D I κ W C P P' : Type 1} [Order D] {q t : D}
    {F : I → κ → Bool} {d : Cone D}
namespace ProductName

namespace Inventory
open SymmetricTree Tree
universe u
variable {A : Inventory I κ W C P P' q t}
    {T : LocalClasses.Language (Above q) I W} {B : Ledger T C}
    {K : Dictionary} {X E : Pure} {kid : I → Prop}

def hit (A : Inventory I κ W C P P' q t) (F : I → κ → Bool) (d : Cone D) (w : W) (i : I) :=
  ∃ c, on F d (A.mark c) ∧ A.entry w i c

structure Input (A : Inventory I κ W C P P' q t) (K : Dictionary)
    (F : I → κ → Bool) (d : Cone D) (kid : I → Prop) (X E : Pure) : Prop where
  domain : ∀ i, A.hit F d A.X i ↔ kid i ∧ Member (K.pure (L κ) (reads F i)) X
  rows : ∀ i j, A.hit F d (A.row i) j ↔
    (kid i ∧ kid j) ∧ Material.readsGraph K (L κ) (L κ) E (reads F i) (reads F j)

theorem column_read (A : Inventory I κ W C P P' q t) (s : ∃ r, d.seen r) (w : W)
    (x : κ → Prop) :
    (S κ).eval (on F d) (A.column w) x ↔ ∃ i, reads F i = x ∧ A.hit F d w i := by
  refine Form.build_eval _ _ |>.trans ?_
  constructor
  · rintro ⟨m,i,h,r,b⟩
    exact ⟨i,(label_eval s i).symm.trans b,m,h,r⟩
  rintro ⟨i,rfl,p,e,r⟩
  exact ⟨p,i,e,r,label_eval s i⟩

theorem rows_read (A : Inventory I κ W C P P' q t) (s : ∃ r, d.seen r)
    (y z : κ → Prop) :
    relation (u:=L κ) F d A.rows y z ↔
    ∃ i j, reads F i = y ∧ reads F j = z ∧ A.hit F d (A.row i) j := by
  refine Form.build_eval _ _ |>.trans ?_
  constructor
  · rintro ⟨p,⟨i,j⟩,c,r,k⟩
    change ((L κ).eval (on F d) (label i),(L κ).eval (on F d) (label j)) = (y,z) at k
    rw [label_eval s,label_eval s] at k
    exact ⟨i,j,(Prod.mk.inj k).1,(Prod.mk.inj k).2,p,c,r⟩
  rintro ⟨i,j,rfl,rfl,p,c,r⟩
  exact ⟨p,(i,j),c,r,Prod.ext (label_eval s _) (label_eval s _)⟩

namespace Input
variable (m : A.Input K F d kid X E) (s : ∃ r, d.seen r)
include m s

theorem first : (A.terms.data F d).X =
    fun x => image kid (reads F) x ∧ Member (K.pure (L κ) x) X := by
  funext x
  apply propext
  refine (A.column_read s _ _).trans ?_
  constructor
  · rintro ⟨i,rfl,a⟩
    obtain ⟨u,v⟩ := (m.domain _).mp a
    exact ⟨⟨i,u,rfl⟩,v⟩
  rintro ⟨⟨i,h,rfl⟩,a⟩
  exact ⟨i,rfl,(m.domain _).mpr ⟨h,a⟩⟩

theorem second : (A.terms.data F d).E =
    fun x y => (image kid (reads F) x ∧ image kid (reads F) y) ∧
      Material.readsGraph K (L κ) (L κ) E x y := by
  funext x y
  apply propext
  refine (A.rows_read s _ _).trans ?_
  constructor
  · rintro ⟨i,j,rfl,rfl,a⟩
    obtain ⟨⟨u,v⟩,b⟩ := (m.rows i j).mp a
    exact ⟨⟨⟨i,u,rfl⟩,⟨j,v,rfl⟩⟩,b⟩
  rintro ⟨⟨⟨i,u,rfl⟩,⟨j,v,rfl⟩⟩,b⟩
  exact ⟨i,j,rfl,rfl,(m.rows i j).mpr ⟨⟨u,v⟩,b⟩⟩

end Input


open Material (Read Displays el)
variable {V : Type u} [Material.Language V] [Material.Sets V] [Material.Pairing V]
  {x e h a l u : V}

theorem internal (m : A.Input K F d kid X E) (b : A.Passed F T B)
    (seen : d.seen t) (g : generic T A.has t d) (fi : Function.Injective F)
    (labels : Displays K (L κ) (image kid (reads F)) (el h))
    (xv : Read X x) (ev : Read E e) (sub : Material.sub x h) (part : Material.Partition x e)
    (ord : Material.Indexing K (Subtype A.list) a l) (tags : Material.Tags K V)
    (tr : Read (Name.val (on F d) (A.terms.ordinary K)) u) :
    ∃ j, Material.Codes x e j := by
  have s : ∃ r, d.seen r := ⟨_,seen⟩
  have r : Material.Internal V (K.pure (block κ (Subtype A.list)) (A.terms.data F d).tuple) :=
    ⟨u,tr.change (A.terms.interpretation K F d)⟩
  apply r.tuple.codes part ord tags _ _ (b.correct seen g fi)
  · rw [m.first s]
    exact labels.restrict sub xv
  rw [m.second s]
  exact labels.relation sub part ev

end Inventory
end ProductName
end
end DiagramForcing

#print axioms DiagramForcing.ProductName.Inventory.internal
