import FJ.SetTheory.PartitionPrinciple.Forcing.Queries.Inventory

/-! Evaluation after diagram forcing. No type of arrays, table
predicates or permutations is needed as an index of the old data. -/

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
variable {A : Inventory I κ W C P P' q t}
    {T : LocalClasses.Language (Above q) I W} {B : Ledger T C}

theorem line_eval {u : Form} (b : P → Bits I κ) (name : W → u.Raw (Node D I κ))
    (E : Clauses P (Above q) W I) (x : ∃ r, d.seen r) {f : W → u.Val}
    (e : ∀ w, u.eval (on F d) (name w) = f w) :
    relation F d (line b name E) =
      E.denotation (fun c => (b c).Read F) (d.above q) f (reads F) := by
  funext y z
  apply propext
  refine Form.build_eval _ _ |>.trans ?_
  constructor
  · rintro ⟨⟨p,r⟩,⟨w,i⟩,⟨h,a⟩,g,k⟩
    change (u.eval (on F d) (name w),(L κ).eval (on F d) (label i)) = (y,z) at k
    rw [e,label_eval x] at k
    exact ⟨p,r,w,i,h,a,g,Prod.mk.inj k⟩
  rintro ⟨p,r,w,i,h,a,g,rfl,rfl⟩
  exact ⟨(p,r),(w,i),⟨h,a⟩,g,Prod.ext (e w) (label_eval x i)⟩

namespace Passed
variable (a : A.Passed F T B) (s : ∃ r, d.seen r)
include a s

theorem column_eval (w : W) :
    (S κ).eval (on F d) (A.column w) =
      B.all (fun c => (A.mark c).dia) d (reads F) w := by
  funext z
  apply propext
  refine Form.build_eval _ _ |>.trans ?_
  constructor
  · rintro ⟨m,i,⟨h,k⟩,r,b⟩
    exact ⟨m,i,k,(a.binary m).mpr h,(a.table ..).mpr r,(label_eval s i).symm.trans b⟩
  rintro ⟨m,i,h,k,r,b⟩
  exact ⟨m,i,⟨(a.binary m).mp k,h⟩,(a.table ..).mp r,(label_eval s i).trans b⟩

theorem rows_eval :
    relation (u:=L κ) F d A.rows = B.allRows (fun c => (A.mark c).dia) d (reads F) := by
  funext y z
  apply propext
  refine Form.build_eval _ _ |>.trans ?_
  unfold Ledger.allRows
  rw [a.rows]
  constructor
  · rintro ⟨p,⟨i,j⟩,⟨c,v⟩,r,k⟩
    change ((L κ).eval (on F d) (label i),(L κ).eval (on F d) (label j)) = (y,z) at k
    rw [label_eval s,label_eval s] at k
    exact ⟨i,(Prod.mk.inj k).1,p,j,v,(a.binary p).mpr c,(a.table ..).mpr r,(Prod.mk.inj k).2⟩
  rintro ⟨i,rfl,p,j,v,c,r,rfl⟩
  exact ⟨p,(i,j),⟨(a.binary p).mp c,v⟩,(a.table ..).mp r,
    Prod.ext (label_eval s _) (label_eval s _)⟩


theorem graphs :
    A.terms.graphs F d = atSecond A.main A.other
      (fun p => (A.bits p).Read F) (fun p => (A.more p).Read F)
      (d.above q) (d.above t) (reads F)
      (B.all (fun c => (A.mark c).dia) d (reads F)) := by
  unfold Comparison.graphs terms atSecond
  dsimp only
  rw [line_eval _ _ _ s (a.column_eval s),line_eval _ _ _ s (label_eval s),
    line_eval _ _ _ s (a.column_eval s),line_eval _ _ _ s (f:=decoded F)
    (by intro a; apply Packet.ext; exact rfl; intro j; exact label_eval s _),line_eval _ _ _ s (label_eval s)]
  rfl

omit s in
theorem correct (h : d.seen t) (g : generic T A.has t d)
    (fi : Function.Injective F) : A.terms.correct F d := by
  have seen : ∃ r, d.seen r := ⟨_,h⟩
  have listed : A.terms.listed F d = image A.list (reads F) := by
    funext z
    apply propext
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i.val,i.property,(label_eval seen i.val).symm⟩
    rintro ⟨i,u,rfl⟩
    exact ⟨⟨i,u⟩,label_eval seen i⟩
  have k := B.conclusion _ d _ a.record a.literal h g (ProductName.injective fi)
  unfold Comparison.correct
  rw [a.graphs seen,listed]
  dsimp only [terms]
  rw [a.rows_eval seen,a.column_eval seen,← a.x,region_eval seen,region_eval seen]
  exact k

end Passed
end Inventory
end ProductName
end
end DiagramForcing

#print axioms DiagramForcing.ProductName.Inventory.Passed.correct
