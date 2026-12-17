import FJ.SetTheory.PartitionPrinciple.Diagrams.Lifts.Positions

/-!
Composition of lifted positions. A right factor is read from a
suffix at the translated root, with uniqueness by cancellation.
-/
namespace LiftedIntervals
open HorizontalProbe LiftedProbe ProbeWords DiagramAlignments
open Monoid
open Order (trans)
open scoped LiftedLetters
attribute [local instance] mode
noncomputable section

variable {P H : Type 1} [Monoid H] [Step H] [Bands H] [Data P H] [Original P H] [Plan P H]
  {d e g x y : H}

namespace Position
variable {p q r s t u : Position P H}

/-- The third position is the result at the specified joint root. -/
structure Joins (p q r : Position P H) : Prop where
  fits : p.root ≤ p.endpt*q.root
  root : r.root = p.endpt*q.root
  pieces : Segment.Link (p.widen (trans fits (leOfEq root.symm)))
    (q.draw (leOfEq root.symm)) r.arc

theorem product (p q : Position P H) (h : p.root ≤ p.endpt*q.root) :
    ∃ r, Joins p q r := by
  have l : (p.widen h).right = (q.draw (show p.endpt*q.root ≤ p.endpt*q.root from Order.rfl)).left :=
    Cut.ext ((widenEnd h).trans (drawStart _).symm)
  obtain ⟨w,m⟩ := Segment.connect l
  have start : w.left.val = 1 := (congrArg Cut.val m.start).trans (widenStart h)
  exact ⟨⟨_,w,start⟩,h,rfl,m⟩

theorem drawCong {h : x*p.root ≤ d} {k : y*p.root ≤ d} (eq : x = y) :
    p.draw h = p.draw k := by subst y; rfl

namespace Joins
theorem ends (h : Joins p q r) : r.endpt = p.endpt*q.endpt :=
  congrArg Cut.val h.pieces.stop

theorem up (h : Joins p q r) : p.root ≤ r.root := trans h.fits (leOfEq h.root.symm)
theorem left (h : Joins p q r) : p ≤ r := ⟨h.up,h.pieces.left⟩

theorem widenLink (h : Joins p q r) (l : r.root ≤ d) :
    Segment.Link (p.widen (trans h.up l)) (q.draw (trans (leOfEq h.root.symm) l)) (r.widen l) := by
  have k := h.pieces.map ((Shift.up l).change P)
  rw [twice,drawWiden] at k
  exact k

theorem drawLink (h : Joins p q r) (l : x*r.root ≤ d) :
    Segment.Link (p.draw (trans ((cancelLe x).mpr h.up) l))
      (q.draw (trans (leOfEq (assoc x p.endpt _))
        (trans ((cancelLe x).mpr (leOfEq h.root.symm)) l))) (r.draw l) := by
  have k := h.pieces.map ((⟨x,l⟩ : Shift r.root d).change P)
  rw [widenDraw,drawTwice] at k
  exact k

theorem unique (h : Joins p q r) (k : Joins p q s) : r = s := by
  have w := h.root.trans k.root.symm
  exact ext w ((h.widenLink (leOfEq w)).unique k.pieces)

theorem cancel (h : Joins p q r) (k : Joins p t r) : q = t :=
  eqDraw h.root.symm k.root.symm (h.pieces.cancel k.pieces)

theorem old (h : Joins p q r) (a : p.arc.size = 0) : r.arc.size = q.arc.size := by
  have k := h.pieces.lenOld (Nat.eq_zero_of_le_zero (Nat.le_trans (widenLen h.up) (Nat.le_of_eq a)))
  exact k.trans (drawLen _ h.root.symm)

theorem assocLink (a : Joins p q r) (b : Joins q s t) (c : Joins p t u) :
    Joins r s u := by
  have ur : u.root = r.endpt*s.root := by rw [c.root,a.ends,b.root,assoc]
  have rf : r.root ≤ r.endpt*s.root := by
    rw [a.root,a.ends,assoc]
    exact (cancelLe _).mpr b.fits
  have ru := trans rf (leOfEq ur.symm)
  have a' := a.widenLink ru
  have b' := b.drawLink (leOfEq c.root.symm)
  obtain ⟨x,l⟩ := Segment.connect (a'.stop.trans b'.mid)
  have e := a'.associate b' l c.pieces
  rw [e] at l
  refine ⟨rf,ur,?_⟩
  rw [show s.draw (leOfEq ur.symm) =
      s.draw (trans (leOfEq (assoc p.endpt q.endpt _))
        (trans ((cancelLe p.endpt).mpr (leOfEq b.root.symm)) (leOfEq c.root.symm))) from
      ?_]
  · exact l
  exact drawCong a.ends

end Joins


theorem suffix (h : p ≤ r) : ∃ q, Joins p q r := by
  obtain ⟨a,j⟩ := Prefix.inside h
  have l : a.left.val = p.endpt := (congrArg Cut.val j.mid.symm).trans (widenEnd _)
  obtain ⟨q,k,e⟩ := readAt a l
  refine ⟨q,trans (prior h) (leOfEq k.symm),k.symm,?_⟩
  rw [e]
  exact j

theorem Joins.order (m : Joins p q r) (n : Joins p t u) : r ≤ u ↔ q ≤ t := by
  constructor
  · intro h
    obtain ⟨w,k⟩ := suffix h
    have fit : q.root ≤ q.endpt*w.root := by
      apply (cancelLe p.endpt).mp
      rw [←m.root,←assoc,←m.ends]
      exact k.fits
    obtain ⟨v,a⟩ := product q w fit
    have f : p.root ≤ p.endpt*v.root :=
      trans m.fits ((cancelLe _).mpr a.up)
    obtain ⟨b,c⟩ := product p v f
    have e := k.unique (m.assocLink a c)
    subst b
    exact (n.cancel c) ▸ a.left
  · intro h
    obtain ⟨_,k⟩ := suffix h
    exact (m.assocLink k n).left

theorem Joins.sameFirst (h : p ≤ q) (e : q.endpt = p.endpt)
    (a : Joins p s r) (b : Joins q s t) : r = t := by
  have m : t.root = p.endpt*s.root := b.root.trans (congrArg (· * s.root) e)
  apply a.unique
  refine ⟨a.fits,m,?_⟩
  have k := twice (prior h) b.up
  rw [Prefix.sameEnd h e] at k
  rw [←k,drawCong (h := leOfEq m.symm) (k := leOfEq b.root.symm) e.symm]
  exact b.pieces

open Classical in
instance : Mul (Position P H) where
  mul p q := if h : p.root ≤ p.endpt*q.root then Classical.choose (product p q h) else p

theorem multiply (h : p.root ≤ p.endpt*q.root) : Joins p q (p*q) := by
  classical
  change Joins p q (if l : p.root ≤ p.endpt*q.root then
    Classical.choose (product p q l) else p)
  rw [dif_pos h]
  exact Classical.choose_spec _

theorem Joins.value (k : Joins p q r) : r = p*q := k.unique (multiply k.fits)

theorem assocFit (a : p.root ≤ p.endpt*q.root) (b : q.root ≤ q.endpt*s.root)
    (c : p.root ≤ p.endpt*(q*s).root) :
    (p*q).root ≤ (p*q).endpt*s.root ∧ (p*q)*s = p*(q*s) :=
  let k := (multiply a).assocLink (multiply b) (multiply c)
  ⟨k.fits,k.value.symm⟩

end Position
end
end LiftedIntervals
#print axioms LiftedIntervals.Position.Joins.order
#print axioms LiftedIntervals.Position.assocFit
