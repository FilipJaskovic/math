import FJ.SetTheory.PartitionPrinciple.Diagrams.WordIntervals

/-!
Package the two endpoints with a normal word. This allows comparisons
of arrows whose endpoints are known to agree only by proof. All
composition facts here are consequences of the word operators.
-/
namespace ProbeWords
open Alphabet Word

structure Segment (X : Type 1) [Alphabet X] [Laws X] where
  left : X
  right : X
  arrow : Arrow left right

namespace Segment
noncomputable section
variable {X Y Z : Type 1} [Alphabet X] [Alphabet Y] [Alphabet Z] [Laws X] [Laws Y] [Laws Z]
  {a b c d e r s : Segment X}

def size (a : Segment X) := len a.arrow.val

theorem ext {p q : Segment X} (l : p.left = q.left) (r : p.right = q.right)
    (h : HEq p.arrow.val q.arrow.val) : p = q := by
  cases p; cases q
  cases l; cases r
  congr 1
  exact Subtype.ext (eq_of_heq h)

def cat {x y z : X} (f : Arrow x y) (g : Arrow y z) : Segment X := ⟨x,z,Arrow.mul f g⟩

inductive Link : Segment X → Segment X → Segment X → Prop where
  | join {x y z : X} (f : Arrow x y) (g : Arrow y z) :
      Link ⟨x,y,f⟩ ⟨y,z,g⟩ (cat f g)

def first (x : X) : Segment X := ⟨x,x,Arrow.id x⟩

def Below (a b : Segment X) := ∃ c, Link a c b

theorem connect (h : a.right = b.left) : ∃ c, Link a b c := by
  cases a; cases b; cases h
  exact ⟨_,Link.join _ _⟩

namespace Link

theorem mid (h : Link a b c) : a.right = b.left := by cases h; rfl
theorem start (h : Link a b c) : c.left = a.left := by cases h; rfl
theorem stop (h : Link a b c) : c.right = b.right := by cases h; rfl
theorem left (h : Link a b c) : Below a c := ⟨_,h⟩

theorem atStart (a : Segment X) : Link (first a.left) a a := by
  cases a with
  | mk x y f =>
    have k := Link.join (Arrow.id x) f
    unfold cat at k
    rw [Arrow.idMul] at k
    exact k

theorem atEnd (a : Segment X) : Link a (first a.right) a := by
  cases a with
  | mk x y f =>
    have k := Link.join f (Arrow.id y)
    unfold cat at k
    rw [Arrow.mulId] at k
    exact k

theorem unique (h : Link a b c) (k : Link a b d) : c = d := by
  cases h; cases k; rfl

theorem cancel (h : Link a b c) (k : Link a d c) : b = d := by
  have e : b.right = d.right := h.stop.symm.trans k.stop
  cases h with
  | @join x y z f g =>
    cases d with
    | mk p t u =>
      have v : y = p := k.mid
      change z = t at e
      subst p; subst t
      have eq := k.unique (Link.join f u)
      have h' : Arrow.mul f g = Arrow.mul f u :=
        eq_of_heq (Segment.mk.inj eq).2.2
      cases Arrow.cancel h'
      rfl

theorem associate (h : Link a b c) (k : Link b d e) (a' : Link c d r)
    (b' : Link a e s) : r = s := by
  cases h with
  | join f g =>
    cases k with
    | join _ l =>
      have m := a'.unique (Link.join (Arrow.mul f g) l)
      have n := b'.unique (Link.join f (Arrow.mul g l))
      rw [m,n,cat,cat,Arrow.assoc]

theorem lenOld (h : Link a b c) (o : a.size = 0) : c.size = b.size := by
  cases h with
  | join f g =>
    change len (run f.val g.val) = len g.val
    change len f.val = 0 at o
    cases f with
    | mk w _ =>
      cases w with
      | last j => exact lenPre j _
      | more => contradiction
end Link

theorem refl (a : Segment X) : Below a a := (Link.atEnd _).left

theorem trans (h : Below a b) (k : Below b c) : Below a c := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  obtain ⟨r,hr⟩ := connect (hp.stop.symm.trans hq.mid)
  obtain ⟨s,hs⟩ := connect (hp.mid.trans hr.start.symm)
  exact (hp.associate hr hq hs).symm ▸ hs.left

theorem start (h : Below a b) : b.left = a.left :=
  let ⟨_,p⟩ := h; p.start

theorem ends [LE X] [LetterRules X] (h : Below a b) : a.right ≤ b.right := by
  obtain ⟨t,p⟩ := h
  rw [p.mid,p.stop]
  exact steps t.arrow.val

variable (F : Change X Y)
def change (a : Segment X) : Segment Y :=
  ⟨F.obj a.left,F.obj a.right,⟨F.map a.arrow.val,F.mapNormal _⟩⟩

theorem changeAfter (G : Change Y Z) (a : Segment X) :
    (a.change F).change G = a.change (F.thenMap G) :=
  ext rfl rfl (heq_of_eq (F.mapTwice G _))

theorem changeId (a : Segment X) : a.change (Change.id X) = a :=
  ext rfl rfl (heq_of_eq ((Change.mapId _).trans a.arrow.property))

theorem changeLen (a : Segment X) : (a.change F).size ≤ a.size := F.nonincrease _

theorem Link.map (h : Link a b c) : Link (a.change F) (b.change F) (c.change F) := by
  cases h with
  | join f g =>
    have e : (cat f g).change F =
        cat (⟨_,F.mapNormal f.val⟩ : Arrow (F.obj _) (F.obj _))
          (⟨_,F.mapNormal g.val⟩ : Arrow (F.obj _) (F.obj _)) :=
      ext rfl rfl (heq_of_eq (F.mapRun f.val g.val))
    rw [e]
    exact Link.join _ _

theorem changeBelow (h : Below a b) : Below (a.change F) (b.change F) :=
  let ⟨_,p⟩ := h; (p.map F).left


variable [LE Y] [LetterRules Y]

theorem changeEq {F : Change X Y} (k : F.Exact)
    (e : a.change F = b.change F) : a = b := by
  have l := k.inject (congrArg left e)
  have r := k.inject (congrArg right e)
  cases a with
  | mk x y w =>
    cases b with
    | mk p q t =>
      cases l; cases r
      have eq := eq_of_heq (Segment.mk.inj e).2.2
      exact ext rfl rfl (heq_of_eq (k.faithful w.property t.property (congrArg Subtype.val eq)))

theorem changeAll {F : Change X Y} (k : F.Exact) {x y : X}
    (b : Segment Y) (l : F.obj x = b.left) (r : F.obj y = b.right) :
    ∃ a : Segment X, a.left = x ∧ a.right = y ∧ a.change F = b := by
  cases b with
  | mk p q h =>
    change _ = p at l
    change _ = q at r
    subst p; subst q
    obtain ⟨w,n,e⟩ := k.full h.property
    exact ⟨⟨x,y,⟨w,n⟩⟩,rfl,rfl,ext rfl rfl (heq_of_eq e)⟩

theorem changeLength {F : Change X Y} (k : F.Exact) (a : Segment X) :
    (a.change F).size = a.size := k.length a.arrow.property

end
end Segment
end ProbeWords

namespace LiftedIntervals
open HorizontalProbe LiftedProbe ProbeWords
open scoped LiftedLetters
attribute [local instance] mode

variable {P H : Type 1} [Monoid H] [Step H] [Bands H] [Data P H] [Original P H] [Plan P H]
  {d e g : H}

abbrev Span (P : Type 1) [Data P H] [Original P H] [Plan P H] (d : H) :=
  Segment (Cut P d)

namespace Span
variable {a b : Span P d}

theorem loop (a : Span P d) (e : a.left = a.right) : a = Segment.first a.left := by
  cases a with
  | mk x y w =>
    change x = y at e
    subst y
    cases w with
    | mk w n =>
      cases w with
      | last f =>
        have h : f = Alphabet.unit x := only f
        subst f; rfl
      | more p t =>
        have k := steps t
        obtain ⟨s,l,v⟩ := Shift.typed p
        have back : x.val * s ≤ x.val := Order.trans (leOfEq v) k
        have m := HorizontalWords.smaller back
        have old : Step.prior (1 : H) := by
          rw [←Original.horId (P := P)]
          exact Original.oldStep _
        exact False.elim ((start s).notOld l (m.symm ▸ old))

theorem atSame (h : a.Below b) (e : a.right = b.right) : a = b := by
  obtain ⟨t,k⟩ := h
  have f := loop t (k.mid.symm.trans (e.trans k.stop))
  have m := k.mid
  rw [f,←m] at k
  exact (Segment.Link.atEnd _).unique k

theorem twice (u : Shift d e) (v : Shift e g) (a : Span P d) :
    (a.change (u.change P)).change (v.change P) = a.change ((u.after v).change P) := by
  rw [Segment.changeAfter,←Shift.changeAfter]

theorem same (a : Span P d) : a.change ((Shift.same d).change P) = a := by
  rw [Shift.changeId, Segment.changeId]

end Span
end LiftedIntervals
