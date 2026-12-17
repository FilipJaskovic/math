import FJ.SetTheory.PartitionPrinciple.Forcing.TableAction
import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.SequenceCodes

/-! A local class can have many ground names. Take the union of their
sets of witnessing records before picking any record. -/
namespace DiagramForcing
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open DiagramSelection LocalClasses
noncomputable section

variable {D I G κ : Type 1} [Order D] [Group G] [Action G I] [Action G D] [OrderedAction G D]
variable {J : Ground D I G} {q : D} {g : G} {F F' : I → κ → Bool}

variable {V A M : Type 1} {full : D → Prop}

theorem Bits.ext {a b : Bits V κ} (e : ∀ v k t, a.bit v k t ↔ b.bit v k t) : a = b := by
  have u : a.bit = b.bit := funext fun v => funext fun k => funext fun t => propext (e v k t)
  cases a; cases b; simp_all only

namespace Ground
variable {C : Chart J full V A} {R : Rows J κ q}

structure Chart.Natural (C : Chart J full V A) : Prop where
  all : ∀ (g : G) {d}, full d → full (g • d)
  slots : ∀ (g : G) {d} h k v, g • C.slot d h v = C.slot (g • d) k v
  tags : ∀ (g : G) {d t} l h k, C.tag d t l h =
    C.tag (g • d) (g • t) (OrderedAction.mono g l) k

theorem Chart.Natural.pull_move (n : C.Natural) (g : G) (t : Marked J κ)
    (l : full t.dia) (l' : full (g • t).dia) :
    (g • t).bits.pull (C.inj _ l') = t.bits.pull (C.inj _ l) := by
  apply Bits.ext
  intro v k b
  change (g • t).bit (C.slot (g • t.dia) l' v) k b ↔ t.bit (C.slot _ l v) k b
  rw [← n.slots g l l' v]
  exact Marked.actBit _ _ _ _ _

namespace Rows
variable {r s : Above q} {z : A × V × Bits V κ}

theorem Witness.move (h : J.Fix q g) {t : Marked J κ} {B : Table J κ} {d : D} {i : I}
    (w : R.Witness d B t i) : R.Witness (g • d) (send g B) (g • t) (g • i) := by
  have p := (sent g R.domain t i).mpr w.2.2.1
  have e := w.2.2.2.move g
  rw [R.fixed g h] at p
  rw [R.row_fixed g h] at e
  exact ⟨OrderedAction.mono g w.1,(J.moved g _ _).mpr w.2.1,p,e⟩

theorem SupportsRecord.move (n : C.Natural) (h : J.Fix q g) (u : Translated g F F')
    (e : s.val = g • r.val) {a : R.Rep F r} {b : R.Rep F' s}
    (k : b.val = send g a.val) (l : R.SupportsRecord C F a z) :
    R.SupportsRecord C F' b z := by
  obtain ⟨t,j,v,live,w,rfl⟩ := l
  have j' : full (g • t).dia := n.all g j
  have y : R.Witness s.val b.val (g • t) (C.slot (g • t).dia j' v) := by
    rw [e,k]
    change R.Witness _ _ _ (C.slot (g • t.dia) j' v)
    rw [← n.slots g j j' v]
    exact w.move h
  refine ⟨g • t,j',v,live.move u,y,?_⟩
  unfold record
  rw [n.pull_move g t j j']
  congr 1
  exact (n.tags g w.1 j j').trans (by congr; exact e.symm)


def hasRecord (C : Chart J full V A) (x : R.Classes F r) (z : A × V × Bits V κ) :=
  ∃ a : R.Rep F r, Quotient.mk _ a = x ∧ R.SupportsRecord C F a z

theorem hasRecord.changes (n : C.Natural) (m : R.stock.Stable) (h : J.Fix q g)
    (u : Translated g F F') (e : s.val = g • r.val) {x : R.Classes F r}
    (p : hasRecord (R:=R) C x z) : hasRecord (R:=R) C (relabel m h u e x) z := by
  obtain ⟨a,rfl,w⟩ := p
  exact ⟨⟨_,a.property.move m h u e⟩,rfl,w.move n h u e rfl⟩

theorem options (n : C.Natural) (m : R.stock.Stable) (h : J.Fix q g)
    (u : Translated g F F') (e : s.val = g • r.val) (x : R.Classes F r) :
    hasRecord (R:=R) C (relabel m h u e x) = hasRecord (R:=R) C x := by
  funext z
  apply propext
  refine ⟨?_,hasRecord.changes n m h u e⟩
  intro k
  have d : r.val = Inv.inv g • s.val := by rw [e,cancelAct]
  have a := k.changes n m h.inv u.inv d
  have b : relabel (R:=R) m h.inv u.inv d (relabel m h u e x) = x := by
    induction x using Quotient.inductionOn with | _ x =>
      apply Quotient.sound
      change Same F r.val (send (Inv.inv g) (send g x.val)) x.val
      rw [← sendMul,Group.left_inv,sendIdent]
      exact Same.refl _ _ _
  rwa [b] at a

variable (C R F)
theorem available (wide : Wide J κ full) (res : R.Resolves full F) (x : R.Classes F r) :
    ∃ z, hasRecord (R:=R) C x z := by
  induction x using Quotient.inductionOn with | _ a =>
    obtain ⟨z,h⟩ := R.records C F wide res a
    exact ⟨z,a,rfl,h⟩

def readAt (wide : Wide J κ full) (res : R.Resolves full F) (i : J.Intersections q)
    (sel : Test.Pick (A × V × Bits V κ)) (pack : A × V × Bits V κ → M)
    (inj : Function.Injective pack) : Reading (R.family F i) M where
  code x := pack (sel _ (available F C R wide res x)).val
  inj := by
    intro r x y e
    have eq := inj e
    obtain ⟨a,h,t⟩ := (sel _ (available F C R wide res x)).property
    obtain ⟨b,k,l⟩ := (sel _ (available F C R wide res y)).property
    rw [eq] at t
    exact h.symm.trans ((R.determines C F t l).trans k)


variable {C R F}
variable {H : Type 1} [Group H] [Action H (Above q)] [OrderedAction H (Above q)]

theorem read_move (n : C.Natural) (m : R.stock.Stable) (h : J.Fix q g)
    (u : Translated g F F') (a : H) (e : ∀ d : Above q, (a • d).val = g • d.val)
    (i : J.Intersections q) (wide : Wide J κ full)
    (s₁ : R.Resolves full F) (s₂ : R.Resolves full F')
    (sel : Test.Pick (A × V × Bits V κ)) (pack : A × V × Bits V κ → M)
    (inj : Function.Injective pack) (x : (R.family F i).atD r) :
    (readAt F' C R wide s₂ i sel pack inj).code ((byAction m h u a e i).atR x) =
    (readAt F C R wide s₁ i sel pack inj).code x :=
  congrArg pack (Test.pickEq sel (options n m h u (e r) x) _ _)

end Rows
end Ground
end
end DiagramForcing
#print axioms DiagramForcing.Ground.Rows.read_move
