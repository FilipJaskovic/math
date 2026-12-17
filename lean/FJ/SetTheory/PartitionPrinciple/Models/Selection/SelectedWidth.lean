import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedGround

/-! The chosen indices include all positions on every selected
diagram. Any small assignment of bits can be included on a
larger full diagram, also covering another specified support. -/

namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable {M N κ : Type 1} [Index M]

open CountableGround.Closure
namespace Setup
variable {spec : Stage M → Prop} {S : Setup M N spec}
namespace Suborder

namespace Frame
variable {R : Frame S}

def Full (t : R.D) := t.val.Full
def Along (p q : R.D) := p.val.Along q.val S.D.A.E
def Edge (t : R.D) (j i : R.I) := t.val.Edge (R.forget j) (R.forget i)

theorem someAt (t : R.D) : ∃ i, R.sites.has t i := by
  obtain ⟨i,u⟩ := (t.val.positions (.inl 1)).mp trivial
  have h : t.val.contains i := ⟨_,u⟩
  exact ⟨R.lift i (inside t h),h⟩

theorem next {t : R.D} (h : Full t) :
    ∃ q : R.D, Along t q ∧ Full q := by
  obtain ⟨w,a,e,u⟩ := R.req.2.2.2.2.1 _ t.ok h
  exact ⟨⟨w,a⟩,e,u⟩

theorem onList (t r : R.D) {J : Type} (h : ShortIndex M J) (v : J → R.Id) :
    ∃ w : R.D, t ≤ w ∧ Full w ∧
      (∀ i, R.sites.has r i → R.sites.has w i) ∧ ∀ b n, R.sites.has w (b,v n) := by
  obtain ⟨w,h,u,m,k,f⟩ := R.req.2.2.2.2.2 _ t.ok _ r.ok J h
    (fun n => (v n).val) (fun n => (v n).property)
  exact ⟨⟨w,h⟩,u,m,fun _ => k _,f⟩

theorem joint (t r : R.D) : ∃ w : R.D, t ≤ w ∧ Full w ∧
    (∀ i, R.sites.has r i → R.sites.has w i) := by
  obtain ⟨i,_⟩ := someAt t
  obtain ⟨w,b,u,v,_⟩ := onList t r ShortIndex.nat (fun _ : Nat => i.2)
  exact ⟨w,b,u,v⟩

theorem wideAt [FitsRows M κ] (R : Frame S) :
    ∀ (d : R.D) (c : Bits R.I κ) (z : Option R.I), ∃ r, d ≤ r ∧ Full r ∧
      (∀ i k b, c.bit i k b → R.sites.has r i) ∧ ∀ i, z = some i → R.sites.has r i := by
  intro d c z
  obtain ⟨i,_⟩ := someAt d
  obtain ⟨J,s,v,w⟩ := c.thin
  let j := z.getD i
  let f n := ((v n).map (fun a => a.1.2)).getD i.2
  let e (n : Option J) : R.Id := n.elim j.2 f
  obtain ⟨r,b,l,_,h⟩ := onList d d s.option.lift e
  refine ⟨r,b,l,?_,?_⟩
  · intro x k y m
    obtain ⟨n,a⟩ := w _ _ _ m
    have : e (some n) = x.2 := by
      change f n = _
      simp [f,a]
    exact (congrArg (R.sites.has r) (Prod.ext rfl this :
      (x.1,e (some n)) = x)).mp (h x.1 (some n))
  intro x u
  subst z
  exact h x.1 none

variable [Capacity M]
variable {U : Setup M N}
theorem wide [FitsRows M κ] (R : Frame U) : R.ground.Wide κ Full := R.wideAt

theorem sizeMarks (R : Frame U) [SmallFrame R] (h : Size M κ) : Size M (Marked R.ground κ) := by
  apply (R.sizeD.prod (R.sizeI.bits h)).via (fun m => (m.dia,m.bits))
  intro m n e
  have t := Prod.mk.inj e
  exact Marked.ext t.1 (fun i k b =>
    iff_of_eq (congrArg (fun z : Bits R.I κ => z.bit i k b) t.2))
end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
#print axioms DiagramStage.Construction.Setup.Suborder.Frame.wide
