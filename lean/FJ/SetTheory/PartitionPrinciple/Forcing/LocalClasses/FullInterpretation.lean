import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.OneFilter

/-! The literal table name ranges over all product conditions, even
when we use it on a cone. Its value there agrees with the value
computed just on the cone. -/
namespace LocalClasses
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open DiagramSelection DiagramForcing
open DiagramForcing.Ground (Above)
noncomputable section

variable {D I W C P P' A : Type 1} [Order D] {q t : D}

namespace Ledger

variable {L : Language (Above q) I W} (B : Ledger L C)
  (atD : C → D)
  (d : Cone D) (f : I → A)

def all (w : W) (z : A) :=
  ∃ m i, d.seen (atD m) ∧ B.active m ∧ B.clause w i m ∧ f i = z

def allRows (y z : A) := ∃ i, f i = y ∧ B.all atD d f (L.row i) z

/-- The assertion is bounded, so it can be passed on to the
extension even if the sets of sequences have changed. -/
structure Spelling : Prop where
  identifies : ∀ m r, B.diagram m r ↔ atD m = r.val
  lift : ∀ m w i, B.active m → B.clause w i m → ∀ s : Above q,
    atD m ≤ s.val → L.read s w i

theorem lifted (k : B.Spelling atD) (l : q ≤ t) (seen : d.seen t) :
    B.evaluation (d.above q) f = B.all atD d f := by
  funext w z
  apply propext
  constructor
  · rintro ⟨m,r,i,u,x,v,y,h⟩
    exact ⟨m,i,(k.identifies m r |>.mp x).symm ▸ (show d.seen r.val from u),v,y,h⟩
  rintro ⟨m,i,u,v,y,h⟩
  obtain ⟨r,s,a,b⟩ := d.common _ _ seen u
  let g : Above q := ⟨r,trans l a⟩
  obtain ⟨n,x,e,c⟩ := (B.spelling g w i).mp (k.lift m w i v y g b)
  exact ⟨n,g,i,s,x,e,c,h⟩

open OneFilter DiagramForcing.Ground.Arrays Language Tokens Assemble
variable {small : I → Prop} {par out : Above q → I → Prop} {alt fibre : Above t → I → Prop}
  {b : Grounds P (Above q) W I} {a : Clauses P' (Above t) I I}
  {active : P → Prop} {active' : P' → Prop}
  {has : D → I → Prop} {e : q ≤ t}

theorem conclusion (s : Recorded L has t B e small par out alt fibre b a active active')
    (k : B.Spelling atD) (h : d.seen t) (g : generic L has t d) (fi : Function.Injective f) :
    let U := d.above q
    let y := atSecond b a active active' U (d.above t) f (B.all atD d f)
    let first := image (unionAt U par) f
    let rest := image (unionAt U out) f
    y.certificate (B.all atD d f B.X) (B.allRows atD d f) (image small f) first rest ∧
      ∀ z, rest z → ¬ first z := by
  have v := s.use d h g f fi
  dsimp only at v
  unfold Ledger.related at v
  rw [lifted B atD d f k e h] at v
  exact v

end Ledger
end
end LocalClasses


namespace DiagramForcing
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open DiagramSelection LocalClasses
noncomputable section

variable {D I G κ : Type 1} [Order D] [Group G] [Action G I] [Action G D] [OrderedAction G D]
variable {J : Ground D I G} {q : D} {g : G} {F F' : I → κ → Bool}

namespace Ground
variable {H Ω M V A : Type 1} {full : D → Prop} [Group H] [Action H Ω] [Action H I]
  [Action H (Above q)] [OrderedAction H (Above q)]
variable {p : D}

variable (R : Rows J κ q) (wide : J.Wide κ full) (k : R.Resolves full F)
  (checked : R.checks F)

theorem Rows.literal : (R.ledger wide k checked).Spelling Marked.dia := by
  constructor
  · exact fun _ _ => Iff.rfl
  intro m w i a h s l
  exact Sees.up (show Sees F m.dia (w i) from ⟨m,rfl,a,h⟩) l

include wide in
theorem Wide.allAt : ∀ r i, ∃ s, r ≤ s ∧ J.has s i := by
  intro r i
  obtain ⟨s,h,_,_,v⟩ := wide r (Marked.bare J κ r).bits (some i)
  exact ⟨s,h,v _ rfl⟩

end Ground
end
end DiagramForcing
#print axioms LocalClasses.Ledger.conclusion
#print axioms DiagramForcing.Ground.Rows.literal
