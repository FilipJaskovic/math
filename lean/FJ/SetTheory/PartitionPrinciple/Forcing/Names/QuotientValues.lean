import FJ.SetTheory.PartitionPrinciple.Forcing.Names.ValueTests

/-! Construct the realizations of the quotient display. Values are subsets
of indices. Replacing an index by its distinct binary row preserves all
equalities. Only ground predicates on the filter are tested. -/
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

namespace Rows
variable (R : Rows J κ q) (F : I → κ → Bool) {d : Cone (Above q)} {r : Above q}

/-- The family of rows, with repetitions removed. -/
def image (d : Cone (Above q)) (a : I → Prop) :=
  ∃ i, value F d R.domain i ∧ value F d (R.row i) = a

def atFilter (h : d.seen r) : R.Classes F r → I → Prop :=
  Quotient.lift (fun a : R.Rep F r => value F d a.val)
    (fun _ _ w => sameValue h w)

variable {R F}

theorem test_member (k : Tested R F d) (h : d.seen r) (x : R.Classes F r) :
    R.image F d (R.atFilter F h x) := by
  induction x using Quotient.inductionOn with | _ a =>
    obtain ⟨s,l,t,u,w,i,p,e⟩ := k.witnesses a.val a.property.1 ⟨r,h,a.property.2.2⟩
    exact ⟨i,⟨s,l,t,u,w,p⟩,(sameValue l (A:=a.val) (B:=R.row i) ⟨t,u,w,e⟩).symm⟩

theorem test_onto (k : Tested R F d) {b : I → Prop} (h : R.image F d b) :
    ∃ r, ∃ (v : d.seen r) (x : R.Classes F r), R.atFilter F v x = b := by
  obtain ⟨i,⟨s,a,w⟩,rfl⟩ := h
  obtain ⟨t,p,l⟩ := k.coverage i
  obtain ⟨r,b,m,n⟩ := d.common s t a p
  have z : Supports r.val (R.row i) := by
    intro g e
    have f : J.Fix r.val g := e
    rw [R.row_fixed g (f.under r.over),f i (J.mono n l)]
  obtain ⟨y,j,c,u⟩ := w.up (show s.val ≤ r.val from m)
  have x : R.Local F r (R.row i) := ⟨R.admitted i,z,y,j,c,R.canonical u⟩
  exact ⟨r,b,Quotient.mk _ ⟨_,x⟩,rfl⟩

theorem test_inj (k : Tested R F d) (h : d.seen r) :
    Function.Injective (R.atFilter F h) := by
  intro x y
  induction x using Quotient.inductionOn with | _ a =>
    induction y using Quotient.inductionOn with | _ b =>
      intro e
      exact Quotient.sound (valueSame h
        (k.comparisons _ _ a.property.1 b.property.1) a.property.2.1 b.property.2.1 e)

namespace Presentation
variable {sig : Signals H Ω I κ} (p : Presentation R sig M V A full)

def realization {u : Ω} (k : Tested R (sig.bit u) d) :
    Realization p.names u d (I → Prop) where
  carrier := R.image (sig.bit u) d
  name := value (sig.bit u) d
  val _ h := R.atFilter _ h
  inside _ := test_member k
  covers _ := test_onto k
  agrees := by rintro r h t x ⟨a,rfl,rfl⟩; rfl
  inj _ := test_inj k
  later := by
    intro r s l w e x
    induction x using Quotient.inductionOn with | _ a => rfl

end Presentation
end Rows
end Ground
end
end DiagramForcing
#print axioms DiagramForcing.Ground.Rows.Presentation.realization
