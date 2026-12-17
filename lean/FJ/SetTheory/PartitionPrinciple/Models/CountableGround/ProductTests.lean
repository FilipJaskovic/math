import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.GroundGrid

/-! Project a countable family of dense product tests onto
binary conditions, separately above each ground diagram.
Once the array is fixed, each corresponding family of possible
diagram components is dense. -/
namespace CountableGround
open DiagramForcing LocalClasses
open LiftedProbe (Order)
open HorizontalSuffix (Thin)
noncomputable section
variable {D I κ P K : Type 1}

open ProductName SymmetricTree
variable [Order D] [Order P]
namespace Grid
variable {Z : Grid D I κ P K} {d : Cone D} {F : I → κ → Bool}

variable (Z : Grid D I κ P K) (U : Tests P (· ≤ ·))

def project (A : P → Prop) (t : D) (k : K) :=
  ∃ p, A p ∧ t ≤ (Z.mark p).dia ∧ (Z.mark p).bits.Extends (Z.bit k)

def first (c : Small D) : Tests K (grows Z.bit) where
  tested E := ∃ A, U.tested A ∧ ∃ t, True ∧ E = Z.project A t
  small := U.small.fibers (fun A _ => HorizontalSuffix.Thin.image c (Z.project A))
  dense := by
    rintro _ ⟨A,h,t,_,rfl⟩ k
    obtain ⟨p,l⟩ := Z.wide k t
    obtain ⟨q,a,v⟩ := U.dense A h p
    have e := Z.order.mpr a
    obtain ⟨j,w⟩ := Z.old q
    refine ⟨j,?_,q,v,Order.trans l.dia e.dia,?_⟩
    · unfold grows
      rw [w]
      exact l.bits.next e.bits
    rw [w]
    exact Bits.Extends.self _

def available (F : I → κ → Bool) (A : P → Prop) (t : D) :=
  ∃ p, A p ∧ (Z.mark p).bits.Read F ∧ t = (Z.mark p).dia

def second {c : Small D} (e : (Z.first U c).met (CountableGround.compatible Z.bit F)) :
    Tests D (· ≤ ·) where
  tested E := ∃ A, U.tested A ∧ E = Z.available F A
  small := U.small.image (Z.available F)
  dense := by
    rintro _ ⟨A,h,rfl⟩ t
    obtain ⟨k,w,p,v,l,r⟩ := e _ ⟨A,h,t,trivial,rfl⟩
    exact ⟨_,l,p,v,fun i j x a => w i j x (r i j x a),rfl⟩

variable {Z U}

theorem productMet {c : Small D} (a : (Z.first U c).met (CountableGround.compatible Z.bit F))
    (b : (Z.second U a).met d.seen) : U.met (Z.cone F d).seen := by
  intro A h
  obtain ⟨_,l,p,t,v,rfl⟩ := b _ ⟨A,h,rfl⟩
  exact ⟨p,⟨v,l⟩,t⟩

theorem product (Z : Grid D I κ P K) (c : Small D) (U : Tests P (· ≤ ·))
    (E : Tests K (grows Z.bit))
    (L : ∀ F, E.met (CountableGround.compatible Z.bit F) → Tests D (· ≤ ·)) :
    ∃ F, ∃ h : E.met (CountableGround.compatible Z.bit F), ∃ d : Cone D,
      (∃ p, d.seen p) ∧ initial d ∧ U.met (Z.cone F d).seen ∧ (L F h).met d.seen := by
  obtain ⟨f,e⟩ := array Z.initialK (E.plus (Z.first U c))
  obtain ⟨u,v⟩ := E.both e
  obtain ⟨d,a,l,b⟩ := diagram Z.initialD ((L f u).plus (Z.second U v))
  obtain ⟨s,w⟩ := (L f u).both b
  exact ⟨f,u,d,a,l,productMet v w,s⟩

end Grid
end
end CountableGround

#print axioms CountableGround.Grid.product
