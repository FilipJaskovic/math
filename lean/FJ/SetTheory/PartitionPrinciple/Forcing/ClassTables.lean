import FJ.SetTheory.PartitionPrinciple.Forcing.Slices

/-!
A quotient class is represented by a subset whose equality to one of the
relation rows holds densely. Its members need not occur on the supporting
diagram. We obtain the exact interface used by Components.lean.
-/
namespace DiagramForcing
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open DiagramSelection

variable {D I G κ : Type 1} [Order D] [Group G] [Action G I] [Action G D] [OrderedAction G D]
variable {J : Ground D I G}

namespace Ground

structure Above (q : D) where
  val : D
  over : q ≤ val

instance {q : D} : Order (Above q) where
  le r s := r.val ≤ s.val
  rfl := Order.rfl
  trans := trans
  antisymm := by
    rintro ⟨r,u⟩ ⟨s,v⟩ a b
    cases Order.antisymm (a := r) (b := s) a b
    rfl

def Intersections (J : Ground D I G) (q : D) :=
  ∀ r s t : Above q, r ≤ t → s ≤ t →
    ∃ p : Above q, p ≤ r ∧ p ≤ s ∧ J.Separated p.val r.val s.val

/-- A ground code for the domain and for the row of the relation at
each label. Only invariance under the fixers of q is required here. -/
structure Rows (J : Ground D I G) (κ : Type 1) (q : D) where
  stock : Stock J κ
  domain : Table J κ
  row : I → Table J κ
  fixed : Supports q domain
  row_fixed : ∀ (g : G), J.Fix q g → ∀ i, send g (row i) = row (g • i)
  admitted : ∀ i, stock.allows (row i)

namespace Rows

variable {q : D} (R : Rows J κ q) {A B : Table J κ} {p t : Marked J κ}

/-- This is dense forcing of 'A is a class'. -/
def Presents (A : Table J κ) (p : Marked J κ) :=
  ∃ i, (R.domain i).holds p ∧ Equates p A (R.row i)

def IsClass (A : Table J κ) := Value.close (R.Presents A)

theorem presentMove {g : G} (e : J.Fix q g) (h : R.Presents A p) :
    R.Presents (send g A) (g • p) := by
  obtain ⟨i,u,v⟩ := h
  have a := (sent g R.domain p i).mpr u
  rw [R.fixed g e] at a
  have b := v.move g
  rw [R.row_fixed g e] at b
  exact ⟨_,a,b⟩

theorem intrinsic (u : (R.IsClass A).holds p) (e : Equates p A B) :
    (R.IsClass B).holds p := by
  intro s ps
  obtain ⟨w,sw,i,l,v⟩ := u s ps
  exact ⟨w,sw,i,l,(e.symm.up (trans ps sw)).chain v⟩

theorem test_move {g : G} (e : J.Fix q g) (u : (R.IsClass A).holds p) :
    (R.IsClass (send g A)).holds (g • p) := by
  apply (DenseHere.move g).mpr
  intro s ps
  obtain ⟨w,sw,l⟩ := u s ps
  exact ⟨w,sw,R.presentMove e l⟩

theorem test_supported (r : Above q) (h : Supports r.val A) :
    Invariant r.val (R.IsClass A) := by
  intro g kg t u
  have l : J.Fix q g := Sites.Fix.under (J := J.toSites) (p := r.val) kg r.over
  have a := R.test_move l u
  rwa [h g kg] at a

theorem canonical {i : I} (h : (R.domain i).holds p) : (R.IsClass (R.row i)).holds p :=
  Value.close_intro fun _ pt => ⟨i,(R.domain i).stronger pt h,Equates.refl _ _⟩

variable (F : I → κ → Bool)

def Local (r : Above q) (A : Table J κ) : Prop :=
  R.stock.allows A ∧ Supports r.val A ∧ Sees F r.val (R.IsClass A)

abbrev Rep (r : Above q) := {A // R.Local F r A}

def equivalent (r : Above q) : Setoid (R.Rep F r) where
  r a b := Same F r.val a.val b.val
  iseqv := ⟨fun _ => Same.refl _ _ _,Same.symm,Same.chain⟩

abbrev Classes (r : Above q) := Quotient (R.equivalent F r)

variable {r s u : Above q}

def promote (a : R.Rep F r) (h : r ≤ s) : R.Rep F s :=
  ⟨a.val,a.property.1,a.property.2.1.up h,a.property.2.2.up h⟩

def includeAt (h : r ≤ s) : R.Classes F r → R.Classes F s :=
  Quotient.lift (fun a => Quotient.mk _ (R.promote F a h)) (fun _ _ e => Quotient.sound (Same.up e h))

theorem include_inj (h : r ≤ s) : Function.Injective (R.includeAt F h) := by
  intro a b
  induction a using Quotient.inductionOn with | _ a =>
    induction b using Quotient.inductionOn with | _ b =>
      intro e
      have v : Same F s.val a.val b.val := Quotient.exact e
      exact Quotient.sound (v.down h a.property.2.1 b.property.2.1)

theorem localBelow (h : r ≤ s) (a : R.Rep F s) (m : R.stock.allows A)
    (u : Supports r.val A) (e : Same F s.val a.val A) : R.Local F r A := by
  refine ⟨m,u,Sees.down (s := s.val) ?_ h (R.test_supported r u)⟩
  obtain ⟨v,b,l,w⟩ := a.property.2.2
  obtain ⟨x,c,k,d⟩ := e
  obtain ⟨t,tv,y,vt,xt⟩ := l.combine k (d := s.val) (by rw [b]; exact Order.rfl)
    (by rw [c]; exact Order.rfl)
  exact ⟨t,tv,y,R.intrinsic ((R.IsClass _).stronger vt w) (Equates.up d xt)⟩

theorem restrict_equal (rs : r ≤ u) (ss : s ≤ u)
    (a : R.Classes F r) (b : R.Classes F s) (e : R.includeAt F rs a = R.includeAt F ss b)
    {d : Above q} (dr : d ≤ r) (ds : d ≤ s) (k : J.Separated d.val r.val s.val) :
    ∃ c : R.Classes F d, R.includeAt F dr c = a ∧ R.includeAt F ds c = b := by
  induction a using Quotient.inductionOn with | _ a =>
    induction b using Quotient.inductionOn with | _ b =>
      have v : Same F u.val a.val b.val := Quotient.exact e
      obtain ⟨C,m,l,x,y⟩ := Same.descend R.stock a.property.1 a.property.2.1
        b.property.2.1 rs ss v dr ds k
      have t := R.localBelow F dr a m l x
      exact ⟨Quotient.mk _ ⟨C,t⟩,Quotient.sound x.symm,Quotient.sound y.symm⟩

def family (k : J.Intersections q) : LocalClasses.Family (Above q) where
  atD := R.Classes F
  inc := R.includeAt F
  unit := by
    intro s x
    induction x using Quotient.inductionOn with | _ a => rfl
  compose := by
    intro s r t sr rt x
    induction x using Quotient.inductionOn with | _ a => rfl
  mono := R.include_inj F
  descend := by
    intro s r t sr tr x y e
    obtain ⟨v,vs,vt,h⟩ := k s t r sr tr
    obtain ⟨c,u,_⟩ := R.restrict_equal F sr tr x y e vs vt h
    exact ⟨v,vs,vt,c,u⟩

end Rows
end Ground
end DiagramForcing

#print axioms DiagramForcing.Ground.Rows.include_inj
#print axioms DiagramForcing.Ground.Rows.restrict_equal
#print axioms DiagramForcing.Ground.Rows.family
