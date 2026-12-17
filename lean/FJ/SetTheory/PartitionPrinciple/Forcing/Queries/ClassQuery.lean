import FJ.SetTheory.PartitionPrinciple.Forcing.Queries.LabelQuery

/-! A record may come from any ground representative of a class,
not necessarily the token supplied to the query. Both the change
of representative and the realizing marked condition are tested. -/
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

open Arrays Rows.Presentation Language

variable {Z : Data J p q H κ M V A full} {R : Rows J κ q} {a : Marked J κ}


namespace ClassQuery

open LabelQuery

variable (R : Rows J κ q) (C : Chart J full V A)

def live (r : Above q) (w : Table J κ) :=
  (seeing r.val (R.IsClass w)).both (.fact (Fixing.admit R.stock r w))

theorem local_iff (r : Above q) (w : Table J κ) :
    (live R r w).holds F ↔ R.Local F r w := by
  rw [live,Query.holds_both,sees_iff,Query.holds]
  exact ⟨fun ⟨x,y,z⟩ => ⟨y,z,x⟩,fun ⟨y,z,x⟩ => ⟨x,y,z⟩⟩

def link (s r : Above q) (v w : Table J κ) :=
  ((live R s v).both (live R r w)).both
    ((seeing r.val (equals w v)).both (.fact (s ≤ r)))

theorem link_iff (s r : Above q) (v w : Table J κ) :
    (link R s r v w).holds F ↔
      (R.Local F s v ∧ R.Local F r w) ∧ Same F r.val w v ∧ s ≤ r := by
  simp only [link,Query.holds_both,local_iff,sees_iff]
  rfl

def record (r : Above q) (w : Table J κ) (z : A × V × Bits V κ) :=
  Query.any (Marked J κ) fun t => (Query.atom t.bits).both
    (.fact (∃ l : full t.dia, ∃ v, ∃ h : R.Witness r.val w t (C.slot _ l v),
      z = (C.tag r.val t.dia h.1 l,v,t.bits.pull (C.inj _ l))))

theorem record_iff {r : Above q} (w : R.Rep F r) (z : A × V × Bits V κ) :
    (record R C r w.val z).holds F ↔ R.SupportsRecord C F w z := by
  constructor
  · rintro ⟨t,p⟩
    obtain ⟨e,h⟩ := Query.holds_both.mp p
    obtain ⟨l,v,a,b⟩ := h
    exact ⟨t,l,v,e,a,b⟩
  rintro ⟨t,l,v,e,a,b⟩
  exact ⟨t,Query.holds_both.mpr ⟨e,l,v,a,b⟩⟩

def offers (r : Above q) (w : Table J κ) (z : A × V × Bits V κ) :=
  Query.any (Subtype R.stock.allows) fun v =>
    (link R r r w v.val).both (record R C r v.val z)

theorem offers_iff {r : Above q} (w : R.Rep F r) (z : A × V × Bits V κ) :
    (offers R C r w.val z).holds F ↔
      Rows.hasRecord (R:=R) (F:=F) C (Quotient.mk _ w) z := by
  constructor
  · rintro ⟨v,k⟩
    obtain ⟨a,b⟩ := Query.holds_both.mp k
    obtain ⟨⟨_,l⟩,e,_⟩ := (link_iff ..).mp a
    exact ⟨⟨_,l⟩,Quotient.sound e,(record_iff R C ⟨_,l⟩ _).mp b⟩
  rintro ⟨v,e,k⟩
  exact ⟨⟨v.val,v.property.1⟩,Query.holds_both.mpr
    ⟨(link_iff ..).mpr ⟨⟨w.property,v.property⟩,Quotient.exact e,Order.rfl⟩,
      (record_iff ..).mpr k⟩⟩


end ClassQuery
end Ground

namespace Query
variable {α : Type 1}

def first (o : Assemble.WellOrdered α) (f : α → Query I κ) (x : α) :=
  (f x).both (Query.all α fun y => (f y).neg.either (.fact (o.le x y)))

theorem first_iff {s : α → Prop} (o : Assemble.WellOrdered α)
    {f : α → Query I κ} (m : ∃ x, s x) (h : ∀ x, (f x).holds F ↔ s x) (x : α) :
    (first o f x).holds F ↔ (o.take _ m).val = x := by
  let t : ∀ x, Rule (fun _ : PUnit.{2} => F) (fun _ => s x) := fun y => ⟨f y,fun _ => h y⟩
  exact (Rule.first (r:=fun _ => s) o (fun _ => m) t x).correct PUnit.unit

end Query

namespace Ground.ClassQuery
variable {H Ω M V A : Type 1} {full : D → Prop} [Group H] [Action H Ω] [Action H I]
  [Action H (Above q)] [OrderedAction H (Above q)]
  (R : Rows J κ q) (C : Chart J full V A)
  (o : Assemble.WellOrdered (A × V × Bits V κ)) (f : A × V × Bits V κ → M)

def stamp (r : Above q) (w : Table J κ) (m : M) :=
  (live R r w).both (Query.any (A × V × Bits V κ) fun z =>
    (Query.first o (offers R C r w) z).both (.fact (f z = m)))

def book : Book I κ (Above q) (Table J κ) M where
  allow := R.stock.allows
  link := link R
  stamp := stamp R C o f

variable {R} {sig : Signals H Ω I κ} (t : R.Presentation sig M V A full)

theorem forClasses (e : t.sel = o.take) (u : Ω) :
    (book R t.chart o t.pack).Correct (sig.bit u) t.names u where
  unique := by
    rintro r w x y ⟨v,rfl,h⟩ ⟨z,k,l⟩
    exact h.symm.trans ((congrArg (Quotient.mk _) (Subtype.ext k).symm).trans l)
  uses := by rintro r w x ⟨v,rfl,_⟩; exact v.property.1
  links := by
    intro s r z w
    unfold book
    rw [link_iff]
    constructor
    · rintro ⟨⟨k,l⟩,b,p⟩
      exact ⟨p,Quotient.mk _ ⟨_,k⟩,⟨⟨_,k⟩,rfl,rfl⟩,⟨_,l⟩,rfl,Quotient.sound b⟩
    rintro ⟨p,x,⟨v,rfl,rfl⟩,y,rfl,h⟩
    exact ⟨⟨v.property,y.property⟩,Quotient.exact h,p⟩
  stamps := by
    intro r w m
    change (stamp R t.chart o t.pack r w m).holds _ ↔ _
    rw [stamp,Query.holds_both,local_iff]
    constructor
    · rintro ⟨l,z,k⟩
      let v : R.Rep (sig.bit u) r := ⟨_,l⟩
      obtain ⟨p,b⟩ := Query.holds_both.mp k
      have n := Rows.available _ t.chart R t.wide (t.resolves u) (Quotient.mk _ v)
      have e' := (Query.first_iff o n (offers_iff R t.chart v) _).mp p
      refine ⟨Quotient.mk _ v,⟨v,rfl,rfl⟩,?_⟩
      change t.pack (t.sel _ n).val = m
      rw [e,e']
      exact b
    rintro ⟨x,⟨v,rfl,rfl⟩,h⟩
    have n := Rows.available _ t.chart R t.wide (t.resolves u) (Quotient.mk _ v)
    change t.pack (t.sel _ n).val = m at h
    rw [e] at h
    exact ⟨v.property,_,Query.holds_both.mpr
      ⟨(Query.first_iff o n (offers_iff R t.chart v) _).mpr rfl,h⟩⟩

end Ground.ClassQuery
end
end DiagramForcing
#print axioms DiagramForcing.Ground.ClassQuery.forClasses
