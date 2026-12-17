import FJ.SetTheory.PartitionPrinciple.Forcing.Names.TruthAt

/-! One ordinary filter on the original diagram poset. All the
ground sets from the binary extension are kept fixed, including the
alphabets. The only tests needed are local equality/realization and
coverage of each label on the stronger cone. -/
namespace LocalClasses
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open DiagramSelection DiagramForcing
open DiagramForcing.Ground (Above)
noncomputable section

variable {D I W C P P' A : Type 1} [Order D] {q t : D}

namespace Cone

def above (d : Cone D) (q : D) : Cone (Above q) where
  seen r := d.seen r.val
  common := by
    intro r s h k
    obtain ⟨u,a,b,c⟩ := d.common r.val s.val h k
    exact ⟨⟨u,trans r.over b⟩,a,b,c⟩

end Cone

namespace OneFilter

variable (L : Language (Above q) I W) (has : D → I → Prop) (t : D)

/-- A set of dense requirements, with the condition below which
each one is required to be dense. -/
def tests (v : D) (E : D → Prop) :=
  (v = t ∧ ∃ i, E = fun x => t ≤ x ∧ has x i) ∨
  (∃ r : Above q, r.val = v ∧ ∃ U, L.required r U ∧
    E = fun x => ∃ s, s.val = x ∧ U s)

theorem dense (wide : ∀ r i, ∃ s, r ≤ s ∧ has s i)
    {v E} (h : tests L has t v E) : DenseHere v E := by
  rcases h with ⟨rfl,i,rfl⟩|⟨r,rfl,U,k,rfl⟩
  · intro r u
    obtain ⟨s,l,c⟩ := wide r i
    exact ⟨s,l,trans u l,c⟩
  intro d l
  obtain ⟨s,w,b⟩ := L.dense k ⟨d,trans r.over l⟩ l
  exact ⟨s.val,w,s,rfl,b⟩

def generic (d : Cone D) :=
  ∀ v, d.seen v → ∀ E, tests L has t v E → ∃ s, d.seen s ∧ E s

variable {d : Cone D}
theorem meet (a : generic L has t d) : L.meets (d.above q) := by
  intro r h U z
  obtain ⟨_,w,s,rfl,b⟩ := a r.val h _ (.inr ⟨r,rfl,U,z,rfl⟩)
  exact ⟨s,w,b⟩

theorem covers (a : generic L has t d) (active : d.seen t) :
    ∀ i, ∃ s, (d.above t).seen s ∧ has s.val i := by
  intro i
  obtain ⟨r,v,l,c⟩ := a t active _ (.inl ⟨rfl,i,rfl⟩)
  exact ⟨⟨r,l⟩,v,c⟩


open Ground.Arrays Language Tokens Assemble

/-- At this point all hypotheses other than the facts about d are
bounded in the given sets. In particular no function space of new
ordinal sequences is required to have the old cardinality. -/
structure Recorded (B : Ledger L C) (fromMain : q ≤ t)
    (small : I → Prop) (par out : Above q → I → Prop) (alt fibre : Above t → I → Prop)
    (b : Grounds P (Above q) W I) (a : Clauses P' (Above t) I I)
    (active : P → Prop) (active' : P' → Prop) : Prop where
  compatible : ∀ r i, has r.val i → B.has r i
  link : FibreLink (Cone.aboveAt fromMain) (fun r i => has r.val i) par out alt fibre
  main : L.casesAt small par out (atFirst b active)
  other : Checked (simple alt) (simple fibre) (a.slice active')

variable {L has t}
  {B : Ledger L C} {fromMain : q ≤ t}
  {small : I → Prop} {par out : Above q → I → Prop} {alt fibre : Above t → I → Prop}
  {b : Grounds P (Above q) W I} {a : Clauses P' (Above t) I I}
  {active : P → Prop} {active' : P' → Prop}

theorem Recorded.use (s : Recorded L has t B fromMain small par out alt fibre b a active active')
    (d : Cone D) (h : d.seen t) (g : generic L has t d)
    (f : I → A) (fi : Function.Injective f) :
    let U := d.above q
    let k := atSecond b a active active' U (d.above t) f (B.evaluation U f)
    let first := image (unionAt U par) f
    let rest := image (unionAt U out) f
    k.certificate (B.evaluation U f B.X) (B.related U f) (image small f) first rest ∧
      ∀ z, rest z → ¬ first z :=
  B.certify (d.above q) f fi s.link s.main s.other
    (fun v => s.compatible (Cone.aboveAt fromMain v))
    (fun _ seen => seen) (covers L has t g h) (meet L has t g)

end OneFilter
end
end LocalClasses
open LocalClasses.OneFilter
#print axioms dense
#print axioms Recorded.use
