import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.LabelInterpretation

/-! The extra injection in the third case comes from one single
fibre. The two comparisons have different base diagrams, so the
statement records explicitly how a directed filter is restricted. -/
namespace LocalClasses.Cone
open DiagramForcing.Ground
open LiftedProbe (Order)
open LiftedProbe.Order (trans)

variable {D : Type 1} [Order D] {q r : D} (d : Cone (Above r)) (h : q ≤ r)

/-- Use only the part of the cone over the stronger base. -/
def aboveAt (h : q ≤ r) (t : Above r) : Above q := ⟨t.val,trans h t.over⟩

def earlierBase : Cone (Above q) where
  seen u := ∃ t, d.seen t ∧ aboveAt h t = u
  common := by
    rintro _ _ ⟨t,l,rfl⟩ ⟨s,k,rfl⟩
    obtain ⟨u,a,b,c⟩ := d.common _ _ l k
    exact ⟨_,⟨u,a,rfl⟩,b,c⟩

theorem covers {I : Type 1} {has : D → I → Prop} (m : ∀ i, ∃ t, d.seen t ∧ has t.val i) :
    ∀ i, ∃ x, (d.earlierBase h).seen x ∧ has x.val i := by
  intro i
  obtain ⟨t,l,y⟩ := m i
  exact ⟨_,⟨t,l,rfl⟩,y⟩

end LocalClasses.Cone


namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable {M N κ : Type 1} [Index M] [Capacity M]


namespace Setup
open Ground
variable {S : Setup M N} {p q r : S.conditions} {j : labels N}
  {Ω : Type 1} [Action (S.group q) Ω]

theorem freshParent (f : q.Full) :
    ∃ r : S.conditions, q.Along r S.D.A.E ∧ r.Full ∧
      ∃ j : labels N, j.1 = true ∧ r.contains j ∧ ¬q.contains j := by
  obtain ⟨r,a,b⟩ := Tile.next S.fill q f S.unit S.D.spare
  obtain ⟨i,j,e,n⟩ := Tile.freshEdge a b S.D.A.proper
  exact ⟨r,a,b,j,e.parent,e.target,n⟩

variable (Z : S.payload p q κ)

def Tracks :=
  ∀ (t : Above q) i, S.ground.has t.val i ∧ ¬S.ground.has (Z.window.part t).val i ↔
    ∃ k, t.val.Edge i k ∧ ¬q.contains k

theorem outsideValue (h : Tracks Z) (d : Cone (Above q)) (u : Ω) (i : labels N) :
    Arrays.outer Z u d i ↔ ∃ k, assigned d i k ∧ ¬q.contains k := by
  constructor
  · rintro ⟨t,a,b⟩
    obtain ⟨k,e,v⟩ := (h t i).mp b
    exact ⟨k,⟨t,a,e⟩,v⟩
  rintro ⟨k,⟨t,a,e⟩,v⟩
  exact ⟨t,a,(h t i).mpr ⟨k,e,v⟩⟩


variable {d : Cone (Above r)} {F : labels N → κ → Bool}

theorem receives (h : Tracks Z) (u : Ω) (e : q ≤ r) (out : ¬q.contains j)
    (coverage : ∀ i, ∃ t, d.seen t ∧ t.val.contains i)
    (i : labels N) (v : value F d (fibre S.ground κ j) i) :
    Arrays.outer Z u (d.earlierBase e) i := by
  obtain ⟨t,a,k⟩ := (fibre_value coverage F).mp v
  exact (outsideValue Z h _ _ _).mpr ⟨j,⟨_,⟨t,a,rfl⟩,k⟩,out⟩

theorem roomVia (h : Tracks Z) (u : Ω) (e : q ≤ r) (out : ¬q.contains j)
    (coverage : ∀ i, ∃ t, d.seen t ∧ t.val.contains i)
    {f : labels N → labels N → Prop}
    (a : Assemble.Injects Z.parents.parent (value F d (fibre S.ground κ j)) f) :
    Assemble.Injects Z.parents.parent (Arrays.outer Z u (d.earlierBase e)) f :=
  { a with within := fun g => receives Z h u e out coverage _ (a.within g) }

theorem roomFromFibre (h : Tracks Z) (u : Ω) (e : q ≤ r) (out : ¬q.contains j)
    (coverage : ∀ i, ∃ t, d.seen t ∧ t.val.contains i)
    (old : ∀ i, Z.parents.parent i ↔ i.1 = true)
    {p' : S.conditions} (Z' : S.payload p' r κ)
    (new : ∀ i, Z'.parents.parent i ↔ i.1 = true)
    {f : labels N → labels N → Prop}
    (a : Assemble.Injects Z'.parents.parent (value F d (fibre S.ground κ j)) f) :
    Assemble.Injects Z.parents.parent (Arrays.outer Z u (d.earlierBase e)) f := by
  have same : Z'.parents.parent = Z.parents.parent :=
    funext fun i => propext ((new i).trans (old i).symm)
  rw [same] at a
  exact roomVia Z h u e out coverage a

end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup
#print axioms freshParent
#print axioms roomFromFibre
