import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.SmallAnswers
import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.RetainedTests
import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedTests

/-! Lift one dense test on marked conditions to an event.
At the first stage there is a test for each original diagram.
At the second stage the choice of the marked witness can depend
on the array and on the diagram actually used. -/

namespace CountableGround
open DiagramForcing LocalClasses
open DiagramStage.Construction
open LiftedProbe (Order)
open Closure (Bound)
noncomputable section
variable [DiagramStage.Construction.ArraySize]
universe u v
variable {X : Type u} {Y : Type v} {D I A : Type 1} [Order D]

namespace Event

variable {Z : Type 2}

open SymmetricTree Tree Name
variable {P C ι α : Type 1} [Order P]

open ProductName DiagramSelection
variable {G : Type 1} [Group G] [Action G I] [Action G D] [OrderedAction G D]
  {J : Ground D I G} {full : D → Prop}

abbrev Mark (J : Ground D I G) := Marked J ArraySize.K
abbrev Guard (D I : Type 1) := Node D I ArraySize.K

open Closure (Can)

/-- Only a marked successor for the retained binary answer at each
diagram must be kept. The full order need not fit the binary schedule. -/
theorem markedHit (w : J.Wide ArraySize.K full)
    {A : Mark J → Prop} (h : dense A) :
    Possible (fun e : State D I => ∃ p, has e p ∧
      (marked e.F (down e.d)).seen p ∧ A p) := by
  let W (p : Mark J) (u : Folder Bag D I → Prop) :=
    saved u (key p) ∧ scope u p.dia
  let E (u : Folder Bag D I → Prop) (F : Sheet I) (t : D) :=
    ∃ p : Mark J, W p u ∧ A p ∧ p.bits.Read F ∧ p.dia = t
  have prep (r : D) : Early fun u : Folder Bag D I → Prop =>
      ∀ F, attends u F → ∃ t, r ≤ t ∧ scope u t ∧ E u F t := by
    let P (p : Mark J) := A p ∧ r ≤ p.dia
    let K := Answers.affirmative Marked.bits P
    have v : reaches (grows id) K := by
      intro b
      obtain ⟨m,l⟩ := mark_dense w ⟨b,r⟩
      obtain ⟨n,j,k⟩ := h m
      exact ⟨n.bits,l.bits.next (mark_le.mpr j).bits,n,⟨k,Order.trans l.dia j.dia⟩,
        Bits.Extends.self _⟩
    have a := Answers.retain Marked.bits P (W:=W) (fun _ => (Early.get _).and (Early.get _))
    apply (a.and (Early.get (.inr K))).usingRule
    intro u t F f
    obtain ⟨_,b,⟨p,k,l⟩,_⟩ := f _ t.2 v
    obtain ⟨q,⟨d,g⟩,y,z⟩ := t.1 F f ⟨p,k,fun _ _ _ a => b _ _ _ (l _ _ _ a)⟩
    exact ⟨_,g,y.2,q,y,d,z,rfl⟩
  apply (Early.key (place (X:=Bag) (I:=I)) placeInj prep).usingRule
  intro u t F f
  have v : denseOn (scope u) (E u F) := fun r b => t r b F f
  have localStep (r : D) (_ : scope u r) :
      Late (scope u) (saved u) (fun a (_ : Cone D) => E u F r →
        ∃ p, a (key p) ∧ A p ∧ p.bits.Read F ∧ p.dia = r) := by
    by_cases b : E u F r
    · obtain ⟨p,y,k,f,t⟩ := b
      exact (Late.get (b:=scope u) (p:=saved u) y.1).map (fun _ _ b _ => ⟨_,b,k,f,t⟩)
    exact .fixed fun _ _ h => (b h).elim
  refine ((Late.hit v).and (Late.seen localStep)).map ?_
  rintro a d ⟨⟨r,l,t⟩,g⟩
  obtain ⟨p,b,h,m,rfl⟩ := g r l t
  exact ⟨p,b,⟨m,old l⟩,h⟩

theorem onGuard (w : J.Wide ArraySize.K full) (s : Option (Guard D I)) :
    Possible (fun e : State D I => enabled (on e.F (down e.d)) s ↔
      (atoms J ArraySize.K).readGuard (marked e.F (down e.d)) s) := by
  cases s with
  | none =>
    refine Possible.used.map ?_
    rintro e ⟨r,k⟩
    exact ⟨fun _ => ⟨Marked.bare J _ r,⟨fun _ _ _ a => a.elim,old k⟩,trivial⟩,fun _ => trivial⟩
  | some c =>
    refine (Possible.diagram (E:=carry J c.bits)
      (fun t => carry_dense w _ t t Order.rfl)).map ?_
    rintro e ⟨r,k,y⟩
    constructor
    · rintro ⟨a,g⟩
      obtain ⟨t,v,u,b⟩ := (down e.d).common _ _ g (old k)
      exact ⟨⟨t,c.bits.bit,c.bits.clear,fun h => J.mono b (y _ _ _ h),c.bits.thin⟩,
        ⟨a,v⟩,fun _ _ _ h => h,u⟩
    rintro ⟨p,⟨a,g⟩,(v : c ≤ mark p)⟩
    exact ⟨fun _ _ _ h => a _ _ _ (v.bits _ _ _ h),downInitial v.dia g⟩

def markedStage (w : J.Wide ArraySize.K full) : Stage D I (Mark J) (Guard D I) where
  basis := atoms J _
  mark := mark
  filter e := marked e.F (down e.d)
  on e := on e.F (down e.d)
  marks _ _ := Iff.rfl
  guards := onGuard w
  meet _ := markedHit w

end Event
end
end CountableGround
#print axioms CountableGround.Event.markedStage
