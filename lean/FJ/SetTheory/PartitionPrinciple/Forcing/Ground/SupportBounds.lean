import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.BinarySize
import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.BuiltSystem

/-! The ideal of index supports, conjugation, and dense coverage for the
actual constructed order. These arguments take place before forcing. -/

namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable {M N κ : Type 1} [Index M] [Capacity M]


namespace Size
variable {I A : Type 1} {U V : I → Prop}

omit [Index M] [Capacity M] in
theorem less (h : Size M (Subtype U)) (sub : ∀ i, V i → U i) : Size M (Subtype V) :=
  h.via (fun i => ⟨i.val,sub _ i.property⟩) (fun _ _ e => Subtype.ext (congrArg (fun x : Subtype U => x.val) e))

omit [Index M] in
theorem either (h : Size M (Subtype U)) (v : Size M (Subtype V)) :
    Size M {i // U i ∨ V i} := by
  apply (h.sum v).image (Sum.elim (fun i => ⟨i.val,.inl i.property⟩)
    (fun i => ⟨i.val,.inr i.property⟩))
  rintro ⟨i,h|h⟩
  · exact ⟨.inl ⟨i,h⟩,rfl⟩
  exact ⟨.inr ⟨i,h⟩,rfl⟩

omit [Index M] [Capacity M] in
theorem output {A : Type _} (h : Size M A) (f : A → I) : Size M {i // ∃ a, f a = i} :=
  h.image (fun a => ⟨_,a,rfl⟩) (by rintro ⟨_,a,rfl⟩; exact ⟨a,rfl⟩)

end Size

namespace Setup
variable (S : Setup M N) {p : S.conditions}
  {U V : labels N → Prop} {g h : permutations N}

def Pins (U : labels N → Prop) (g : permutations N) := ∀ i, U i → g • i = i

def carry (g : permutations N) (U : labels N → Prop) (i : labels N) := U (Inv.inv g • i)

omit [Capacity M] [Index M] in
theorem conjugate : Pins (carry g U) h ↔ Pins U (Inv.inv g * h * g) := by
  constructor
  · intro a i e
    have z := a (g • i) (by unfold carry; rwa [cancelAct])
    rw [Action.compose,Action.compose,z,cancelAct]
  intro a i e
  have z := a (Inv.inv g • i) e
  rw [Action.compose,Action.compose,undoAct] at z
  exact actInjective (Inv.inv g) z

omit [Index M] [Capacity M] in
theorem movedSize (g : permutations N) (h : Size M (Subtype U)) :
    Size M (Subtype (carry g U)) :=
  h.via (fun i => ⟨_,i.property⟩) (fun _ _ e => Subtype.ext
    (actInjective (Inv.inv g) (congrArg Subtype.val e)))

theorem site (p : S.conditions) : Size M (Subtype p.contains) := by
  let G (x : S.slots) := ∃ i, p.puts x i
  apply (S.slotSize.sub G).image
    (fun t => ⟨_,t.val,Classical.choose_spec t.property⟩)
  rintro ⟨i,x,a⟩
  exact ⟨⟨x,i,a⟩,Subtype.ext (p.single (Classical.choose_spec _) a)⟩


theorem markedCover (a : Marked S.ground κ) (s : Size M (Subtype U)) :
    ∃ b : Marked S.ground κ, a ≤ b ∧ b.dia.Full ∧ ∀ i, U i → b.dia.contains i := by
  obtain ⟨t,z,l,v⟩ := S.extend a.dia s
  exact ⟨expand a t z,expandLe z,l,v⟩

theorem diagramCover (q : S.conditions) (s : Size M (Subtype U)) (r : Above q) :
    ∃ t : Above q, r ≤ t ∧ t.val.Full ∧ ∀ i, U i → t.val.contains i := by
  obtain ⟨t,z,l,v⟩ := S.extend r.val s
  exact ⟨⟨t,Order.trans r.over z⟩,z,l,v⟩

theorem tupleCover {E : Type 1} (s : Size M E) (q : S.conditions) (x : E → labels N)
    (r : Above q) :
    ∃ t : Above q, r ≤ t ∧ t.val.Full ∧ ∀ i, t.val.contains (x i) := by
  obtain ⟨t,z,l,v⟩ := S.diagramCover q (s.output x) r
  exact ⟨t,z,l,fun i => v _ ⟨i,rfl⟩⟩

theorem addBits [FitsRows M κ] (d : S.conditions) (c : Bits (labels N) κ) (s : Size M (Subtype U)) :
    ∃ a : Marked S.ground κ, d ≤ a.dia ∧ a.bits = c ∧ a.dia.Full ∧
      ∀ i, U i → a.dia.contains i := by
  obtain ⟨t,z,l,v⟩ := S.extend d (s.either (c.few.fits))
  exact ⟨⟨t,c.bit,c.clear,(fun a => v _ (.inr ⟨_,_,a⟩)),c.thin⟩,
    z,rfl,l,fun i e => v _ (.inl e)⟩

end Setup
end
end DiagramStage.Construction
