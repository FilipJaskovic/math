import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.StockOrder
import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.MarkedEvents

/-! The two sorts of labels will both be read from this name.
A single digit already distinguishes different retained rows. -/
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

open ProductName DiagramSelection SymmetricTree.Stock Stage
variable {G : Type 1} [Group G] [Action G I] [Action G D] [OrderedAction G D]
  {J : Ground D I G} {e : State D I} {i j : I}


theorem Possible.diff {i j : I} (o : i ≠ j) :
    Possible (fun e : State D I => ∃ k, has e k ∧ e.F i k = true ∧ e.F j k = false) := by
  let T (c : Bin I) := Bits.splits i j c
  have a : Early (fun u : Folder Bag D I → Prop => ∀ c, u (ticket c) → T c →
      ∃ k, saved u (Event.key k) ∧ c.bit i k true ∧ c.bit j k false) := by
    apply Early.key ticket ticketInj
    intro c
    apply Early.given
    rintro ⟨k,b,l⟩
    exact (Early.get _).usingRule fun _ h => ⟨k,h,b,l⟩
  apply (a.and (Early.get (.inr T))).usingRule
  intro u h F f
  obtain ⟨c,g,s,t⟩ := f T h.2 (fun c => Bits.canSplit ArraySize.large o c c (Bits.Extends.self _))
  obtain ⟨k,d,b,l⟩ := h.1 c t s
  exact (Late.get (b:=scope u) (p:=saved u) d).map fun _ _ z =>
    ⟨k,z,g _ _ _ b,g _ _ _ l⟩

def badge (D : Type 1) (i : I) : Name (Guard D I) :=
  node (D × ArraySize.K) (fun v => some ⟨oneBit i v.2,v.1⟩) (fun v => digit v.2)

omit [Order D] [OrderedAction G D] in
theorem moveBadge (g : G) (i : I) :
    move g (badge D i) ≈ₜ badge D (g • i) := by
  apply matching.mpr
  constructor
  · rintro ⟨p,k⟩
    refine ⟨(g • p,k),?_,move_constant _ (ordinal k)⟩
    change some (Node.mk (g • oneBit i k) (g • p)) = some ⟨oneBit (g • i) k,g • p⟩
    rw [oneBit_shift]
  rintro ⟨p,k⟩
  refine ⟨(Inv.inv g • p,k),?_,move_constant _ (ordinal k)⟩
  change some (Node.mk (g • oneBit i k) (g • Inv.inv g • p)) = some ⟨oneBit (g • i) k,p⟩
  rw [oneBit_shift,undoAct]

abbrev shelf (J : Ground D I G) := stock J (Guard D I)
theorem badgeOld {p : D} (v : J.has p i) : (shelf J).old (badge D i) := by
  constructor
  · refine ⟨[p],?_⟩
    intro g a
    have u := moveBadge (D:=D) g i
    rw [a p (List.mem_singleton.mpr rfl) i v] at u
    exact u
  exact fun _ => HS_constant _ _

structure Labels (e : State D I) : Prop where
  marks : Digits (Guard D I) ArraySize.K e
  live : ∃ p, has e p ∧ e.d.seen p
  combo : combo e D ArraySize.K
  stored : ∀ i : I, has e i → has₁ e (badge D i)
  cuts : ∀ i j : I, has e i → has e j → i ≠ j →
    ∃ k, has e k ∧ e.F i k = true ∧ e.F j k = false

theorem labelsTest : Possible (Labels (D:=D) (I:=I)) := by
  have v := Possible.each (D:=D) (I:=I) fun i : I => (Possible.haveAt₁ (badge D i)).and
    (Possible.each fun j => Possible.given fun o : i ≠ j => Possible.diff o)
  apply ((digitTest (Guard D I) ArraySize.K).and ((Possible.used.and Possible.keeps).and
    ((combine D ArraySize.K).and v))).map
  rintro e ⟨t,⟨⟨p,u⟩,a⟩,b,g⟩
  exact ⟨t,⟨_,a p u,u⟩,b,fun i l => (g i l).1,fun i j l => (g i l).2 j⟩

end Event
end
end CountableGround
#print axioms CountableGround.Event.labelsTest
#print axioms CountableGround.Event.badgeOld
