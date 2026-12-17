import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.Retained

/-! A binary requirement can be imposed along with the rest of
the construction if one small schedule guarantees it. Witnesses
chosen afterwards may be drawn from any fixed small alphabet. -/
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

open Closure (Can)

def Certified (P : Sheet I → Prop) :=
  ∃ T : Schedule (Bin I) (grows id), Size ArraySize.K (Subtype T.tested) ∧
    ∀ F, T.met (compatible id F) → P F

namespace Certified
variable {P Q : Sheet I → Prop}

theorem map (h : Certified P) (f : ∀ F, P F → Q F) : Certified Q := by
  obtain ⟨T,s,u⟩ := h
  exact ⟨T,s,fun F k => f _ (u _ k)⟩

theorem fixed (h : ∀ F, P F) : Certified P :=
  ⟨⟨fun _ => False,by intro _ e; cases e⟩,⟨fun _ => ArraySize.cuts.start,
    fun x => x.property.elim⟩,fun F _ => h F⟩

theorem met {t : (Bin I → Prop) → Prop} (s : Size ArraySize.K (Subtype t))
    (b : ∀ E, t E → reaches (grows id) E) :
    Certified (fun F => ∀ E, t E → ∃ c, c.Read F ∧ E c) :=
  ⟨⟨t,b⟩,s,fun _ h => h⟩

theorem retain (h : Certified P) [Capacity ArraySize.K] :
    Can ArraySize.K (fun u : File X I → Prop => ∀ F, attends u F → P F) := by
  obtain ⟨T,s,v⟩ := h
  have f := Can.all (Q:=fun E (u : File X I → Prop) => u (.inr E.val)) s
    (fun E => Can.get (Sum.inr E.val : File X I))
  exact f.usingRule fun _ a F g => v F fun E t =>
    let ⟨c,l,b,_⟩ := g E (a ⟨E,t⟩) (T.dense E t)
    ⟨c,l,b⟩

theorem realize [Capacity ArraySize.K] (h : Certified P) : Possible (fun e : Scene X D I => P e.F) := by
  apply Early.rich
  exact h.retain.usingRule fun _ t F v => Late.fixed fun _ _ => t F v

theorem fromList [Capacity ArraySize.K] {L : Scene X D I → Prop} (h : Certified P)
    (s : Size ArraySize.K A) (f : A → X)
    (k : ∀ u : Folder X D I → Prop, (∀ i, saved u (f i)) → ∀ F, P F →
      Late (scope u) (saved u) (fun a d => L ⟨a,F,d⟩)) : Possible L := by
  apply Early.rich
  have a : Can ArraySize.K (fun u : Folder X D I → Prop => ∀ i, saved u (f i)) :=
    Can.all s fun _ => Can.get _
  exact (a.and h.retain).usingRule fun u w F m => k u w.1 F (w.2 F m)

/-- For a small order, retain every diagram before the array is chosen.
A later dense set may then depend on the entire array. -/
theorem diagram [Capacity ArraySize.K] (s : Size ArraySize.K D) {U : Sheet I → D → Prop}
    (h : ∀ F, dense (U F)) :
    Possible (fun e : Scene X D I => ∃ d, e.d.seen d ∧ U e.F d) := by
  apply Early.rich
  have a : Can ArraySize.K (fun u : Folder X D I → Prop => ∀ i, scope u i) :=
    Can.all s fun _ => Can.get _
  refine a.usingRule fun _ v F _ => Late.hit (E:=U F) ?_
  intro r _
  obtain ⟨t,k,m⟩ := h F r
  exact ⟨_,k,v _,m⟩

end Certified
end Event
end
end CountableGround
#print axioms CountableGround.Event.Certified.fromList
