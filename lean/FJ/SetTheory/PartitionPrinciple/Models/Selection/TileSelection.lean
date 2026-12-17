import FJ.SetTheory.PartitionPrinciple.Models.Selection.TileSizes

/-! Requests for individual tiles, permutations and indices.
Including an index keeps both sorts with that index. -/

namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable {M N κ : Type 1} [Index M] [Capacity M]

open CountableGround.Closure
namespace Setup
variable {spec : Stage M → Prop} {S : Setup M N spec}
namespace Suborder

inductive Item (S : Setup M N spec)
  | tile : S.conditions → Item S
  | index : N → Item S
  | perm : permutations N → Item S

abbrev Pick (S : Setup M N spec) := Item S → Prop
abbrev saved (a : Pick S) (t : S.conditions) := a (.tile t)
abbrev uses (a : Pick S) (g : permutations N) := a (.perm g)
abbrev knows (a : Pick S) (i : labels N) := a (.index i.2)
abbrev possible (P : Pick S → Prop) := Can M P

variable {Q : Pick S → Prop}
omit [Capacity M] in
theorem tiles {B : S.conditions → Pick S → Prop} (h : ∀ t, possible (B t)) :
    possible (S:=S) (fun a => ∀ t, saved a t → B t a) :=
  Can.key Item.tile (fun _ _ e => Item.tile.inj e) h

omit [Capacity M] in
theorem groups {B : permutations N → Pick S → Prop} (h : ∀ g, possible (B g)) :
    possible (S:=S) (fun a => ∀ g, uses a g → B g a) :=
  Can.key Item.perm (fun _ _ e => Item.perm.inj e) h

theorem letters {B : labels N → Pick S → Prop} (h : ∀ i, possible (B i)) :
    possible (S:=S) (fun a => ∀ i, knows a i → B i a) :=
  (Can.key (@Item.index _ _ _ _ S) (fun _ _ e => Item.index.inj e)
    (R:=fun x a => ∀ b, B (b,x) a)
    (fun x => Can.all Size.bool (Q:=fun b => B (b,x)) (fun _ => h _))).usingRule
      fun _ e i k => e i.2 k i.1

theorem vertex (q : S.conditions) {B : Vertex (Above q) → Pick S → Prop}
    (h : ∀ v, possible (B v)) :
    possible (S:=S) (fun a => ∀ v, saved a v.root.val → B v a) := by
  have u (t : S.conditions) : possible (fun a => ∀ v : At q t, B v.val a) :=
    Can.all (here q t) (Q:=fun v => B v.val) (fun _ => h _)
  exact (tiles u).usingRule fun _ e v k => e _ k ⟨v,rfl⟩

def Basic (a : Pick S) :=
    (∃ t, saved a t) ∧
    uses a 1 ∧
    (∀ t, saved a t → ∀ r, r ≤ t → saved a r) ∧
    (∀ t, saved a t → ∀ i, t.contains i → knows a i) ∧
    (∀ g, uses a g → uses a (Inv.inv g)) ∧
    (∀ g, uses a g → ∀ h, uses a h → uses a (g*h)) ∧
    (∀ g, uses a g → ∀ d, saved a d → saved a (g • d)) ∧
    (∀ g, uses a g → ∀ i, knows a i → knows a (g • i)) ∧
    ∀ g, uses a g → ∀ h, uses a h → g ≠ h → ∃ i, knows a i ∧ g • i ≠ h • i

theorem basic (S : Setup M N spec) : possible (Basic (S:=S)) := by
  unfold Basic
  refine Can.and ?_ (Can.and (Can.get _) (Can.and ?_ (Can.and ?_ (Can.and ?_
    (Can.and ?_ (Can.and ?_ (Can.and ?_ ?_)))))))
  · obtain ⟨t,_⟩ := S.fill (fun _ _ => False) (by nofun) (by nofun) (by nofun)
    exact (Can.get (Item.tile (S:=S) t)).usingRule fun _ h => ⟨_,h⟩
  · apply tiles
    intro t
    exact (Can.all (below t) (Q:=fun x a => saved a x.val)
      (fun _ => Can.get _)).usingRule fun _ e r h => e ⟨r,h⟩
  · apply tiles
    intro t
    exact (Can.all (inside t) (Q:=fun x a => knows a x.val)
      (fun _ => Can.get _)).usingRule fun _ e i h => e ⟨i,h⟩
  · exact groups (fun _ => Can.get _)
  · exact groups (fun _ => groups (fun _ => Can.get _))
  · exact groups (fun _ => tiles (fun _ => Can.get _))
  · exact groups (fun _ => letters (fun _ => Can.get _))
  apply groups
  intro g
  apply groups
  intro h
  apply Can.given
  intro k
  have : ∃ i : labels N, g • i ≠ h • i := by
    apply Classical.byContradiction
    intro n
    exact k (Perm.ext (fun i => Classical.byContradiction fun l => n ⟨i,l⟩))
  obtain ⟨i,d⟩ := this
  exact (Can.get _).usingRule fun _ l => ⟨i,l,d⟩

end Suborder
end Setup
end
end DiagramStage.Construction
