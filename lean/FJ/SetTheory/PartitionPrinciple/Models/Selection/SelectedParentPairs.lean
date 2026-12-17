import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedPP

/-! Read the packet of two parents as a Kuratowski pair. -/

namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable [ArraySize] {μ N : Type 1} [Index μ] [Columns μ]

open CountableGround.Closure
namespace Setup
variable {S : Setup μ N}
namespace Suborder

namespace Frame
variable {R : Frame S}


open CountableGround Event SymmetricTree Tree Name Event.Stage
open ProductName SymmetricTree.Stock
variable {e : State R.D R.I} {p q : R.D} {i j : R.I}


abbrev Parents (R : Frame S) := Visible.Pair R.I

def coupled (u : Parents R) : R.Point :=
  Tree.pair none (point (u.data .lo)) (point (u.data .hi))

theorem coupledOld (u : Parents R) : R.names.old (coupled u) :=
  HS_pair _ (pointOld _) (pointOld _)

theorem coupledShift (g : H q) (u : Parents R) :
    move g.val (coupled u) ≈ₜ coupled (g • u) := by
  unfold coupled
  rw [move_pair]
  exact pair_match (moveBadge _ _) (moveBadge _ _)

def duo (i j : R.I) : Parents R := ⟨PUnit.unit,fun | .lo => i | .hi => j⟩
structure Duos (R : Frame S) (e : State R.D R.I) : Prop where
  make : ∀ i : R.I, has e i → ∀ j : R.I, has e j → has e (duo i j)
  read : ∀ t : Parents R, has e t → ∀ b, has e (t.data b)

omit [Columns μ] in
theorem duos (R : Frame S) : Possible (Duos R) := by
  have a := Possible.each (D:=R.D) (I:=R.I) fun i : R.I =>
    Possible.each fun j : R.I => Possible.haveAt (duo i j)
  have b := Possible.each (D:=R.D) (I:=R.I) fun t : Parents R =>
    (Possible.haveAt (t.data .lo)).and (Possible.haveAt (t.data .hi))
  apply (a.and b).map
  exact fun _ ⟨u,v⟩ => ⟨u,fun t w b => by cases b; exact (v t w).1; exact (v t w).2⟩

namespace Duos
open Material.Language (pair pair_eq)
variable (a : Duos R e) (h : Good R e)
include a

theorem readPair {t : Parents R} (u : has e t) :
    h.read.see (coupled t) = pair (h.labAt (t.data .lo)) (h.labAt (t.data .hi)) :=
  h.read.two (h.pointUsed (a.read _ u .lo)) (h.pointUsed (a.read _ u .hi))

variable [Material.Sets (R.V e)]

theorem pairs {Y : Above q → R.I → Prop} {A : R.V e}
    (k : Decodes h (Tokens.simple Y) point (Material.el A))
    (later : ∀ {r t}, r ≤ t → ∀ {i}, Y r i → Y t i) :
    Decodes h (Tokens.simple (Ground.Arrays.packets PUnit.{2} DiagramForcing.Two Y)) coupled
      (Material.el (Material.Sets.prod A A)) where
  names z := by
    refine Material.Sets.prod_mem.trans ?_
    constructor
    · rintro ⟨x,y,l,r,rfl⟩
      obtain ⟨s,i,b,c,u,rfl⟩ := (k.names _).mp l
      obtain ⟨t,j,d,f,v,rfl⟩ := (k.names _).mp r
      obtain ⟨w,o,y,z⟩ := h.common b d
      refine ⟨w,duo i j,o,a.make _ c _ f,?_,(a.readPair h (a.make _ c _ f)).symm⟩
      intro x
      cases x
      · exact later y u
      exact later z v
    rintro ⟨r,t,b,c,u,rfl⟩
    have each (i : DiagramForcing.Two) : h.labAt (t.data i) ∈ A :=
      (k.names _).mpr ⟨r,_,b,a.read t c i,u i,rfl⟩
    exact ⟨_,_,each .lo,each .hi,a.readPair h c⟩
  same := by
    intro r s v u t _ _ _ l k _ _ _ _
    constructor
    · exact fun b => congrArg (fun t => h.read.see (coupled t)) b
    intro eq
    rw [a.readPair h l,a.readPair h k] at eq
    obtain ⟨c,d⟩ := pair_eq eq
    apply Ground.Packet.ext (Subsingleton.elim _ _)
    intro b
    cases b
    · exact h.distinct (a.read _ l _) (a.read _ k _) c
    exact h.distinct (a.read _ l _) (a.read _ k _) d

theorem product (k : Decodes h (Tokens.simple (adults q)) point (Material.el (h.sort true))) :
    Decodes h (Tokens.simple (Ground.Arrays.packets PUnit.{2} DiagramForcing.Two (adults q))) coupled
      (Material.el (Material.Sets.prod (h.sort true) (h.sort true))) :=
  a.pairs h k fun {_ _} y {_} u => ⟨R.ground.mono y u.1,u.2⟩

end Duos

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Suborder.Frame
#print axioms Duos.product
