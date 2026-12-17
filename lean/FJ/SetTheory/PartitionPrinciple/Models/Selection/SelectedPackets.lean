import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedOutside

/-! Binary tags represent the two copies of the outside set.
The tags are distinct retained ground digits. -/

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


variable {m : Tests R} {c : Bin R.I} {x y : R.Point}



abbrev Double (R : Frame S) := Ground.Packet DiagramForcing.Two PUnit.{2} R.I
def twin (t : Double R) : R.Point := Tree.pair none (digit t.tag) (point (t.data PUnit.unit))

theorem twinOld (t : Double R) : R.names.old (twin t) :=
  HS_pair _ (HS_constant _ _) (pointOld _)

theorem twinShift (g : H q) (t : Double R) :
    move g.val (twin t) ≈ₜ twin (g • t) := by
  unfold twin
  rw [move_pair]
  exact pair_match (move_constant _ _) (moveBadge _ _)

def pack (b : DiagramForcing.Two) (i : R.I) : Double R := ⟨b,fun _ => i⟩

structure Doubles (R : Frame S) (e : State R.D R.I) : Prop where
  test : Digits R.C DiagramForcing.Two e
  read : ∀ t : Double R, has e t → has e (t.data PUnit.unit)
  make : ∀ i : R.I, has e i → ∀ b, has e (pack b i)

theorem doubles (R : Frame S) : Possible (Doubles R) := by
  have u := Possible.each (D:=R.D) (I:=R.I) fun t : Double R => Possible.haveAt (t.data PUnit.unit)
  have f := Possible.each (D:=R.D) (I:=R.I) fun i : R.I =>
    (Possible.haveAt (pack DiagramForcing.Two.hi i)).and (Possible.haveAt (pack DiagramForcing.Two.lo i))
  apply ((digitTest R.C DiagramForcing.Two).and (u.and f)).map
  rintro e ⟨k,l,g⟩
  exact ⟨k,l,fun i w b => by cases b; exact (g i w).2; exact (g i w).1⟩

namespace Doubles
variable (a : Doubles R e) (h : Good R e)
open Material.Language (pair pair_eq)
include a

theorem readTwin {t : Double R} (u : has e t) :
    h.read.see (twin t) = pair (h.read.num t.tag) (h.labAt (t.data PUnit.unit)) :=
  h.read.two (h.read.tag a.test (h.read.shape.bit t.tag)) (h.pointUsed (a.read t u))

theorem distinct : h.read.num DiagramForcing.Two.hi ≠ h.read.num DiagramForcing.Two.lo :=
  fun l => DiagramForcing.Two.noConfusion (h.read.num_inj a.test (h.read.shape.bit _) (h.read.shape.bit _) l)

theorem copies {U : Above q → R.I → Prop} {O : R.V e}
    (z : Decodes h (Tokens.simple U) point (Material.el O)) :
    Decodes h (Tokens.simple fun r => Assemble.twoCopies (U r)) twin
      (Material.copies (h.read.num DiagramForcing.Two.hi) (h.read.num DiagramForcing.Two.lo) O) where
  names v := by
    constructor
    · rintro ⟨d,l,f⟩
      obtain ⟨r,i,b,c,k,rfl⟩ := (z.names _).mp l
      have choose (u : DiagramForcing.Two) (x : v = pair (h.read.num u) (h.labAt i)) :
          v = h.read.see (twin (pack u i)) := x.trans (a.readTwin h (a.make _ c u)).symm
      rcases f with f|f
      · exact ⟨r,pack DiagramForcing.Two.hi i,b,a.make _ c _,fun _ => k,choose DiagramForcing.Two.hi f⟩
      exact ⟨r,pack DiagramForcing.Two.lo i,b,a.make _ c _,fun _ => k,choose DiagramForcing.Two.lo f⟩
    rintro ⟨r,t,b,c,k,rfl⟩
    refine ⟨_,(z.names _).mpr ⟨r,t.data PUnit.unit,b,a.read _ c,k PUnit.unit,rfl⟩,?_⟩
    rw [a.readTwin h c]
    cases t.tag
    · exact .inr rfl
    exact .inl rfl
  same := by
    intro r s v u t _ _ _ l k _ _ _ _
    constructor
    · exact fun b => congrArg (fun t => h.read.see (twin t)) b
    intro eq
    rw [a.readTwin h l,a.readTwin h k] at eq
    obtain ⟨c,d⟩ := pair_eq eq
    exact Ground.Packet.ext (h.read.num_inj a.test (h.read.shape.bit _) (h.read.shape.bit _) c)
      (fun _ => h.distinct (a.read _ l) (a.read _ k) d)

end Doubles
end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Suborder.Frame
#print axioms Doubles.copies
