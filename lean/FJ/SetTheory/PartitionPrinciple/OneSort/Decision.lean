import FJ.SetTheory.PartitionPrinciple.OneSort.NoOrder
import FJ.SetTheory.PartitionPrinciple.OneSort.LowCases
import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedBounded

/-! A single decision about labels outside the support suffices here. -/
namespace DiagramStage
open LiftedProbe HorizontalProbe HorizontalWords
open Order (trans)
open DiagramStage.System (endpt root fits source)
noncomputable section
namespace Construction.Plain
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
open Setup.Suborder.Frame
open Setup.Suborder
variable [ArraySize] [ClosedRows ArraySize.K] {N : Type 1} {S : Setup ArraySize.K N OneSort} {R : Frame S}

open CountableGround Event SymmetricTree Tree Name Event.Stage
open ProductName SymmetricTree.Stock
variable {e : State R.Pos R.I} {p q : R.Pos} {i j : R.I}

open Ground Ground.Arrays

instance plainOn (q : R.Pos) : Action (H (R:=R) q) (Above q) :=
  inferInstanceAs (Action (H (R:=R) q) (Above (D:=D R) q))

instance plainAct (q : R.Pos) : OrderedAction (H (R:=R) q) (Above q) :=
  inferInstanceAs (OrderedAction (H (R:=R) q) (Above (D:=D R) q))

theorem moves (g : R.G) (u : R.board.Fix p g) (t : R.Pos) (i : R.I) :
    fresh p t i → fresh p (g • t) (g • i) := by
  rintro ⟨a,b,n⟩
  have l := OrderedAction.mono g a
  rw [R.board.rigidity g p u] at l
  refine ⟨l,(R.board.moved _ _ _).mpr b,fun k => n ?_⟩
  have h := u.inv _ k
  rw [cancelAct] at h
  exact h.symm ▸ k

structure Compare (m : Tests R) where
  a : R.P
  base : ∀ g, R.board.Fix a.dia g → m.agrees g
  q : R.Pos
  along : a.dia.tile.Along q.tile S.D.A.E
  child : only m
  split : (data along (Size.same ArraySize.K)).choice a.bits m.X

namespace Compare
variable {m : Tests R} (s : Compare m)

theorem prepare (x : pinned m) (y : only m) (b : R.P) :
    ∃ s : Compare m, b ≤ s.a := by
  obtain ⟨p,h⟩ := x
  obtain ⟨q,l,_,u⟩ := Presentation.merge b.dia p
  let t : R.P := ⟨q,b.bit,b.clear,fun w => R.board.mono l (b.covered w),b.thin⟩
  have k : ∀ g, R.board.Fix q g → m.agrees g := fun g a => h g (fun i v => a i (u _ v))
  obtain ⟨a,v,d,w⟩ := decideAt R.coverBits (a:=t) (p:=q) rfl (rows m q k).fixed moves
  obtain ⟨r,z⟩ := extra a.dia
  refine ⟨⟨a,fun g t => k g (d ▸ t),r,z,y,?_⟩,trans (show b ≤ t from ⟨l,id⟩) v⟩
  have j : Avoids a.dia m.X (fun _ _ => False) a.bits := by
    rintro _ _ _ ⟨_,f,_⟩
    exact f
  change Avoids q m.X (fresh q) a.bits ∨ a.bits.Dense (Witnessed m.X (fresh q)) at w
  rw [←d] at w
  exact w.elim (fun e => .inl ⟨j,e⟩) (fun e => .inr (.inl ⟨j,e⟩))

end Compare

end Construction.Plain
end
end DiagramStage
