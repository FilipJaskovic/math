import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedOffers

/-! Use all digits in the list of candidates, with the partial
graph defined just at the labels of the chosen diagram. -/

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
variable {spec : Stage μ → Prop} {S : Setup μ N spec}
namespace Suborder

namespace Frame
variable [Presentation S] {R : Frame S}


open CountableGround Event SymmetricTree Tree Name Event.Stage
open ProductName SymmetricTree.Stock
variable {e : State R.Pos R.I} {p q : R.Pos} {i j : R.I}

variable {A : Type 1} {x : R.Point} {m : R.P}
namespace Pool
open Ground


def sheet (q : R.Pos) : Picture R R.I where
  used := R.board.has q
  mark _ := bareGuard q
  x := digit
  y := point

theorem supported (q : R.Pos) : (sheet q).Supported q where
  first _ _ := HS_constant _ _
  second _ _ := pointOld _
  shift g k i v := by
    have l : g • q = q := R.board.rigidity g q k
    have b : move g (point i) ≈ₜ point i := by
      have t := moveBadge (D:=R.Pos) g i
      rw [k i v] at t
      exact t
    exact ⟨i,v,(bareMove g q).trans (congrArg bareGuard l),move_constant _ _,b⟩

variable (h : Good R e) (r : (sheet q).ready e)
    (u : ListTest R.C R.I e) (b : ListTest R.C A e)

include r u in
theorem single : Material.single (h.read.see (sheet q).name) := by
  intro _ _ _ l w
  obtain ⟨i,a,_,_,c,rfl⟩ := (Picture.edges h r (supported q) _ _).mp l
  obtain ⟨j,f,_,_,d,rfl⟩ := (Picture.edges h r (supported q) _ _).mp w
  cases h.read.num_inj u.toDigits a f (c.symm.trans d)
  rfl

def enough (B z x : R.V e) [Material.Sets (R.V e)] :=
  Material.sub x (Material.Sets.prod z B) ∧ ∀ w, w ∈ z → ∃ y, Material.edge x w y

include b in
theorem possible [Material.Sets (R.V e)] (f : Sides R e) (v : Used R.names e x)
    (g : enough (h.sort false) (h.read.see (numbers R.C A)) (h.read.see x))
    (d : (R.run.filter e).seen m) (k : offered A x m e) :
    ∀ a : A, has e a → ∃ i, has e i ∧ R.board.has m.dia i ∧
      Basis.reads (R.run.filter e) (request x a i) := by
  rcases k with ⟨a,l,t⟩|k
  · have n := (h.read.hasNumber b _).mpr ⟨a,l,rfl⟩
    obtain ⟨y,w⟩ := g.2 _ n
    obtain ⟨_,_,_,z,o⟩ := Material.Sets.prod_mem.mp (g.1 _ w)
    cases (Material.Language.pair_eq o).2
    obtain ⟨i,j,_,rfl⟩ := (h.inSide f _ _).mp z
    obtain ⟨s,b,c⟩ := (reads h b v l j).mpr w
    obtain ⟨p,_,a',b'⟩ := (R.run.filter e).common _ _ d b
    exact (t p a' i (Value.stronger _ b' c)).elim
  exact k

end Pool
end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Suborder.Frame
#print axioms Pool.possible
