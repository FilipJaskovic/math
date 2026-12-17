import FJ.SetTheory.PartitionPrinciple.OneSort.Comparisons
import FJ.SetTheory.PartitionPrinciple.OneSort.NoOrder
import FJ.SetTheory.PartitionPrinciple.Cardinals.SingleSums

/-! The single-sort comparison suffices for the seed criterion. Applying it
to equality twice identifies every nonwellorderable subset with the seed. -/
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

open Material.Cardinals

def succeeds (x y : R.Point) (e : State R.Pos R.I) :=
  ∀ h : Good R e, ∀ [Material.Sets (R.V e)], Input h x y →
    Compare.Local (h.read.see x) (h.read.see y) (h.sort true)

theorem handles [SmallFrame R] {x y : R.Point} (u : R.names.old x) (v : R.names.old y) :
    Possible (succeeds x y) := by
  have w := Compare.prepare (inputPinned u v) (inputChild x y)
  let s (m : R.P) := Classical.choose (w m)
  have l (m : R.P) : m ≤ (s m).endMark :=
    trans (Classical.choose_spec (w m)) (s m).later
  exact (hitImage (fun m => (s m).endMark) l).under fun m => (s m).internal

theorem homogeneous (R : Frame S) [SmallFrame R] : Possible (fun e => ∀ h : Good R e, Located R e →
    ∀ [Material.Sets (R.V e)] [Material.Pairing (R.V e)] [Base (R.V e)],
      ¬WO (h.sort false) ∧ Homogeneous (h.sort false)) := by
  have a : Possible (fun e => ∀ x, Used R.names e x →
      ∀ y, Used R.names e y → succeeds x y e) :=
    liftName fun _ u => liftName fun _ v => handles u v
  apply (a.and (R.colourSeed.and (Outside.positive R))).map
  intro e t h f _ _ _
  have test : ∀ X Y, Material.sub X (h.sort false) → Material.Partition X Y →
      Compare.Local X Y (h.sort true) := by
    intro X Y sub p
    obtain ⟨x,u,rfl⟩ := h.read.total X
    obtain ⟨y,v,rfl⟩ := h.read.total Y
    exact t.1 x u y v h ⟨f,u,v,sub,p⟩
  have seed := t.2.1 h f.toSides
  have n := t.2.2 h f.toSides
  refine ⟨n,seed,Material.pp seed ?_,?_⟩
  · intro d e b p
    rcases test _ _ b p with ⟨_,o⟩|⟨_,_,r,s⟩
    · exact p.ordered (fun _ => id) o
    obtain ⟨_,_,g⟩ := r.compose s (a:=Material.Sets.power d) (b:=d)
      (fun _ z => p.typed z) (fun _ z => z)
    exact p.byRows g
  intro X b no
  obtain ⟨_,p,q⟩ := equalityOn (h.sort false)
  obtain ⟨_,_,r,_⟩ := (test _ _ (fun _ => id) p).resolve_left n
  obtain ⟨_,p',_⟩ := equalityOn X
  obtain ⟨_,_,_,s⟩ := (test _ _ b p').resolve_left no
  exact ⟨sub_le b,(singletonRows q r).trans s.cleaned⟩

end Construction.Plain
end
end DiagramStage
