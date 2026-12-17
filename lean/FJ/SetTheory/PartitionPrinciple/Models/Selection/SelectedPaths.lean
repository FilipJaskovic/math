import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedStabilizers

/-! Transfer the countable chain and the countable bound on its
residual symmetries. Base vertices and connecting permutations are
then chosen for the smaller group itself. -/

namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable {M N κ : Type 1} [Index M]

open CountableGround.Closure
namespace Setup
variable {S : Setup M N}
namespace Suborder

namespace Frame
variable {R : Frame S}

variable {q : R.D} {r s : Above q} {v w : Vertex (Above q)}

theorem transfer (u : Spine (extend v)) :
    ∃ s : Spine v, ∀ n, up (s.step n).root = (u.step n).root := by
  have h n : ∃ x, v.has x ∧ up x = (u.step n).root := (u.here n).covers
  let t n := Classical.choose (h n)
  have a n : v.has (t n) := (Classical.choose_spec (h n)).1
  have b n : up (t n) = (u.step n).root := (Classical.choose_spec (h n)).2
  have below i j (e : i ≤ j) : t j ≤ t i := by
    change up (t j) ≤ up (t i)
    rw [b,b]
    exact (u.down i j e).below
  have reach x (w : v.has x) : ∃ n, t n ≤ x := by
    obtain ⟨n,k⟩ := u.covers (up x) (hasUp.mpr w)
    rw [← b] at k
    exact ⟨n,k⟩
  exact ⟨⟨fun i => v.restrict (a i),fun i => v.contract (a i),
    fun i j e => (v.contract (a j)).comparable (v.contract (a i)) (below _ _ e),
    reach⟩,b⟩

theorem short (v : Vertex (Above q)) :
    ∃ p : Spine v, p.Short (sitesAt q) (H q) := by
  obtain ⟨a⟩ := listing S.D.gauge (extend v)
  obtain ⟨j,e⟩ := transfer a.path
  obtain ⟨c,m⟩ := a.short (permutations N) S.D.history
  refine ⟨j,fun g => c (bigLoop g),?_⟩
  intro g h w
  obtain ⟨k,l⟩ := m (bigLoop g) (bigLoop h) w
  refine ⟨k,fun i t => eqI (l (R.forget i) ?_)⟩
  rw [← e]
  exact t

variable [Capacity M]

def paths (q : R.D) : Routes.Fixed (H q) (Above q) R.I :=
  Classical.choice (Routes.build (sitesAt q) (fun d => someAt d.val) rigid
    (fun _ h => ⟨_,Classical.choose_spec h⟩) short)

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction

#print axioms DiagramStage.Construction.Setup.Suborder.Frame.paths
