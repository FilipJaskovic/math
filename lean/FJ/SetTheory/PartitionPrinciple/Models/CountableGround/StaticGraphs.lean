import FJ.SetTheory.PartitionPrinciple.Models.Full.Routes

/-! For two constant displays the graph on a fixed pair of tokens only
depends on the route through their common support. Changing a route away from
this support leaves the identifier and the available slots unchanged. -/
namespace DiagramForcing
open DiagramStage.Construction DiagramSelection LocalClasses
open LiftedProbe (Order)
noncomputable section
variable [ArraySize] {I G Ω : Type 1} [Group G] [Action G I] [Action G Ω]
local notation "K" => ArraySize.K

variable {D M W Z : Type 1} [Order D] [Action G D] [OrderedAction G D]

structure Atlas (D M W : Type 1) [Order D] where
  family : Family D
  read : Reading family M
  means : ∀ r, W → family.atD r → Prop

namespace Atlas

def atPoint {S : Display G Ω D M} (X : Names S W) (u : Ω) : Atlas D M W :=
  ⟨S.localAt u,S.read u,X.means u⟩

def Constant {S : Display G Ω D M} (X : Names S W) :=
  ∀ u v, atPoint X u = atPoint X v

variable (X : Atlas D M W) (Y : Atlas D M Z) (f : Encoder M) (s : Slots M)
  (p q : Routes D)

def edge (r : D) (w : W) (z : Z) :=
  ∃ x y, X.means r w x ∧ Y.means r z y ∧ (X.read.ids f p).maps (Y.read.ids f p) s x y

omit [ArraySize] in
theorem code {r : D} (x : X.family.atD r)
    (e : p.atV (X.family.support x) = q.atV (X.family.support x)) :
    (X.read.ids f p).run x = (X.read.ids f q).run x := by
  apply congrArg f.run
  funext n
  exact congrArg (X.read.read x) (congrFun e n)

omit [ArraySize] in
theorem used {v : Vertex D} (e : p.atV v = q.atV v) :
    (X.read.ids f p).used v = (X.read.ids f q).used v := by
  funext i
  unfold Ids.used
  apply propext
  apply exists_congr
  intro x
  rw [X.code f p q x.val (by rw [x.property,e])]

end Atlas

end
end DiagramForcing
