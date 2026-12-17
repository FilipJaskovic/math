import FJ.SetTheory.PartitionPrinciple.Models.Wide.Identify

/-! Only one representative per orbit of a vertex together with a binary
condition is needed to colour the possible identifiers. The side of the
vertex need not be included in the count. -/

namespace DiagramForcing.Ground
open DiagramStage.Construction DiagramSelection LocalClasses
open LiftedProbe (Order)
noncomputable section
variable [ArraySize] {D I G H M V A : Type 1} [Order D] [Group G]
  [Action G I] [Action G D] [OrderedAction G D] [Group H] [Action H I]
  {J : Ground D I G} {p q : D} [Action H (Above q)] [OrderedAction H (Above q)]
  {full : D → Prop}
local notation "K" => ArraySize.K

open Arrays Rows.Presentation Language
def OrbitBound (H M D I : Type 1) [Order D] [Group H] [Action H D] [OrderedAction H D]
    [Action H I] :=
  ∃ allowed : Vertex D × Bits I K → Prop, Size M (Subtype allowed) ∧
    ∀ v : Vertex D, ∀ c : Bits I K, ∃ g : H, allowed (g • v,g • c)

namespace Rules
variable {Z : Data J p q H K M V A full} (k : Rules Z) (B : Basis H I K)

variable (S : Single J q H B.Trial) (x : B.Trial) (v : Vertex (Above q))


theorem namedMoves (g : H) {n i} (a : k.named B S x v n i) :
    k.named B S (g • x) (g • v) n (g • i) := by
  obtain ⟨⟨w,t⟩,rfl,rfl⟩ := a
  let Y := (S.labels Z.pos).display
  refine ⟨⟨(Y.act g x).atR w,?_⟩,rfl,(k.routed B).keep Y g w⟩
  exact ((Y.act g x).support w).trans (congrArg (g • ·) t)

def codesAt (s : Vertex (Above q) × Bits I K) :=
  B.available (fun x => k.named B S x s.1) s.2

theorem moveCodes (c : Bits I K) (g : H) (n : M) (a : k.codesAt B S (v,c) n) :
    k.codesAt B S (g • v,g • c) n := by
  obtain ⟨d,i,b,h⟩ := a
  refine ⟨g • d,g • i,Bits.shiftExtends g b,?_⟩
  intro y u
  let z := Inv.inv g • y
  have eq : g • z = y := undoAct g y
  have l := Bits.shiftRead B.input g d z
  rw [eq] at l
  have t := k.namedMoves B S z v g (h z (l.mp u))
  rwa [eq] at t

theorem sameCodes (c : Bits I K) (g : H) :
    k.codesAt B S (v,c) = k.codesAt B S (g • v,g • c) := by
  funext n
  apply propext
  refine ⟨k.moveCodes B S v c g n,fun t => ?_⟩
  have h := k.moveCodes B S _ _ (Inv.inv g) n t
  rwa [cancelAct,cancelAct] at h

theorem orbitBudget (b : OrbitBound H M (Above q) I) (side : Vertex (Above q) → Prop) :
    Size M (Subtype (B.catalogue (fun v : Subtype side => fun x => k.named B S x v.val))) := by
  obtain ⟨allowed,m,h⟩ := b
  let Q (v : Subtype side) (x : B.Trial) := k.named B S x v.val
  have t (e : Subtype (B.catalogue Q)) :
      ∃ r : Subtype allowed, e.val = k.codesAt B S r.val := by
    obtain ⟨v,c,d⟩ := e.property
    obtain ⟨g,u⟩ := h v.val c.val
    exact ⟨⟨_,u⟩,d.trans (k.sameCodes B S v.val c.val g)⟩
  apply m.via (fun e => Classical.choose (t e))
  intro e f a
  exact Subtype.ext ((Classical.choose_spec (t e)).trans
    ((congrArg (fun r : Subtype allowed => k.codesAt B S r.val) a).trans
      (Classical.choose_spec (t f)).symm))

end Rules
end
end DiagramForcing.Ground
