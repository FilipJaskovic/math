import FJ.SetTheory.PartitionPrinciple.Models.Wide.PossibleCodes
import FJ.SetTheory.PartitionPrinciple.Forcing.Queries.BothPowers

/-! The position sequence of a label is unchanged if the path is
unchanged. Other labels may enter or leave the display. -/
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
namespace Rules
variable {Z : Data J p q H K M V A full} (k : Rules Z) (B : Basis H I K)

variable (S : Single J q H B.Trial) (x : B.Trial) (v : Vertex (Above q))

def named (n : M) (i : I) :=
  ∃ a : ((S.labels Z.pos).display.localAt x).Exact v, a.val.val = i ∧
    ((k.routed B).code (S.labels Z.pos).display x).run a.val = n

theorem uniqueName (n : M) (i j : I)
    (e : k.named B S x v n i) (l : k.named B S x v n j) : i = j := by
  obtain ⟨a,rfl,c⟩ := e
  obtain ⟨b,rfl,d⟩ := l
  exact congrArg Subtype.val (((k.routed B).code (S.labels Z.pos).display x).separates
    (a.property.trans b.property.symm) (c.trans d.symm))

theorem keepName {i : I} {n : M} (r : k.named B S x v n i)
    (y : B.Trial) (e : S.atD y v.root i)
    (same : ((k.routed B).routes x).atV v = ((k.routed B).routes y).atV v) :
    k.named B S y v n i := by
  obtain ⟨⟨a,u⟩,rfl,rfl⟩ := r
  let b : ((S.labels Z.pos).display.localAt y).atD v.root := ⟨a.val,e⟩
  have t := (S.profile Z.pos x v a).mp u
  have z := (S.profile Z.pos y v b).mpr t
  refine ⟨⟨b,z⟩,rfl,?_⟩
  apply (Z.encoder.separates _ _).mpr
  obtain ⟨N,p⟩ := ((k.routed B).routes x).inside v
  refine ⟨N,fun m h => ?_⟩
  unfold Reading.seq
  rw [u,z,← same]
  let s := ((k.routed B).routes x).atV v m
  have j : s ≤ v.root := v.inside (p m h)
  have w := (t s j).mp (p m h)
  have l (u : B.Trial) (a : ((S.labels Z.pos).display.localAt u).atD v.root)
      (a' : J.has s.val a.val) :
      ((S.labels Z.pos).display.read u).read a s = some (Z.pos.pos s a.val a') :=
    ((S.labels Z.pos).display.read u).known ⟨a.val,(S.agree j a').mpr a.property⟩ j
  exact (l y b w).trans (l x a w).symm

theorem settleNames
    (h : ∀ r i, B.locally (fun u => S.atD u r i)) :
    B.settles (fun u => k.named B S u v) := by
  intro c
  obtain ⟨b,m,z,_,w⟩ := B.decidePath Z.paths (fun v => (k.stabilizers v).take)
    c v Z.encoder k.order.slots
  refine ⟨b.val,m,?_⟩
  intro u f n i l
  have e : S.atD u v.root i := by
    obtain ⟨a,rfl,_⟩ := l
    exact a.val.property
  obtain ⟨d,g,p⟩ := h _ _ u e
  obtain ⟨a,j,t,_⟩ := Bits.addTo f g
  refine ⟨a,j,fun y r => k.keepName B S u v l y (p y (t.readBelow r)) ?_⟩
  exact (w u f).symm.trans (w y (j.readBelow r))

theorem labelOpen {X : Table J K} (l : Supports q X) (r : Above q) (i : I) :
    B.locally (fun u => (Single.subset Z.pos.fix B.input l).atD u r i) := by
  rintro u ⟨j,t,h,e,z⟩
  exact ⟨t.bits,e,fun _ f => ⟨j,t,h,f,z⟩⟩

end Rules
end
end DiagramForcing.Ground
