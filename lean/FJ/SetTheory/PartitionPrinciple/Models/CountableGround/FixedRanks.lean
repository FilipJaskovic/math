import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.StaticPowers
import FJ.SetTheory.PartitionPrinciple.Forcing.Queries.RankQuery

/-! Each identifier on a pair of positions is seen on an open set of
trials through a dense set of binary conditions. Translating the clauses preserves the identifier. -/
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

open RowRank
variable [Capacity M]

def rankSide : Clauses B.Below (Above q) (Address M I) I :=
  fun c r w j => ∀ x : B.Trial, c.val.Read x.val → codeAt Z.pos (k.routed B) x r w j

def rankTable := Fixing.translateLabels H (k.rankSide B)

theorem fixedRank (x : B.Trial) (r : Above q) (w : Address M I) (j : I) :
    (∃ c, c.val.Read x.val ∧ k.rankTable B c r w j) → codeAt Z.pos (k.routed B) x r w j := by
  · rintro ⟨_,b,g,d,r,w,j,h,rfl,rfl,rfl,rfl⟩
    let v := Inv.inv g • x
    have eq : g • v = x := undoAct g x
    have m := (B.through B.input).moves g v d
    rw [eq] at m
    have l := push Z.pos (k.routed B) v g r w j (h v (m.mp b))
    rwa [eq] at l

def getsRank (r : Above q) (i j : I) (x : B.Trial) :=
  J.has r.val i → J.has r.val j →
    ∃ m c, c.val.Read x.val ∧ k.rankTable B c r (atIndex i m) j

theorem rankDense (r : Above q) (i j : I) (c : Bits I K) :
    ∃ d, c.Extends d ∧ B.onAll d (k.getsRank B r i j) := by
  by_cases s : c.Agree B.base
  · obtain ⟨l,m,n⟩ := Bits.combine s
    by_cases t : J.has r.val i ∧ J.has r.val j
    · obtain ⟨a,b⟩ := t
      obtain ⟨x,_⟩ := B.hasTrial n
      let y := item Z.pos x (r:=r) a b
      let P := Atlas.atPoint (pairs Z.pos).names x
      obtain ⟨d,h,z,_,same⟩ := B.decidePath Z.paths (fun v => (k.stabilizers v).take)
        ⟨l,n⟩ (P.family.support y) Z.encoder k.order.slots
      let u := rank Z.pos (k.routed B) z (r:=r) a b
      refine ⟨d.val,m.next h,fun _ f _ _ => ⟨u,d,f,1,d,r,atIndex i u,j,?_,
        Action.ident _,Action.ident _,Action.ident _,Action.ident _⟩⟩
      intro v g
      exact ⟨a,b,(P.code Z.encoder ((k.routed B).routes z)
        ((k.routed B).routes v) y (same v g)).symm⟩
    exact ⟨c,Bits.Extends.self _,fun _ _ a b => (t ⟨a,b⟩).elim⟩
  exact ⟨c,Bits.Extends.self _,fun x l => (s (fun {i j b v} m n =>
    (l _ _ _ m).symm.trans (x.reads _ _ _ n))).elim⟩

end Rules
end
end DiagramForcing.Ground
