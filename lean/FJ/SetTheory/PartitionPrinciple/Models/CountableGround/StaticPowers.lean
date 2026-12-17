import FJ.SetTheory.PartitionPrinciple.Models.Wide.OpenGraph
import FJ.SetTheory.PartitionPrinciple.Forcing.Queries.BothPowers

/-! The clauses for parent and combined packets use fixed token sets.
Their interpretation does not require a list of tests for all positions. -/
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

theorem constantValid {W : Type 1} [Action H W] (X : Labels J q H B.Trial W M)
    (Y : Labels J q H B.Trial I M) (t : Atlas.Constant X.names) (u : Atlas.Constant Y.names)
    (a : Arrays.tests (k.routed B) X.names Y.names) :
    B.Valid (fun x => Tokens.simple (X.items x).has) (fun x => (Y.items x).has)
      ((k.routed B).phi X.names Y.names) where
  moves g x r w i := ((k.routed B).phi_move X.names Y.names g x r w i).mpr
  names x := ((a x).change (X.simpleTokens x) (Y.simpleTokens x)).names
  compare x := ((a x).change (X.simpleTokens x) (Y.simpleTokens x)).compare
  dense c r w := by
    by_cases l : ∃ x : B.Trial, (X.items x).has r w
    · obtain ⟨x,l⟩ := l
      let P := Atlas.atPoint X.names x
      let Q := Atlas.atPoint Y.names x
      let j : P.family.atD r := ⟨w,l⟩
      let path := (k.routed B).routes
      obtain ⟨b,h,z,_,same⟩ := B.decidePath Z.paths (fun v => (k.stabilizers v).take)
        c (P.family.support j) Z.encoder k.order.slots
      obtain ⟨i,edge⟩ := (a z).appears r w (by
        change ∃ v, (Atlas.atPoint X.names z).means r w v
        rw [t z x]
        exact ⟨j,rfl⟩)
      refine ⟨b.val,h,.inl ⟨i,?_⟩⟩
      intro y f
      change (Atlas.atPoint X.names z).edge (Atlas.atPoint Y.names z)
        Z.encoder k.order.slots (path z) r w i at edge
      change (Atlas.atPoint X.names y).edge (Atlas.atPoint Y.names y)
        Z.encoder k.order.slots (path y) r w i
      rw [t z x,u z x] at edge
      rw [t y x,u y x]
      obtain ⟨j',m,l',n,eq,e⟩ := edge
      have jj : j' = j := X.unambiguous l' rfl
      subst j'
      refine ⟨j,m,l',n,eq,?_⟩
      have v := same y f
      rw [← P.code Z.encoder (path z) (path y) j v,
        ← Q.code Z.encoder (path z) (path y) m (by rw [eq]; exact v),
        ← Q.used Z.encoder (path z) (path y) v]
      exact e
    exact ⟨c.val,Bits.Extends.self _,.inr fun x _ d => l ⟨x,d⟩⟩

variable {T E : Type 1} (pack : T → (E → M) → M)
    (inj : ∀ {a b x y}, pack a x = pack b y → a = b ∧ x = y)

theorem validParents :
    B.Valid (fun _ => Tokens.simple (packets T E (inParents Z))) (fun _ => inParents Z)
      ((k.routed B).phi ((Z.parents.singles Z.pos.fix).tagged Z.pos pack inj).names
        (parents Z).names) :=
  k.constantValid B _ _ (fun _ _ => rfl) (fun _ _ => rfl)
    (parentPower (Z:=Z) (k.routed B) pack inj)

theorem validBoth :
    B.Valid (fun _ => Tokens.simple (packets T E (combined Z))) (fun _ => combined Z)
      ((k.routed B).phi ((Arrays.together Z).tagged Z.pos pack inj).names
        (top Z.parents Z.pos).names) :=
  k.constantValid B _ _ (fun _ _ => rfl) (fun _ _ => rfl)
    (anyPower (Z:=Z) (k.routed B) (Arrays.together Z) pack inj)

end Rules
end
end DiagramForcing.Ground
