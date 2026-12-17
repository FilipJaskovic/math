import FJ.SetTheory.PartitionPrinciple.Models.Wide.LeastEdges

/-! Open graphs from a fixed display into a varying set of labels.
On each exact support either an input is absent or its identifier
can be met by the least occupied identifier of its colour. -/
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

variable {W : Type 1} [Action H W] (L : Labels J q H B.Trial W M)
    {X : Table J K} (h : Supports p X) (f : M → M)

def fromLabel (x : B.Trial) (r : Above q) (w : W) (i : I) :=
  ∃ a : (L.display.localAt x).atD r, ∃ b : ((Z.book B.input h).display.localAt x).atD r,
    a.val = w ∧ b.val = i ∧
    ((k.routed B).code L.display x).coloured
      ((k.routed B).code (Z.book B.input h).display x) k.codes f a b

def source (x : B.Trial) (r : Above q) (w : W) (v : Vertex (Above q)) (m : M) :=
  let P := Atlas.atPoint L.names x
  ∃ a : P.family.atD r, P.means r w a ∧ P.family.support a = v ∧
    (P.read.ids Z.encoder ((k.routed B).routes x)).run a = m

theorem fixSource (t : Atlas.Constant L.names) (b : B.Below) (x : B.Trial)
    {r : Above q} {w : W} (l : (L.items x).has r w) :
    ∃ c : B.Below, ∃ v : Vertex (Above q), ∃ m, v.root = r ∧ b.val.Extends c.val ∧
      ∃ z : B.Trial, c.val.Read z.val ∧
      B.onAll c.val (fun y => k.source B L y r w v m) := by
  let P := Atlas.atPoint L.names x
  let a : P.family.atD r := ⟨w,l⟩
  let v := P.family.support a
  let u := (k.routed B).routes
  obtain ⟨c,g,z,f,same⟩ := B.decidePath Z.paths (fun v => (k.stabilizers v).take)
    b v Z.encoder k.order.slots
  refine ⟨c,v,(P.read.ids Z.encoder (u z)).run a,rfl,g,z,f,fun y e => ?_⟩
  dsimp only [source]
  rw [t y x]
  exact ⟨a,rfl,rfl,(P.code Z.encoder (u z) (u y) a (same y e)).symm⟩

theorem fromLabelValid (t : Atlas.Constant L.names)
    {side : Vertex (Above q) → Prop} (l : Limited L.display side)
    (g : k.supplies B h f side) :
    B.Valid (fun x => Tokens.simple (L.items x).has)
      (Z.items B.input h).atD (k.fromLabel B L h f) where
  moves := by
    rintro d x r w i ⟨a,b,rfl,rfl,z⟩
    let P := (Z.book B.input h).display
    let c := k.routed B
    exact ⟨_,_,rfl,rfl,Ids.moveEdge _ _ _ _ (L.display.act d x) (P.act d x)
      (c.code L.display (d • x)) (c.code P (d • x)) (c.keep L.display d) (c.keep P d) z⟩
  names := by
    rintro x r w i ⟨a,b,rfl,rfl,_⟩
    exact ⟨a.property,b.property⟩
  compare := by
    rintro x r s w i w' j t ⟨a,b,rfl,rfl,z⟩ ⟨a',b',rfl,rfl,z'⟩ e e'
    have same := Ids.equal _ _ _ _ (Ids.later _ _ _ _ e z) (Ids.later _ _ _ _ e' z')
    exact ⟨fun d => congrArg Subtype.val (same.mp (Subtype.ext d)),
      fun d => congrArg Subtype.val (same.mpr (Subtype.ext d))⟩
  dense := by
    intro c r w
    by_cases e : ∃ x : B.Trial, c.val.Read x.val ∧ (L.items x).has r w
    · obtain ⟨x,b,a⟩ := e
      obtain ⟨d,v,m,rfl,cp,x',u,j⟩ := k.fixSource B L t c x a
      have s : side v := by
        obtain ⟨a,_,z,_⟩ := j x' u
        exact l x' v ⟨⟨a,z⟩⟩
      obtain ⟨y,n,i,o,z⟩ := g v s d m
      refine ⟨y,cp.next o,.inl ⟨i,fun u e => ?_⟩⟩
      obtain ⟨a,h₁,h₂,h₃⟩ := j u (o.readBelow e)
      obtain ⟨⟨b,h₄,h₅⟩,h₆⟩ := z u e
      change (L.display.localAt u).support a = v at h₂
      change ((k.routed B).code L.display u).run a = m at h₃
      refine ⟨a,b.val,Eq.symm h₁,h₄,b.property.trans h₂.symm,?_⟩
      rw [h₂,h₃,h₅]
      exact h₆
    exact ⟨c.val,Bits.Extends.self _,.inr (fun y m v => e ⟨y,m,v⟩)⟩

variable [Columns M] [WideColumns M]
include k

theorem fromParents (w : OrbitBound H M (Above q) I)
    (yes : B.base.Dense (Witnessed X Z.near)) :
    ∃ E, B.Valid (fun _ => Tokens.simple (inParents Z)) (Z.items B.input h).atD E := by
  obtain ⟨f,u⟩ := k.colourSupply B h Z.lower w yes
  exact ⟨_,k.fromLabelValid B (parents Z) h f (fun _ _ => rfl)
    (fun x v ⟨a⟩ => Z.parents.all_flat Z.pos.fix Z.pos x v a) u⟩

theorem fromOutside (w : OrbitBound H M (Above q) I)
    (yes : B.base.Dense (Witnessed X Z.far)) :
    ∃ E, B.Valid (fun _ => Tokens.simple (fun r => Assemble.twoCopies (inOuter Z r)))
      (Z.items B.input h).atD E := by
  obtain ⟨f,u⟩ := k.colourSupply B h Z.upper w yes
  exact ⟨_,k.fromLabelValid B (extra Z k.twice) h f (fun _ _ => rfl)
    (Single.tags_far Z.pos k.twice.pack k.twice.inj Z.pos.fix PUnit.unit) u⟩

end Rules
end
end DiagramForcing.Ground
