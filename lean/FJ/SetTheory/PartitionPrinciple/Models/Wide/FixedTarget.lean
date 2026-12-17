import FJ.SetTheory.PartitionPrinciple.Models.Wide.FixIdentifier

/-! A static label is determined by its support, the chosen path
and an index into the occupied codes. These data have short decisions. -/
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

variable (R : Rows J K q)
  {r s t : Above q} {i j : I} {F : I → K → Bool}

variable (S : Single J q H B.Trial)

def output (x : B.Trial) (r : Above q) (j : I) (v : Vertex (Above q)) (m : M) :=
  let P := Atlas.atPoint (S.labels Z.pos).names x
  let b := P.read.ids Z.encoder ((k.routed B).routes x)
  ∃ a : P.family.atD r, P.means r j a ∧ P.family.support a = v ∧
    Large (b.used v) ∧ b.run a = k.order.slots.next (b.used v) m

theorem outputExists {v : Vertex (Above q)} (x : B.Trial) (m : M)
    (a : S.Pool M x v) : ∃ j, k.output B S x v.root j v m := by
  let P := Atlas.atPoint (S.labels Z.pos).names x
  let b := P.read.ids Z.encoder ((k.routed B).routes x)
  obtain ⟨f,i⟩ := S.realizes Z.pos a
  have l : Large (b.used v) :=
    ⟨fun n => b.run (f n).val,fun g h e =>
      i (Subtype.ext (b.separates ((f g).property.trans (f h).property.symm) e)),
        fun n => ⟨f n,rfl⟩⟩
  obtain ⟨y,e⟩ := k.order.slots.inside l m
  exact ⟨y.val.val,y.val,rfl,y.property,l,e⟩

theorem outputFixed (t : Atlas.Constant (S.labels Z.pos).names) {v : Vertex (Above q)}
    (x y : B.Trial) {m : M} (l : k.output B S x r j v m)
    (e : ((k.routed B).routes x).atV v = ((k.routed B).routes y).atV v) :
    k.output B S y r j v m := by
  let P := Atlas.atPoint (S.labels Z.pos).names x
  let u := (k.routed B).routes
  obtain ⟨a,b,p,g,z⟩ := l
  dsimp only [output]
  rw [t y x,← P.used Z.encoder (u x) (u y) e]
  exact ⟨a,b,p,g,(P.code Z.encoder (u x) (u y) a (by rw [p]; exact e)).symm.trans z⟩

def toLabel (x : B.Trial) (r : Above q) (i j : I) :=
  ∃ l : liveAt R x.val r i, ∃ a : ((S.view Z.pos).localAt x).atD r, a.val = j ∧
    (k.reading R x.val).maps Z.encoder ((k.routed B).routes x)
      ((k.routed B).code (S.view Z.pos) x) k.order.slots (r:=r) (cls R l) a

theorem toLabelOpen (t : Atlas.Constant (S.labels Z.pos).names)
    (enough : ∀ x : B.Trial, ∀ r i, ∀ h : liveAt R x.val r i,
      S.Pool M x ((R.family x.val Z.pos.cap).support (r:=r) (cls R h)))
    (c : B.Below) (l : B.onAll c.val (fun x => liveAt R x.val r i)) :
    ∃ d, c.val.Extends d ∧ ∃ j, B.onAll d (fun x => k.toLabel B R S x r i j) := by
  obtain ⟨d,v,t₀,m,b,rfl,u⟩ := k.fixIdentifier B R c l
  obtain ⟨x,h⟩ := B.hasTrial (c.property.next b)
  have a := l x (b.readBelow h)
  have p := enough x _ _ a
  obtain ⟨e,y,_⟩ := u x h a
  rw [e] at p
  obtain ⟨j,z⟩ := k.outputExists B S x m p
  refine ⟨d,b,j,fun x' h' => ?_⟩
  have a' := l x' (b.readBelow h')
  obtain ⟨e',y',s⟩ := u x' h' a'
  obtain ⟨f,g,o,w',q⟩ := k.outputFixed B S t x x' z (y.trans y'.symm)
  refine ⟨a',f,Eq.symm g,o.trans e'.symm,?_,m,s,?_⟩
  · rw [e']; exact w'
  rw [e']; exact q

end Rules
end
end DiagramForcing.Ground
