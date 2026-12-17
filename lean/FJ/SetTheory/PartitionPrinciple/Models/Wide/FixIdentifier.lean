import FJ.SetTheory.PartitionPrinciple.Models.Wide.Candidates

/-! Fix the support, then the path, then the eventual sequence of
class records. All three decisions hold on a single basic neighbourhood. -/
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

theorem fixSequence (c : B.Below)
    (l : B.onAll c.val (fun x => liveAt R x.val r i))
    (v : Vertex (Above q))
    (a : ∀ x : B.Trial, c.val.Read x.val → ∀ g : liveAt R x.val r i,
      (R.family x.val Z.pos.cap).support (r:=r) (cls R g) = v)
    (t : Nat → Above q) (e : ∃ N, ∀ n ≥ N, v.has (t n)) :
    ∃ d m, c.val.Extends d ∧ B.onAll d (fun x => ∀ g : liveAt R x.val r i,
      ∀ u : Routes (Above q), u.atV v = t →
        (k.reading R x.val).spells Z.encoder u (r:=r) (cls R g) m) := by
  obtain ⟨N,e⟩ := e
  let Q (n : Nat) (b : Option M) (d : Bits I K) :=
    n ≥ N → ∃ m, b = some m ∧ B.onAll d (fun x => ∀ g : liveAt R x.val r i,
      (k.reading R x.val).shows (r:=r) (cls R g) (t n) m)
  have dense (n : Nat) : c.val.Dense (fun d => ∃ b, Q n b d) := by
    intro d j
    by_cases o : n ≥ N
    · have y : B.onAll d (fun x => occursAt R x.val r i (t n)) := by
        intro x h
        have g := l x (j.readBelow h)
        apply (occurs R g _ Z.pos.cap).mp
        change ((R.family x.val Z.pos.cap).support (r:=r) (cls R g)).has (t n)
        rw [a x (j.readBelow h) g]
        exact e n o
      obtain ⟨p,m,z,h⟩ := k.chooseRecord B R ⟨d,c.property.next j⟩
        (fun x r => l x (j.readBelow r)) y
      exact ⟨p,z,some m,fun _ => ⟨m,rfl,h⟩⟩
    exact ⟨d,Bits.Extends.self _,none,fun t => (o t).elim⟩
  have up {n b d d'} (h : Q n b d) (y : d.Extends d') : Q n b d' := by
    intro o
    obtain ⟨m,t,g⟩ := h o
    exact ⟨m,t,fun x h => g x (y.readBelow h)⟩
  obtain ⟨d,p,f,h⟩ := Bits.simultaneous (R:=Q) dense up c.val (Bits.Extends.self _)
  refine ⟨d,Z.encoder.run f,p,fun x b g u y => ⟨f,rfl,N,fun n z => ?_⟩⟩
  obtain ⟨m,j,o⟩ := h n z
  rw [a x (p.readBelow b) g,y]
  exact ⟨m,j,o x b g⟩

theorem fixIdentifier (c : B.Below)
    (l : B.onAll c.val (fun x => liveAt R x.val r i)) :
    ∃ d, ∃ v : Vertex (Above q), ∃ t m, c.val.Extends d ∧ v.root = r ∧
      B.onAll d (fun x => ∀ g : liveAt R x.val r i,
        (R.family x.val Z.pos.cap).support (r:=r) (cls R g) = v ∧
        ((k.routed B).routes x).atV v = t ∧
        (k.reading R x.val).spells Z.encoder ((k.routed B).routes x) (r:=r) (cls R g) m) := by
  obtain ⟨d,v,y,j,o⟩ := fixesVertex (Z:=Z) B R c l
  obtain ⟨b,g,x,_,same⟩ := B.decidePath Z.paths (fun v => (k.stabilizers v).take)
    ⟨d,c.property.next y⟩ v Z.encoder k.order.slots
  let u := (k.routed B).routes x
  obtain ⟨z,m,p,t⟩ := k.fixSequence B R b
    (fun x e => l x ((y.next g).readBelow e)) v
    (fun x e => o x (g.readBelow e)) (u.atV v) (u.inside v)
  refine ⟨z,v,u.atV v,m,(y.next g).next p,j,fun x' e f => ?_⟩
  have a := (same x' (p.readBelow e)).symm
  exact ⟨o x' ((g.next p).readBelow e) f,a,t x' e f _ a⟩

end Rules
end
end DiagramForcing.Ground
