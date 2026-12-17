import FJ.SetTheory.PartitionPrinciple.Models.Consequences.Preservation

/-! A ground alphabet for all the ordinals occurring in one name.
We bound the branching of the entire name in the ground, then label
the nodes from below in the successor wellorder. This works even if
the selected interpretation omits some of its predecessors. -/
namespace DiagramStage.Construction
open CountableGround Event SymmetricTree Tree Event.Stage
open Material Material.Cardinals
noncomputable section

variable [ArraySize] {μ N : Type 1} [DiagramStage.Index μ] [Columns μ]

namespace Setup.Suborder.Frame.Old
variable {S : Setup μ N} {R : Frame S} {e : State R.D R.I}
open Zermelo (earlier)

private def Branches (M : Type 1) : Name R.C → Prop
  | .node ι _ child => Size M ι ∧ ∀ i, Branches M (child i)

private theorem enlarge {M L : Type 1} (b : Size L M) (x : R.Point) :
    Branches M x → Branches L x := by
  induction x with
  | node ι s child ih =>
    rintro ⟨a,k⟩
    exact ⟨b.under a,fun i => ih i (k i)⟩

private theorem branching (x : R.Point) :
    ∃ M : Type 1, DiagramStage.Construction.Pairing M ∧ Branches M x := by
  induction x with
  | node ι s child ih =>
    let L (i : ι) := Classical.choose (ih i)
    let M := GroundOmega ⊕ (Σ i, Option (L i))
    have n : Size M Nat :=
      ⟨fun k => .inl ⟨k⟩,fun _ _ a => congrArg ULift.down (Sum.inl.inj a)⟩
    have b : Size M ι :=
      ⟨fun i => .inr ⟨i,none⟩,fun _ _ a => (Sigma.mk.inj (Sum.inr.inj a)).1⟩
    have c (i : ι) : Size M (L i) := by
      refine ⟨fun u => .inr ⟨i,some u⟩,?_⟩
      exact fun _ _ a => Option.some.inj (eq_of_heq (Sigma.mk.inj (Sum.inr.inj a)).2)
    exact ⟨M,Pairing.infinite n,b,
      fun i => enlarge (R:=R) (c i) _ (Classical.choose_spec (ih i)).2⟩

/-- A transitive set of transitive sets, in the well-founded model. -/
def IsOrdinal {V : Type 2} [Language V] (z : V) : Prop :=
  TransitiveSet z ∧ ∀ x, x ∈ z → TransitiveSet x

/-- The reflexive transitive closure of membership. -/
inductive Occurs {V : Type 2} [Language V] (a : V) : V → Prop
  | self : Occurs a a
  | step {x z : V} : x ∈ z → Occurs a x → Occurs a z

variable {M A : Type 1}

private def Labels (h : Good R e) (z : R.V e) (t : A) :=
  ∀ a, Occurs a z → IsOrdinal a →
    ∃ i, has e i ∧ (earlier i t ∨ i = t) ∧ a = h.read.num i

private theorem initialPart (h : Good R e) [Sets (R.V e)]
    (v : Digits R.C A e) (t : A) (u : has e t) (z : R.V e)
    (k : TransitiveSet z) (b : sub z (h.read.num t)) :
    ∃ i, has e i ∧ (earlier i t ∨ i = t) ∧ z = h.read.num i := by
  have m : ∃ i : A, has e i ∧ h.read.num i ∉ z :=
    ⟨t,u,fun a => Reader.noLoop _ (b _ a)⟩
  obtain ⟨i,⟨l,w⟩,first⟩ := Zermelo.first _ m
  refine ⟨i,l,(Zermelo.line i t).imp_right fun g =>
    g.resolve_right (fun a => first t a ⟨u,fun f => Reader.noLoop _ (b _ f)⟩),?_⟩
  apply Sets.ext
  intro y
  rw [members h v l]
  constructor
  · intro f
    obtain ⟨j,o,_,rfl⟩ := (members h v u _).mp (b _ f)
    rcases Zermelo.line j i with p|rfl|p
    · exact ⟨_,o,p,rfl⟩
    · exact (w f).elim
    exact (w (k _ f _ (h.read.lt v o l p))).elim
  rintro ⟨j,o,p,rfl⟩
  exact Classical.byContradiction fun a => first j p ⟨o,a⟩

private theorem labelled (m : DiagramStage.Construction.Pairing M) (x : R.Point)
    (b : Branches M x) :
    ∃ t : AboveSize M, Possible (fun e => has e t.key ∧
      ∀ h : Good R e, ∀ [Sets (R.V e)], Used R.names e x → Labels h (h.read.see x) t.key) := by
  induction x with
  | node ι s child ih =>
    let g i := ih i (b.2 i)
    let a i := Classical.choose (g i)
    obtain ⟨t,w⟩ := AboveSize.boundedBy m b.1 a
    refine ⟨t,?_⟩
    apply ((Possible.haveAt t.key).and ((digitTest R.C (M → Prop)).and
      (Possible.each fun i => Classical.choose_spec (g i)))).map
    rintro e ⟨u,v,c⟩
    refine ⟨u,?_⟩
    intro h _ d
    have step (y) (f : y ∈ h.read.see (node ι s child)) (z) (l : Occurs z y)
        (o : IsOrdinal z) : ∃ j, has e j ∧ earlier j t.key ∧ z = h.read.num j := by
      obtain ⟨i,r,_,rfl⟩ := (h.read.entry d _).mp f
      obtain ⟨j,k,p|p,rfl⟩ := (c i r).2 h (d.below h.read.shape r) z l o
      · exact ⟨_,k,Zermelo.trans p (w i),rfl⟩
      exact ⟨_,k,p.symm ▸ (show earlier (a i).key t.key from w i),rfl⟩
    intro z k o
    cases k with
    | self =>
      apply initialPart h v t.key u _ o.1
      intro y f
      have j : IsOrdinal y := ⟨o.2 _ f,fun _ q => o.2 _ (o.1 _ f _ q)⟩
      exact (members h v u _).mpr (step y f y .self j)
    | step f l =>
      obtain ⟨j,k,p,rfl⟩ := step _ f _ l o
      exact ⟨_,k,.inl p,rfl⟩

def AlphabetFor (h : Good R e) (z : R.V e) (A : Type 1) :=
  ∀ a, Occurs a z → IsOrdinal a → ∃ i : A, has e i ∧ a = h.read.num i

theorem ordinalLabels (R : Frame S) : Possible (fun e => ∀ h : Good R e, ∀ [Sets (R.V e)],
    ∀ z : R.V e, ∃ A : Type 1, has₁ e A ∧ AlphabetFor h z A) := by
  have k : Possible (fun e => ∀ x, has₁ e x → Used R.names e x →
      ∀ h : Good R e, ∀ [Sets (R.V e)], ∃ A : Type 1, has₁ e A ∧ AlphabetFor h (h.read.see x) A) := by
    apply Possible.each₁
    intro x
    obtain ⟨M,m,b⟩ := branching (R:=R) x
    obtain ⟨t,w⟩ := labelled (R:=R) m x b
    apply (w.and (Possible.haveAt₁ (M → Prop))).map
    intro e g u h _
    refine ⟨_,g.2,?_⟩
    intro a f o
    obtain ⟨i,r,_,l⟩ := g.1.2 h u a f o
    exact ⟨i,r,l⟩
  apply k.map
  intro e v h _ z
  obtain ⟨x,u,rfl⟩ := h.read.total z
  exact v x u.active u h

end Setup.Suborder.Frame.Old
end
end DiagramStage.Construction
