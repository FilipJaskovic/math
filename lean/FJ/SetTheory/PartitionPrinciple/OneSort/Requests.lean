import FJ.SetTheory.PartitionPrinciple.OneSort.Chart

/-! Saturated copy requests. A partial contraction in the extended vertex
is always bounded by one of its full contractions. -/
namespace DiagramStage
open LiftedProbe HorizontalProbe HorizontalWords
open Order (trans)
open DiagramStage.System (endpt root fits source)
noncomputable section
namespace Construction.Plain
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
open Setup.Suborder.Frame
variable {M N κ : Type 1} [Index M] {S : Setup M N OneSort} {R : Setup.Suborder.Frame S}


variable {p q t : D R} {v : Vertex (Above q)} {α β : S.D.A.P}

theorem cofull {f} (u : Uses (extend v) f) :
    ∃ g, Uses (extend v) g ∧ f ≤ g ∧ root g = endpt g := by
  obtain ⟨s,⟨_,r,w,z⟩,a⟩ := u
  obtain ⟨g,b⟩ := (show r.val.tile ≤ v.root.val.tile from v.inside w)
  exact ⟨g,⟨up r,hasUp.mpr w,b⟩,(a.factors b).mpr z,Tile.fromFull r.val.full b⟩

theorem newArrow (b : p.tile.Along t.tile β) (neq : p ≠ t) : endpt β ≠ 1 := by
  intro l
  have u : root β = t.tile.level := (Tile.fromFull p.full b).trans (l.trans t.full.symm)
  exact neq (D.ext (eqD (b.sameSource (t.tile.unitAlong l u))))

theorem repetitions {K : Type 1} (k : Size M K) (v : Vertex (Above q))
    (a : p.tile.Along q.tile S.D.A.E) (b : p.tile.Along t.tile β) (neq : p ≠ t) :
    ∃ α, Nonempty (Repetitions (extend v) p.tile t.tile α β S.D.A.E K) := by
  obtain ⟨α,l⟩ := (up v.root).over
  obtain ⟨s⟩ := listing S.D.gauge (extend v)
  let d : Request S.D.A.P S.D.A.T := {
    alpha := α
    beta := β
    ret := S.D.A.E
    fullA := Tile.fromFull q.full l
    fullB := Tile.fromFull p.full b
    fullE := S.D.A.full
    b := newArrow b neq
    e := S.D.A.proper
    row := s.atStep
    first := s.first
    under := fun i => (s.ok i).under l
    mono := fun h => s.up _ _ h
    horizontal := false
    reached := by intro h; contradiction }
  have sat : Saturated d := by
    intro _ i
    obtain ⟨g,u,h,e⟩ := cofull (s.ok i)
    obtain ⟨n,w⟩ := s.covers u
    exact ⟨n,trans (System.active h) (trans (leOfEq e) (System.hor w))⟩
  obtain ⟨m⟩ := S.D.checks.markers d sat
  obtain ⟨f,inj⟩ := k
  refine ⟨α,⟨a,l,b,m.atPos ∘ f,?_,?_,fun i => m.aligns (f i),?_,?_,?_,?_⟩⟩
  · exact fun i => trans (leOfEq s.level.symm) (System.active (m.includes 0 (f i)))
  · exact fun i => (m.activeSource rfl _).trans t.full.symm
  · intro g u i
    obtain ⟨n,h⟩ := s.covers u
    exact trans h (m.includes n (f i))
  · intro g j h u z i e
    exact m.profile g u (fun n w => z ((s.ok n).down w h)) (f i) j e
  · intro y g j h u z _ _
    obtain ⟨n,r⟩ := (s.flat q.full l).mp y
    obtain ⟨w,c,bw,x⟩ := cofull (s.ok n)
    have aw : α ≤ w := S.D.checks.basic.reflects
      (by rw [←Tile.fromFull q.full l,←x,←r];exact System.active bw)
      (trans (leOfEq r.symm) (System.active bw))
    exact False.elim (z (c.down (trans u aw) h))
  exact fun i j e => m.different _ _ (fun h => e (inj h))

variable [Capacity M] {K : Type 1}
  (B : Repetitions (extend v) p.tile t.tile α β S.D.A.E K)

/-- Matching every old label uses only intersections of full placements. -/
theorem profileCopy (l : K) {j : R.I} (u : (B.atCopy l).contains (R.forget j))
    (z : ¬p.tile.contains (R.forget j)) : (ground R).HasProfile v j := by
  intro r e
  refine ⟨fun h => Tile.subset (B.underAll l (hasUp.mpr h)) _ u,?_⟩
  intro a
  apply Classical.byContradiction
  intro n
  obtain ⟨f,k⟩ := (show r.val.tile ≤ v.root.val.tile from e)
  obtain ⟨g,x,m,_,y,_,b,w⟩ := B.intersections (s:=up r) k u a (fun h => n (hasUp.mp h))
  have c := joinFull S.D.checks.basic (Tile.fromFull r.val.full k)
    (Tile.fromFull ((B.level l).trans t.full) (B.hits l)) m
  have r' : α * S.D.A.E ≤ g := S.D.checks.basic.reflects
    (trans (System.bound _) (leOfEq (y.symm.trans c))) (leOfEq y.symm)
  exact z (((B.anchor.through B.base).onImage b).mpr (Holes.before r' w))

theorem place (i : K) : ∃ g : R.G,
    g.val • t.tile = B.atCopy i ∧ (ground R).Fix p g := by
  let u : D R := ⟨⟨B.atCopy i,down v.root.val.saved (B.hits i).below⟩,
    (B.level i).trans t.full⟩
  obtain ⟨g,e⟩ := matchTile t u
  refine ⟨g,e,?_⟩
  intro j k
  obtain ⟨x,h⟩ := k
  have y := (Tile.moved g.val t.tile _ _).mpr (B.witness.carry h)
  change Tile.move g.val t.tile = B.atCopy i at e
  rw [e] at y
  exact eqI ((B.atCopy i).single y ((B.returns i).carry h))

include B in
theorem copies : ∃ C : Ground.Copies (ground R) K p t,
    (∀ x, C.perm x • t ≤ v.root.val) ∧
      ∀ j, (ground R).has t j → ¬(ground R).has p j →
        ∀ x, (ground R).HasProfile v (C.perm x • j) := by
  let g x := Classical.choose (place B x)
  have e x : (g x).val • t.tile = B.atCopy x := (Classical.choose_spec (place B x)).1
  have k x : (ground R).Fix p (g x) := (Classical.choose_spec (place B x)).2
  have r x y (z : x ≠ y) : (ground R).Separated p (g x • t) (g y • t) := by
    intro j a b
    change Tile.contains ((g x).val • t.tile) (R.forget j) at a
    change Tile.contains ((g y).val • t.tile) (R.forget j) at b
    rw [e] at a b
    exact B.separated x y z _ a b
  refine ⟨⟨g,B.witness.below,k,r⟩,?_,?_⟩
  · intro x
    change (g x).val • t.tile ≤ v.root.val.tile
    rw [e]
    exact (B.hits x).below
  intro j u z x
  have a := (Tile.moves (g x).val t.tile (R.forget j)).mpr u
  rw [e] at a
  apply profileCopy B x (j:=g x • j) a
  intro h
  have d := (k x).inv (g x • j) h
  rw [cancelAct] at d
  exact z (d.symm ▸ (show (ground R).has p (g x • j) from h))

end Construction.Plain
end
end DiagramStage
