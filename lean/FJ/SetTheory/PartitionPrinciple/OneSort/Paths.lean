import FJ.SetTheory.PartitionPrinciple.OneSort.Cuts

/-! The vertex extension respects the stabilizer action. A cofinal chain of
partial contractions has a cofinal refinement by full ones. -/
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


variable {q : D R} {v : Vertex (Above q)}

abbrev H (q : D R) := (fixed (sites R) R.G q).Elem

def big (g : H q) : S.group q.tile :=
  ⟨g.val.val,(fixedAt (p:=q.saved) (g:=g.val)).mp g.ok⟩

theorem fixedD (g : H q) : g.val • q = q := D.ext (eqD (clubFix (big g)))

instance : Action (H q) (Above q) where
  smul g r := ⟨g.val • r.val, by simpa only [fixedD] using OrderedAction.mono g.val r.over⟩
  ident r := Above.ext (Action.ident (G:=R.G) r.val)
  compose a b r := Above.ext (Action.compose a.val b.val r.val)

instance : OrderedAction (H q) (Above q) where
  mono g r t h := OrderedAction.mono g.val (show r.val ≤ t.val from h)

theorem upAt (g : H q) (r : Above q) : up (g • r) = big g • up r := rfl

theorem extendAt (g : H q) (v : Vertex (Above q)) :
    extend (g • v) = big g • extend v := by
  apply Vertex.ext
  · rfl
  intro x
  change _ ↔ (extend v).has (Inv.inv (big g) • x)
  constructor
  · rintro ⟨e,s,a,l⟩
    have d := OrderedAction.mono (Inv.inv (big g)) e
    change _ ≤ Inv.inv (big g) • (big g • up v.root) at d
    rw [cancelAct] at d
    exact ⟨d,Inv.inv g • s,a,OrderedAction.mono (Inv.inv (big g)) l⟩
  rintro ⟨e,s,a,l⟩
  have d := OrderedAction.mono (big g) e
  have f := OrderedAction.mono (big g) l
  rw [undoAct] at d f
  exact ⟨d,g • s,(Vertex.here g).mpr a,f⟩

def bigLoop (g : (v.stab (H q)).Elem) : ((extend v).stab (S.group q.tile)).Elem :=
  ⟨big g.val,by
    change (extend v).Link (big g.val • extend v)
    rw [← extendAt]
    exact linkUp g.ok⟩

def sitesAt (q : D R) : Sites (Above q) R.I where
  has r := (sites R).has r.val
  mono := fun h _ => (sites R).mono h

theorem transfer (u : Spine (extend v)) :
    ∃ s : Spine v, ∀ n, up (s.step n).root ≤ (u.step n).root := by
  let A := { x // v.has x }
  have h (n : Nat) : ∃ x : A, up x.val ≤ (u.step n).root := by
    obtain ⟨_,s,k,e⟩ := (u.here n).covers
    exact ⟨⟨s,k⟩,e⟩
  have pair (a b : A) : ∃ c : A, c.val ≤ a.val ∧ c.val ≤ b.val := by
    obtain ⟨z,k,x,y⟩ := v.pair a.property b.property
    exact ⟨⟨z,k⟩,x,y⟩
  let t : Nat → A := Nat.rec (motive:=fun _ => A) (Classical.choose (h 0))
    (fun i p => Classical.choose (pair p (Classical.choose (h (i+1)))))
  have step (i) : (t (i+1)).val ≤ (t i).val :=
    (Classical.choose_spec (pair (t i) (Classical.choose (h (i+1))))).1
  have below i j (e : i ≤ j) : (t j).val ≤ (t i).val := by
    induction e with
    | refl => exact Order.rfl
    | step _ ih => exact trans (step _) ih
  have b n : up (t n).val ≤ (u.step n).root := by
    cases n with
    | zero => exact Classical.choose_spec (h 0)
    | succ n =>
      apply Order.trans _ (Classical.choose_spec (h (n+1)))
      exact (Classical.choose_spec (pair (t n) (Classical.choose (h (n+1))))).2
  have reach x (w : v.has x) : ∃ n, (t n).val ≤ x := by
    obtain ⟨n,k⟩ := u.covers (up x) (hasUp.mpr w)
    exact ⟨n,show up (t n).val ≤ up x from trans (b n) k⟩
  exact ⟨⟨fun i => v.restrict (t i).property,fun i => v.contract (t i).property,
    fun i j e => (v.contract (t j).property).comparable (v.contract (t i).property) (below _ _ e),
    reach⟩,b⟩

theorem short (v : Vertex (Above q)) :
    ∃ p : Spine v, p.Short (sitesAt q) (H q) := by
  obtain ⟨a⟩ := listing S.D.gauge (extend v)
  obtain ⟨j,e⟩ := transfer a.path
  obtain ⟨c,m⟩ := a.short (Setup.permutations N) S.D.history
  refine ⟨j,fun g => c (bigLoop g),?_⟩
  intro g h w
  obtain ⟨k,l⟩ := m (bigLoop g) (bigLoop h) w
  exact ⟨k,fun i t => eqI (l (R.forget i) (Tile.subset (e k) _ t))⟩

variable [Capacity M]

theorem rigid (g : H q) (r : Above q) (u : (sitesAt q).Fix r g) :
    g • r = r := Above.ext ((ground R).rigidity g.val r.val u)

def paths (q : D R) : Routes.Fixed (H q) (Above q) R.I :=
  Classical.choice (Routes.build (sitesAt q) (fun d => someAt d.val.saved) rigid
    (fun _ h => ⟨_,Classical.choose_spec h⟩) short)

end Construction.Plain
end
end DiagramStage
