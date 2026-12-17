import FJ.SetTheory.PartitionPrinciple.Forcing.Queries.PointRanks

/-! The equivariant relation assigning ordered pairs of labels their
support identifiers can be recovered from the binary array. -/
namespace DiagramForcing
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open DiagramSelection LocalClasses
noncomputable section

variable {D I G κ : Type 1} [Order D] [Group G] [Action G I] [Action G D] [OrderedAction G D]
variable {J : Ground D I G} {q : D} {g : G} {F F' : I → κ → Bool}

namespace Ground
variable {H Ω M V A : Type 1} {full : D → Prop} [Group H] [Action H Ω] [Action H I]
  [Action H (Above q)] [OrderedAction H (Above q)]
variable {p : D}

open Arrays Rows.Presentation Language

variable {Z : Data J p q H κ M V A full} {R : Rows J κ q} {a : Marked J κ}

open DiagramStage.Construction CountableGround.Closure ArrayOrbit
namespace RowRank
variable [Capacity M]

def codeAt (N : Positions J q H M) (c : Coding H Ω (Above q) M)
    (u : Ω) (r : Above q) (w : Address M I) (j : I) :=
  ∃ (a : J.has r.val (w.data PUnit.unit)) (b : J.has r.val j), rank N c u (r:=r) a b = w.tag

theorem push (N : Positions J q H M) (c : Coding H Ω (Above q) M)
    (u : Ω) (g : H) (r : Above q) (w : Address M I) (j : I)
    (h : codeAt N c u r w j) : codeAt N c (g • u) (g • r) (g • w) (g • j) := by
  obtain ⟨a,b,m⟩ := h
  have d := ((universeOf (Ω:=Ω) N).push g u r _).mpr a
  have f := ((universeOf (Ω:=Ω) N).push g u r _).mpr b
  exact ⟨d,f,(moved N c u (r:=r) g a b d f).trans m⟩

variable [Cuts κ] (k : Rules Z) (R : Rows J κ q) (e : a.dia = p)

def query : Program I κ (Above q) (Address M I) :=
  fun r w j => Query.any (Vertex (Above q)) fun v =>
    (LabelQuery.tagged (Setup.two M) Z.pos (held J)).rank k.recipe r
      (tuple (w.data PUnit.unit) j) v w.tag

theorem query_iff (o : ArrayOrbit Z R a) (u : o.Member) (r : Above q)
    (w : Address M I) (j : I) :
    (query k r w j).holds u.val ↔ codeAt Z.pos (k.route o) u r w j := by
  have d := LabelQuery.ofTagged (F:=u.val) (Setup.two M) Setup.two_inj Z.pos
    (held J) (universeOf Z.pos) u (fun _ _ => Iff.rfl)
  have t v := d.rank_iff (k.recipe_correct o u) r (tuple (w.data PUnit.unit) j) v w.tag
  constructor
  · rintro ⟨v,h⟩
    obtain ⟨⟨x,b⟩,m,_,l⟩ := (t v).mp h
    change tuple (w.data PUnit.unit) j = x at m
    subst x
    exact ⟨b .lo,b .hi,l⟩
  rintro ⟨a,b,h⟩
  exact ⟨_,(t _).mpr ⟨item Z.pos u (r:=r) a b,rfl,rfl,h⟩⟩

def tests (P : Bits I κ → Prop) :=
  ArrayTest Z R P ∨ Program.required (H:=H) (query k) (fun _ _ => True) P

theorem dense {P} (h : tests k R P) (c : Bits I κ) : c.Dense P :=
  h.elim (fun z => arrayDense Z R z c) (fun z => Program.dense _ _ z c)

theorem bound (h : TestBudget Z R) : Small M (tests k R) := by
  have sz : Size M (Address M I) := ((Size.same M).prod (h.points.family
    TestBudget.shortUnit)).via (fun x : Address M I => (x.tag,x.data))
      (fun x y e => by cases x; cases y; cases e; rfl)
  exact h.array.either (h.program (fun _ => sz.sub _) (fun _ _ _ => .any h.vertices
    fun _ => (h.tagged (Size.nat.under TestBudget.shortUnit) TestBudget.shortBool).bound
      (h.recipe k) ..))

def lines := Fixing.translateLabels H (Program.clauses (query k) (Z.basis e))

theorem collect
    (gen : ∀ P, tests k R P → ∃ d, d.Read F ∧ P d) (live : a.bits.Read F)
    (length : DiagramForcing.Ample κ κ)
    (many : DiagramForcing.Ample κ M) :
    ∃ (o : ArrayOrbit Z R a) (t : o.inside F), ∀ r w j,
      (∃ d, d.val.Read F ∧ lines k e d r w j) ↔ codeAt Z.pos (k.route o) ⟨F,t⟩ r w j := by
  obtain ⟨o,t⟩ := ArrayOrbit.present (Z:=Z) (R:=R) e live
    (fun _ x => gen _ (.inl x)) length many
  let u : o.Member := ⟨F,t⟩
  have dec (v : o.Member) r w j : codeAt Z.pos (k.route o) v r w j ↔
      ∃ d, d.val.Read v.val ∧ Program.clauses (query k) (Z.basis e) d r w j := by
    rw [← query_iff k R]
    obtain ⟨g,l⟩ := o.orbit _ _ t v.property
    rw [← l]
    exact Program.translated _ _ (fun _ _ => True) live
      (fun _ x => gen _ (.inr x)) g r w trivial j
  refine ⟨o,t,fun r w j => ⟨?_,?_⟩⟩
  · rintro ⟨_,b,g,d,r,w,j,h,rfl,rfl,rfl,rfl⟩
    let v := Inv.inv g • u
    have h' : g • v = u := undoAct g u
    have m := ((Z.basis e).through o.arrays.sig.toReadout).moves g v d
    rw [h'] at m
    have l := push Z.pos (k.route o) v g r w j ((dec v r w j).mpr ⟨d,m.mp b,h⟩)
    rwa [h'] at l
  intro z
  obtain ⟨d,b,m⟩ := (dec u r w j).mp z
  exact ⟨d,b,1,d,r,w,j,m,Action.ident _,Action.ident _,Action.ident _,Action.ident _⟩

end RowRank

end Ground
end
end DiagramForcing
