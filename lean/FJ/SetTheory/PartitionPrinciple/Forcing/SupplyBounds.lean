import FJ.SetTheory.PartitionPrinciple.Forcing.LabelSupply

/-! The size conditions for comparing the two sorts and the quotient.
All arbitrary-index tests have been separated from any choice of labels
at different vertices. -/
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

variable {w : Window J q H} {P : Parents w} {N : Positions J q H M}
  {R : Rows J κ q} {sig : Signals H Ω I κ}
abbrev Single.view (B : Single J q H Ω) (N : Positions J q H M) :=
  (B.labels N).display

structure Spread (P : Parents w) (M : Type 1) : Prop where
  near : ∀ v, w.flat v → ∃ f : M → I, Function.Injective f ∧
    ∀ i, HasProfile J v (f i) ∧ P.parent (f i)
  far : ∀ v, ¬w.flat v → ∃ f : M → I, Function.Injective f ∧ ∀ i, HasProfile J v (f i)

def WideSide (B : Single J q H Ω) (M : Type 1) (side : Vertex (Above q) → Prop) :=
  ∀ u v, side v → B.Pool M u v

def Limited (S : Display H Ω (Above q) M) (side : Vertex (Above q) → Prop) :=
  ∀ u v, Nonempty ((S.localAt u).Exact v) → side v

theorem fits_side {B : Single J q H Ω} {S : Display H Ω (Above q) M}
    {side : Vertex (Above q) → Prop} (h : Limited S side) (k : WideSide B M side) :
    Coding.Enough S (B.view N) :=
  fun u v e => B.realizes N (k u v (h u v e))

namespace Spread

variable (N) (h : Spread P M) (L : Fixing J q H)
include h
omit [OrderedAction H (Above q)] in
theorem horizontal : WideSide (P.singles (Ω:=Ω) L) M w.flat :=
  fun u v e => P.pool L v u (h.near v e)

omit [OrderedAction H (Above q)] in
theorem both : WideSide ((P.singles (Ω:=Ω) L).either (w.outside L)) M (fun _ => True) := by
  intro u v _
  by_cases e : w.flat v
  · exact Single.pool_mono (h.horizontal L u v e) (fun _ => Or.inl)
  exact Single.pool_mono (w.pool L e u (h.far v e)) (fun _ => Or.inr)

theorem unrestricted (S : Display H Ω (Above q) M) :
    Coding.Enough S (((P.singles L).either (w.outside L)).view N) :=
  fits_side (fun _ _ _ => trivial) (h.both L)

theorem restricted (p : R.Presentation sig M V A full)
    (z : ∀ u, w.low R.domain (sig.bit u)) :
    Coding.Enough p.display ((P.singles L).view N) :=
  fits_side (fun u v ⟨x⟩ => w.case_low p.wide (p.resolves u) (z u) p.cap v x) (h.horizontal L)

end Spread

namespace Single
variable {K : Type 1} {p : D} {X : Table J κ} {ok : D → I → Prop}

omit [OrderedAction H (Above q)] in
theorem activated {sig : Readout H Ω I κ} {side : Vertex (Above q) → Prop} (large : DiagramForcing.Ample κ K)
    (L : Fixing J q H) (base : p ≤ q) (h : Supports p X)
    (present : ∀ u, Example X ok (sig.bit u))
    (ready : ∀ u, Selected J p M K side ok (sig.bit u)) :
    WideSide (subset L sig (h.up base)) M side :=
  fun u _ e => activatedPool large sig L base h (present u) (ready u) e

theorem on_parents (P : Parents w) (L : Fixing J q H)
    {B : Single J q H Ω} (h : WideSide B M w.flat) :
    Coding.Enough ((P.singles L).view N) (B.view N) :=
  fits_side (fun u v ⟨x⟩ => P.all_flat L N u v x) h

theorem on_outside (L : Fixing J q H) {B : Single J q H Ω}
    (h : WideSide B M (fun v => ¬w.flat v)) :
    Coding.Enough ((w.outside L).view N) (B.view N) :=
  fits_side (fun u v ⟨x⟩ => w.case_high L N u v x) h

end Single
end Ground
end
end DiagramForcing
#print axioms DiagramForcing.Ground.Spread.restricted
#print axioms DiagramForcing.Ground.Spread.unrestricted
