import FJ.SetTheory.PartitionPrinciple.Forcing.TaggedLabels

/-! The four graph names for reversing arbitrary quotients of subsets.
The fixed graph predicate acts on raw names, while the injection predicate
acts on interpreted sets of labels and on the labels themselves. -/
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

variable {C : Type 1} [Action H C] {w : Window J q H} {P : Parents w}
  {R : Rows J κ q} {sig : Signals H Ω I κ}
  {Z W L : Type 1} {u : Ω} {d : Cone (Above q)}
  {S B : Display H Ω (Above q) M}

def Certified (c : Coding H Ω (Above q) M) (U : Through H Ω C)
    {X : Names S W} {Y : Names B Z} (t : Realization X u d L) (v : Realization Y u d I)
    (a : L → Prop) (b : I → Prop) :=
  (∀ (g : H) p r i j, c.enter X Y U (g • p) (g • r) (X.send g i) (Y.send g j) ↔
    c.enter X Y U p r i j) ∧ Assemble.Injects a b (c.evaluate U t v)

omit [Action H I] in
theorem certify (c : Coding H Ω (Above q) M) (U : Through H Ω C)
    {X : Names S W} {Y : Names B Z} (t : Realization X u d L) (v : Realization Y u d I)
    {a : L → Prop} {b : I → Prop} (e : t.carrier = a) (f : v.carrier = b)
    (truth : c.Truth X Y U) (ok : Coding.Enough S B) :
    Certified c U t v a b := by
  subst a b
  exact ⟨c.fixed X Y U,c.injection U t v truth ok⟩

namespace Rows.Presentation
variable (c : Coding H Ω (Above q) M) (U : Through H Ω C)
  (T : R.Presentation sig M V A full) (N : Positions J q H M)
  (spread : Spread P M) (k : Tested R (sig.bit u) d)

abbrev domain (N : Positions J q H M) (sig : Signals H Ω I κ) (R : Rows J κ q) :=
  (Single.subset N.fix sig.toReadout R.fixed).labels N

abbrev top (P : Parents w) (N : Positions J q H M) :=
  ((P.singles (Ω:=Ω) N.fix).either (w.outside N.fix)).labels N

include spread in
theorem intoParents (low : ∀ v, w.low R.domain (sig.bit v))
    (truth : c.Truth T.names ((P.singles N.fix).labels N).names U) :
    Certified c U (T.realization k) (((P.singles N.fix).labels N).realization u d)
      (R.image (sig.bit u) d) P.parent :=
  certify c U _ _ rfl (P.actual N.fix u k.coverage) truth (spread.restricted N N.fix T low)

include spread in
theorem intoBoth (truth : c.Truth T.names (top P N).names U) :
    Certified c U (T.realization k) ((top P N).realization u d)
      (R.image (sig.bit u) d) (fun i => P.parent i ∨ (w.outside N.fix).carrier u d i) := by
  refine certify c U _ _ rfl ?_ truth (spread.unrestricted N N.fix T.display)
  change ((P.singles N.fix).either (w.outside N.fix)).carrier u d = _
  funext i
  apply propext
  rw [Single.carrier_either,P.actual N.fix u k.coverage]


include k in
theorem parentsIntoSubset (P : Parents w)
    (available : WideSide (Single.subset N.fix sig.toReadout R.fixed) M w.flat)
    (truth : c.Truth ((P.singles N.fix).labels N).names (domain N sig R).names U) :
    Certified c U (((P.singles N.fix).labels N).realization u d)
      ((domain N sig R).realization u d) P.parent (value (sig.bit u) d R.domain) :=
  certify c U _ _ (P.actual N.fix u k.coverage)
    (Single.subset_value N.fix sig.toReadout R.fixed u k.coverage) truth
    (Single.on_parents P N.fix available)

variable {E K : Type 1} (pack : K → (E → M) → M)
  (inj : ∀ {a b x y}, pack a x = pack b y → a = b ∧ x = y)
  (l : List E) (all : ∀ i, i ∈ l) (start : ∃ r, d.seen r)

include k start all in
theorem outsideIntoSubset (i : E)
    (available : WideSide (Single.subset N.fix sig.toReadout R.fixed) M (fun v => ¬w.flat v))
    (truth : c.Truth ((w.outside N.fix).tagged N pack inj).names (domain N sig R).names U) :
    Certified c U (((w.outside N.fix).tagged N pack inj).realization u d)
      ((domain N sig R).realization u d)
      (fun x => ∀ n, (w.outside N.fix).carrier u d (x.data n)) (value (sig.bit u) d R.domain) :=
  certify c U _ _ (funext fun _ => propext
    ((w.outside N.fix).finite_carrier u _ start l all))
    (Single.subset_value N.fix sig.toReadout R.fixed u k.coverage) truth
    (fits_side (Single.tags_far N pack inj N.fix i) available)

include spread k start all in
theorem parentPowers
    (truth : c.Truth ((P.singles N.fix).tagged N pack inj).names
      ((P.singles N.fix).labels N).names U) :
    Certified c U (((P.singles N.fix).tagged N pack inj).realization u d)
      (((P.singles N.fix).labels N).realization u d)
      (fun x => ∀ n, P.parent (x.data n)) P.parent := by
  refine certify c U _ _ ?_ (P.actual N.fix u k.coverage) truth
    (fits_side (Single.tags_near N pack inj P N.fix) (spread.horizontal N.fix))
  funext x
  apply propext
  exact ((P.singles N.fix).finite_carrier u x start l all).trans
    (by rw [P.actual N.fix u k.coverage])

include spread start all in
theorem anyPowers (Y : Single J q H Ω)
    (truth : c.Truth (Y.tagged N pack inj).names (top P N).names U) :
    Certified c U ((Y.tagged N pack inj).realization u d)
      ((top P N).realization u d) (fun x => ∀ n, Y.carrier u d (x.data n))
      (fun i => (P.singles N.fix).carrier u d i ∨ (w.outside N.fix).carrier u d i) :=
  certify c U _ _ (funext fun x => propext (Y.finite_carrier u x start l all))
    (funext fun i => propext ((P.singles N.fix).carrier_either (w.outside N.fix) u d i))
    truth (spread.unrestricted N N.fix _)

end Rows.Presentation
end Ground
end
end DiagramForcing
open DiagramForcing.Ground.Rows.Presentation
#print axioms intoParents
#print axioms intoBoth
#print axioms parentsIntoSubset
#print axioms outsideIntoSubset
#print axioms parentPowers
#print axioms anyPowers
