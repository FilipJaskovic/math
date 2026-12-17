import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.ChainTests
import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.SequenceCodes

/-! Construct a covariant route for all vertices. Translating a chosen
cofinal chain is enough: the transport ambiguity fixes its entire tail. -/
namespace LocalClasses
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open DiagramSelection DiagramForcing
noncomputable section

variable {D G M Ω : Type 1} [Order D] [Group G] [Action G D] [OrderedAction G D]
open Group Action
variable {I κ : Type 1} [Action G I] [Action G Ω]

namespace Routes

structure Plan (G Ω D : Type 1) [Order D] [Group G] [Action G D] [OrderedAction G D]
    [Action G Ω] where
  spine : ∀ v : Vertex D, Spine v
  s : ∀ v : Vertex D, Ω → (v.stab G).Elem
  law : ∀ v (g : (v.stab G).Elem) (F : Ω), ∃ N, ∀ n ≥ N,
    (s v (g.val • F)).val • ((spine v).step n).root =
      g.val • ((s v F).val • ((spine v).step n).root)

namespace Plan
variable (p : Plan G Ω D) {v w b c : Vertex D}

def path (b : Vertex D) (t : G) (F : Ω) (n : Nat) :=
  t • ((p.s b (Inv.inv t • F)).val • ((p.spine b).step n).root)

theorem has (t : G) (h : v.Link (t • b)) (F : Ω) :
    ∃ N, ∀ n ≥ N, v.has (p.path b t F n) := by
  let k := (p.s b (Inv.inv t • F)).val
  have hx : b.Link (k • b) := (p.s b (Inv.inv t • F)).ok
  have r : b.Link (Inv.inv (t*k) • v) := by
    have z := (hx.symm.move t).transitive h.symm
    rw [← compose] at z
    simpa only [cancelAct] using z.move (Inv.inv (t*k))
  obtain ⟨i,e⟩ := (p.spine b).reaches r
  refine ⟨i,?_⟩
  intro n q
  have a := (Vertex.here (t*k)).mpr (e n q).covers
  rw [undoAct,compose] at a
  exact a

theorem matchPath (g t d : G) (h : (g • v).Link w) (hv : v.Link (t • b))
    (hw : w.Link (d • c)) (eq : b = c) (F : Ω) :
    ∃ N, ∀ n ≥ N, p.path c d (g • F) n = g • p.path b t F n := by
  subst c
  let k : (b.stab G).Elem := ⟨Inv.inv d * (g*t),Vertex.adjust g t d h hv hw⟩
  obtain ⟨N,H⟩ := p.law b k (Inv.inv t • F)
  refine ⟨N,?_⟩
  intro n q
  have a : k.val • (Inv.inv t • F) = Inv.inv d • (g • F) := by
    change (Inv.inv d * (g*t)) • _ = _
    rw [compose,compose,undoAct]
  have z := H n q
  rw [a] at z
  unfold path
  rw [z,← compose,show d*k.val = g*t from shift _ _,compose]


end Plan

/-- Ground choices. Their types do not refer to signals or arrays. -/
structure Fixed (G D I : Type 1) [Order D] [Group G] [Action G D] [OrderedAction G D]
    [Action G I] where
  J : Sites D I
  rigid : ∀ (g : G) d, J.Fix d g → g • d = d
  spine : ∀ v : Vertex D, Spine v
  test : ∀ v : Vertex D, Template (v.stab G).Elem I
  tail : ∀ v, (test v).tail = (spine v).Tail J
  base : Vertex D → Vertex D
  via : Vertex D → G
  atBase : ∀ v : Vertex D, v.Link (via v • base v)
  same : ∀ (g : G) (v w : Vertex D), (g • v).Link w → base v = base w

namespace Fixed
variable (A : Fixed G D I) (p : Plan G Ω D)

theorem law (g : G) (v w : Vertex D) (e : (g • v).Link w) (F : Ω) :
    ∃ N, ∀ n ≥ N, p.path (A.base w) (A.via w) (g • F) n =
      g • p.path (A.base v) (A.via v) F n :=
  p.matchPath g (A.via v) (A.via w) e (A.atBase v) (A.atBase w) (A.same g v w e) F

def read (F : Ω) : Routes D where
  atV v := p.path (A.base v) (A.via v) F
  inside v := p.has (A.via v) (A.atBase v) F
  change := by
    intro v w h
    simpa only [ident] using A.law p (1:G) w v (by rw [ident]; exact h.symm) F

theorem moves (g : G) (F : Ω) :
    (A.read p F).moves (A.read p (g • F)) g :=
  fun v => A.law p g v _ (Vertex.Link.refl _) F

variable [Cuts κ]

def evaluate (b : Signals G Ω I κ) (pc : Test.Pick κ) (pp : Test.Pick (Pattern κ))
    (pg : ∀ v : Vertex D, Test.Pick (v.stab G).Elem) : Plan G Ω D where
  spine := A.spine
  s v := (Spine.observe (A.test v) b).selected pc pp (pg v)
  law v := (A.spine v).select A.J (A.test v) (A.tail v) A.rigid b pc pp (pg v)

end Fixed

theorem build (J : Sites D I) (nonempty : ∀ d, ∃ i, J.has d i)
    (rigid : ∀ (g : G) d, J.Fix d g → g • d = d)
    (pv : Test.Pick (Vertex D)) (short : ∀ v : Vertex D, ∃ p : Spine v, p.Short J G) :
    Nonempty (Fixed G D I) := by
  let p := fun v => Classical.choose (short v)
  let h := fun v => (p v).test J nonempty (Classical.choose_spec (short v))
  let origin := fun v : Vertex D => pv (v.Orbit G) ⟨v,v.orbitRefl G⟩
  exact ⟨⟨J,rigid,p,fun v => Classical.choose (h v),fun v => Classical.choose_spec (h v),
    fun v => (origin v).val,fun v => Classical.choose (origin v).property,
    fun v => Classical.choose_spec (origin v).property,
    fun g _ _ e => Test.pickEq pv (Vertex.orbitSame g e) _ _⟩⟩

end Routes
end
end LocalClasses
#print axioms LocalClasses.Routes.build
#print axioms LocalClasses.Routes.Fixed.moves
#print axioms LocalClasses.Routes.Fixed.evaluate
