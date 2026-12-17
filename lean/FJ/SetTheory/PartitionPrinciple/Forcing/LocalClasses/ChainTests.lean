import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.ComponentGroup
import FJ.SetTheory.PartitionPrinciple.Forcing.Locality
import FJ.SetTheory.PartitionPrinciple.Diagrams.Suffixes.Countable

/-! Produce the observational test at a component directly from its
chain of contractions and a pair of integers coding tail agreement. -/
namespace LocalClasses
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open DiagramSelection DiagramForcing
noncomputable section

variable {D G M Ω : Type 1} [Order D] [Group G] [Action G D] [OrderedAction G D]
open Group Action
variable {I κ : Type 1} [Action G I] [Action G Ω]

open HorizontalSuffix (Thin)

def fixed (J : Sites D I) (G : Type 1) [Group G] [Action G I] (d : D) : PartGroup G where
  mem := J.Fix d
  unit := Sites.Fix.id J d
  mul a b := Sites.Fix.mul a b
  inv a := Sites.Fix.inv a

structure Readout (G Ω I κ : Type 1) [Group G] [Action G Ω] [Action G I] where
  bit : Ω → I → κ → Bool
  covariant : ∀ (g : G) F i ξ, bit (g • F) (g • i) ξ = bit F i ξ

structure Signals (G Ω I κ : Type 1) [Group G] [Action G Ω] [Action G I]
    extends Readout G Ω I κ where
  distinct : ∀ F i j, i ≠ j → ∃ ξ, bit F i ξ ≠ bit F j ξ

instance : Coe (Signals G Ω I κ) (Readout G Ω I κ) := ⟨Signals.toReadout⟩

structure Spine (v : Vertex D) where
  step : Nat → Vertex D
  here : ∀ n, (step n).On v
  down : ∀ i j, i ≤ j → (step j).On (step i)
  covers : ∀ x, v.has x → ∃ i, (step i).root ≤ x

namespace Spine
variable {v w : Vertex D} (p : Spine v) (J : Sites D I)

theorem reaches (h : v.Link w) : ∃ N, ∀ n ≥ N, (p.step n).On w := by
  obtain ⟨i,k⟩ := Vertex.cofinal p.step p.here p.covers h
  exact ⟨i,fun n e => (p.down i n e).follow k⟩

abbrev Tail (g : (v.stab G).Elem) := ∃ n, J.Fix (p.step n).root g.val

def Short (G : Type 1) [Group G] [Action G D] [OrderedAction G D] [Action G I] :=
  ∃ c : (v.stab G).Elem → Nat × Nat, ∀ g h, c g = c h →
    ∃ n, ∀ i, J.has (p.step n).root i → g.val • i = h.val • i

private theorem pairs : Thin (fun _ : Nat × Nat => True) := by
  exact (Thin.nat.fibers (f:=fun i y => ∃ n, True ∧ y = (i,n))
    (fun i _ => Thin.nat.image (i,·))).shrink (fun y _ => ⟨y.1,trivial,y.2,trivial,rfl⟩)

theorem list (h : p.Short J G) :
    ∃ r : Nat → (v.stab G).Elem, ∀ g, ∃ n k, p.Tail J k ∧ g = r n * k := by
  classical
  obtain ⟨c,t⟩ := h
  obtain ⟨u,w⟩ := pairs.total (x:=(0,0))
  have all : ∀ n, ∃ a, ∀ g, c g = u n → c a = c g := by
    intro n
    by_cases b : ∃ x, c x = u n
    · obtain ⟨x,s⟩ := b
      exact ⟨x,fun _ e => s.trans e.symm⟩
    exact ⟨1,fun g e => (b ⟨g,e⟩).elim⟩
  let r := fun n => Classical.choose (all n)
  refine ⟨r,?_⟩
  intro g
  obtain ⟨i,e⟩ := w (c g) trivial
  obtain ⟨n,k⟩ := t (r i) g (Classical.choose_spec (all i) g e)
  refine ⟨i,Inv.inv (r i)*g,⟨n,?_⟩,(shift _ _).symm⟩
  intro x hx
  rw [PartGroup.valMul, PartGroup.valInv,compose,← k x hx,cancelAct]

theorem probe (nonempty : ∀ d, ∃ i, J.has d i) (g : (v.stab G).Elem) (n : Nat) :
    ∃ i : I, (¬p.Tail J g → g.val • i ≠ i) ∧
      ∀ k : (v.stab G).Elem, J.Fix (p.step n).root k.val → k.val • i = i := by
  classical
  by_cases h : p.Tail J g
  · obtain ⟨i,u⟩ := nonempty (p.step n).root
    exact ⟨i,fun a => (a h).elim,fun _ t => t _ u⟩
  have z : ¬ J.Fix (p.step n).root g.val := fun a => h ⟨n,a⟩
  simp only [Sites.Fix,Classical.not_forall] at z
  obtain ⟨i,k,e⟩ := z
  exact ⟨i,fun _ => e,fun _ t => t _ k⟩

theorem test (nonempty : ∀ d, ∃ i, J.has d i) (h : p.Short J G) :
    ∃ t : Template (v.stab G).Elem I, t.tail = p.Tail J := by
  obtain ⟨rep,ex⟩ := p.list J h
  let a := fun m n => p.probe J nonempty (rep m) n
  refine ⟨{
    tail := p.Tail J
    combined := ?_
    rep := rep
    exhaust := ex
    site := fun m n => Classical.choose (a m n)
    eventually := ?_
    moves := fun m hv n => (Classical.choose_spec (a m n)).1 hv
    },rfl⟩
  · rintro g k ⟨i,m⟩ ⟨j,l⟩
    refine ⟨max i j,?_⟩
    rw [PartGroup.valMul]
    exact (m.under (p.down _ _ (Nat.le_max_left i j)).below).mul
      (l.under (p.down _ _ (Nat.le_max_right i j)).below)
  rintro k ⟨i,f⟩ m
  exact ⟨i,fun n e => (Classical.choose_spec (a m n)).2 k (f.under (p.down _ _ e).below)⟩

variable [Cuts κ]

def observe (t : Template (v.stab G).Elem I) (b : Signals G Ω I κ) :
    Test (v.stab G).Elem Ω I κ where
  toTemplate := t
  bit := b.bit
  distinct := b.distinct
  covariant := fun g F i ξ => b.covariant g.val F i ξ

theorem select (t : Template (v.stab G).Elem I) (w : t.tail = p.Tail J)
    (rigid : ∀ (g : G) d, J.Fix d g → g • d = d) (b : Signals G Ω I κ)
    (pc : Test.Pick κ) (pp : Test.Pick (Pattern κ)) (pg : Test.Pick (v.stab G).Elem)
    (g : (v.stab G).Elem) (F : Ω) :
    let s := (observe t b).selected pc pp pg
    ∃ N, ∀ n ≥ N, (s (g.val • F)).val • (p.step n).root =
      g.val • ((s F).val • (p.step n).root) := by
  let s := (observe t b).selected pc pp pg
  obtain ⟨k,hk,e⟩ := (observe t b).selector pc pp pg g F
  change t.tail k at hk
  rw [w] at hk
  obtain ⟨i,f⟩ := hk
  refine ⟨i,?_⟩
  intro n u
  change s (g.val • F) = g * s F * k at e
  change (s (g.val • F)).val • (p.step n).root = g.val • ((s F).val • (p.step n).root)
  rw [e,PartGroup.valMul,PartGroup.valMul,compose,rigid _ _ (f.under (p.down _ _ u).below),compose]

end Spine
end
end LocalClasses
#print axioms LocalClasses.Spine.select
