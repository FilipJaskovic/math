import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.ShortSignals

/-! Equivariant auxiliary keys make the route a total function even on arrays
with equal rows. A real separating cut always takes precedence over the keys.
The dense tests below use only actual bits of the binary condition. -/

namespace DiagramForcing
open DiagramStage.Construction DiagramSelection LocalClasses
open LiftedProbe (Order)
noncomputable section
variable [ArraySize] {I G Ω : Type 1} [Group G] [Action G I] [Action G Ω]
local notation "K" => ArraySize.K

inductive Probe (κ I : Type 1) where
  | digit (a : κ)
  | key (i : Option I)

namespace Probe
variable {κ : Type 1} [Cuts κ]

def before : Probe κ I → Probe κ I → Prop
  | digit a, digit b => a ≤ b
  | key _, digit _ => False
  | _, key _ => True

instance : Cuts (Probe κ I) where
  le := before
  start := digit Cuts.start
  trans := by
    intro a b c h l
    cases a <;> cases b <;> cases c <;> simp only [before] at * <;> first
      | trivial
      | exact Cuts.trans h l
  bound s := ⟨key none,fun n => by cases s n <;> exact trivial⟩

def real (p : Probe K I → Prop) := ∃ b, p (digit b)

def choose : Test.Pick (Probe K I) := by
  classical
  intro p h
  by_cases t : real p
  · let z := cutOrder.take (fun b => p (digit b)) t
    exact ⟨digit z.val,z.property⟩
  exact ⟨Classical.choose h,Classical.choose_spec h⟩

theorem chooses {p : Probe K I → Prop} (h : ∃ i, p i) (a : K) (e : p (digit a)) :
    ∃ b : K, (choose p h).val = digit b ∧ b ≤ a := by
  have z : real p := ⟨a,e⟩
  unfold choose
  rw [dif_pos z]
  exact ⟨_,rfl,cutOrder.first _ _ _ e⟩

end Probe

namespace Probe
variable (t : Test G Ω I (Probe K I))

def bits (u : Ω) (i : I) (a : K) := t.bit u i (digit a)

theorem observations (u : Ω) (b : K) :
    ∃ c : Bits I K, c.Read (bits t u) ∧ ∀ v, c.Read (bits t v) →
      ∀ d, d ≤ b → t.pattern u (digit d) = t.pattern v (digit d) := by
  have n : ShortDomain K Nat := ShortDomain.ofCount (Size.same _)
  let X := (Σ _i : Nat, Σ _m : Nat, Σ _n : Nat, {a : K // a ≤ b})
  have s : ShortDomain K X := n.indexed fun _ => n.indexed fun _ => n.indexed fun _ =>
    cutSmall b
  let data (x : X) : I × K := (t.rep x.1 • t.site x.2.1 x.2.2.1,x.2.2.2.val)
  obtain ⟨c,h,y⟩ := Bits.remember s data (bits t u)
  refine ⟨c,h,?_⟩
  intro v z d l
  funext g
  obtain ⟨i,k,w,rfl⟩ := t.exhaust g
  rw [t.unchanged u _ _ _ w,t.unchanged v _ _ _ w]
  apply congrArg (Sigma.mk (digit d))
  funext m
  apply Quotient.sound
  refine ⟨0,fun j _ => ?_⟩
  funext a
  rcases a with ⟨a,e⟩
  cases a with
  | digit r => exact y _ z ⟨i,m,j,r,Order.trans e l⟩
  | key _ => exact False.elim e

theorem pinned (p : Test.Pick (Pattern (Probe K I))) (g : Test.Pick G) (u : Ω)
    (r : ∃ a, t.separates u (digit a)) :
    ∃ c : Bits I K, c.Read (bits t u) ∧ ∀ v, c.Read (bits t v) →
      t.selected choose p g u = t.selected choose p g v := by
  let b (x : Ω) := choose (t.separates x) (t.existsCut x)
  obtain ⟨a,h⟩ := r
  obtain ⟨j,ej,_⟩ := chooses (t.existsCut u) a h
  obtain ⟨c,w,k⟩ := observations t u j
  refine ⟨c,w,?_⟩
  intro v m
  have l (d) (w : d ≤ j) : t.separates u (digit d) ↔ t.separates v (digit d) := by
    unfold Test.separates
    rw [k v m d w]
  obtain ⟨i,ei,y⟩ := chooses (t.existsCut v) j ((l _ Order.rfl).mp (ej ▸ (b u).property))
  obtain ⟨z,ez,lz⟩ := chooses (t.existsCut u) i ((l _ y).mpr (ei ▸ (b v).property))
  have uv : i = j := Order.antisymm y ((digit.inj (ej.symm.trans ez)).symm ▸ lz)
  have eq : t.pattern u (b u).val = t.pattern v (b v).val := by
    change (b u).val = _ at ej
    change (b v).val = _ at ei
    rw [ej,ei,uv]
    exact k v m _ Order.rfl
  let goal (s : G → Pattern (Probe K I)) (q : ∃ z, ∃ y, s y = z) :=
    (g _ (p (fun z => ∃ y, s y = z) q).property).val
  change goal (t.pattern u (b u).val) ⟨_,1,rfl⟩ = goal (t.pattern v (b v).val) ⟨_,1,rfl⟩
  exact congrArg (fun z => goal z ⟨_,1,rfl⟩) eq

end Probe

end
end DiagramForcing
