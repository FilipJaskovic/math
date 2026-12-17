import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.ArraySize
import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.UniformGraphs

/-! At one vertex the full route is decided by a single condition.
Use the ordinal order for the cut. Only the countably many probes
and their translates by the listed representatives need be inspected. -/
namespace DiagramForcing
open DiagramStage.Construction DiagramSelection LocalClasses
open LiftedProbe (Order)
noncomputable section
variable [ArraySize] {I G Ω : Type 1} [Group G] [Action G I] [Action G Ω]
local notation "K" => ArraySize.K

@[instance_reducible] def cutOrder : Assemble.WellOrdered K where
  toLE := ArraySize.index.toLE
  antisymm := Order.antisymm
  least p h := by
    obtain ⟨x,s⟩ := h
    induction x using ArraySize.calendar.wf.induction with
    | h x ih =>
      by_cases k : ∃ y, HorizontalSuffix.lt y x ∧ p y
      · obtain ⟨y,w,l⟩ := k
        exact ih y w l
      refine ⟨x,s,?_⟩
      intro y b
      rcases ArraySize.total x y with d|e|d
      · exact d.1
      · exact e ▸ Order.rfl
      exact (k ⟨y,d,b⟩).elim

theorem cutSmall (b : K) : ShortDomain K {a : K // a ≤ b} := by
  apply (ArraySize.short (ArraySize.calendar.succ b)).under
  refine ⟨fun x => ⟨x.val,Order.trans x.property (ArraySize.calendar.grows b).1,?_⟩,
    fun _ _ e => Subtype.ext (congrArg (fun y : {a : K // HorizontalSuffix.lt a (ArraySize.calendar.succ b)} => y.val) e)⟩
  intro e
  exact (ArraySize.calendar.grows b).2
    (Order.antisymm (ArraySize.calendar.grows b).1 (e ▸ x.property))

namespace Bits

theorem addTo {c d : Bits I K} {F} (w : c.Read F) (y : d.Read F) :
    ∃ b, c.Extends b ∧ d.Extends b ∧ b.Read F := by
  refine ⟨⟨fun i k v => c.bit i k v ∨ d.bit i k v,?_,c.thin.union d.thin⟩,
    fun _ _ _ => Or.inl,fun _ _ _ => Or.inr,?_⟩
  · intro i k a b x z
    have ok {u} : c.bit i k u ∨ d.bit i k u → F i k = u :=
      fun j => j.elim (w i k u) (y i k u)
    exact (ok x).symm.trans (ok z)
  exact fun i k b v => v.elim (w i k b) (y i k b)

theorem remember {A : Type _} (s : ShortDomain K A) (u : A → I × K) (F : I → K → Bool) :
    ∃ c : Bits I K, c.Read F ∧ ∀ G, c.Read G → ∀ a, F (u a).1 (u a).2 = G (u a).1 (u a).2 := by
  classical
  obtain ⟨J,t,f,h⟩ := s
  let g (j : J) := if w : ∃ a, f a = j then some (u (Classical.choose w)) else none
  refine ⟨⟨fun i k b => (∃ a, u a = (i,k)) ∧ F i k = b,
    fun a b => a.2.symm.trans b.2, J,t,g,?_⟩,fun _ _ _ v => v.2,?_⟩
  · rintro i k b ⟨⟨a,m⟩,_⟩
    have z : ∃ y, f y = f a := ⟨a,rfl⟩
    exact ⟨f a,by unfold g; rw [dif_pos z,h (Classical.choose_spec z),m]⟩
  exact fun _ y a => (y _ _ _ ⟨⟨a,rfl⟩,rfl⟩).symm

end Bits

end
end DiagramForcing
