import FJ.SetTheory.PartitionPrinciple.Models.Full.Probes
import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.BinaryNames

/-! Make all countably many observations in a template distinct at a real
cut, extending any prescribed binary condition. No size bound on I is used. -/

namespace DiagramForcing
open DiagramStage.Construction DiagramSelection LocalClasses
open LiftedProbe (Order)
noncomputable section
variable [ArraySize] {I G Ω : Type 1} [Group G] [Action G I] [Action G Ω]
local notation "K" => ArraySize.K
namespace Bits

omit [ArraySize] in
theorem Extends.readBelow {I κ : Type 1} {c d : Bits I κ} {F : I → κ → Bool}
    (h : c.Extends d) (m : d.Read F) : c.Read F :=
  fun _ _ _ f => m _ _ _ (h _ _ _ f)

theorem reserve (c : Bits I K) :
    ∃ f : K → K, Function.Injective f ∧ ∀ k i b, ¬c.bit i (f k) b := by
  obtain ⟨t,u⟩ := ArraySize.pairing.pairs
  have ok (k : K) : ∃ x, ∀ i b, ¬c.bit i (t (k,x)) b := by
    apply Classical.byContradiction
    intro n
    have e (x) : ∃ i, c.domain (i,t (k,x)) :=
      Classical.byContradiction fun v => n ⟨x,fun i b h => v ⟨i,b,h⟩⟩
    obtain ⟨_,w,f,g⟩ := c.short
    let z (x : K) : Subtype c.domain := ⟨_,Classical.choose_spec (e x)⟩
    apply ArraySize.large w (fun x => f (z x))
    intro i j l
    exact (Prod.mk.inj (u (congrArg (fun a : Subtype c.domain => a.val.2)
      (show z i = z j from g l)))).2
  refine ⟨fun k => t (k,Classical.choose (ok k)),?_,fun k => Classical.choose_spec (ok k)⟩
  exact fun _ _ e => (Prod.mk.inj (u e)).1


theorem indexOn (c : Bits I K) {A : Type 1} (w : Size K A) (z : A → I) :
    ∃ F, c.Read F ∧ ∃ b : A → K, ∀ a i, F (z a) (b a) = F i (b a) → z a = i := by
  classical
  obtain ⟨t,g,h⟩ := reserve c
  obtain ⟨f,k⟩ := w
  let F := fun i r => if p : ∃ a, t (f a) = r then
    decide (z (Classical.choose p) = i) else decide (c.bit i r true)
  have e (a) (i) : F i (t (f a)) = decide (z a = i) := by
    have p : ∃ x, t (f x) = t (f a) := ⟨a,rfl⟩
    dsimp only [F]
    rw [dif_pos p,k (g (Classical.choose_spec p))]
  refine ⟨F,?_,fun a => t (f a),?_⟩
  · intro i a b l
    have p : ¬∃ x, t (f x) = a := by rintro ⟨x,rfl⟩; exact h (f x) i b l
    dsimp only [F]
    rw [dif_neg p]
    cases b
    · exact decide_eq_false (fun t => Bool.noConfusion (c.clear l t))
    exact decide_eq_true l
  intro a i q
  simp only [e,decide_true,eq_comm (a:=true),decide_eq_true_eq] at q
  exact q

end Bits

namespace Probe
variable (t : Test G Ω I (Probe K I))

theorem denseCut (c : Bits I K)
    (into : ∀ F, c.Read F → ∃ u : Ω, bits t u = F) :
    ∃ u : Ω, c.Read (bits t u) ∧ ∃ a : K, t.separates u (digit a) := by
  let X := ULift.{1} Nat × ULift.{1} Nat × ULift.{1} Nat
  let z (a : X) := t.rep a.1.down • t.site a.2.1.down a.2.2.down
  have n : Size K (ULift.{1} Nat) := ArraySize.pairing.numbers.via ULift.down (fun _ _ e => congrArg ULift.up e)
  obtain ⟨F,l,f,h⟩ := c.indexOn (ArraySize.pairing.product n (ArraySize.pairing.product n n)) z
  obtain ⟨u,rfl⟩ := into F l
  obtain ⟨b,w⟩ := Test.boundFour (fun i _ m n => f (⟨i⟩,⟨m⟩,⟨n⟩))
  refine ⟨u,l,b,t.separatesAt _ _ ?_⟩
  intro i j m n e
  exact h (⟨i⟩,⟨m⟩,⟨n⟩) (t.rep j • t.site m n)
    (congrFun e ⟨digit _,w i j m n⟩)

end Probe
end
end DiagramForcing
