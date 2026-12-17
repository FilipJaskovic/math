import FJ.SetTheory.PartitionPrinciple.Forcing.Activation
import FJ.SetTheory.PartitionPrinciple.Diagrams.Suffixes.Countable
import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Capacity

/-! A compatible family with a small index set has a common extension.
In particular a countable family of dense decisions can be made at once. -/
namespace DiagramForcing.Bits
noncomputable section
variable {I κ A : Type 1} {c d e : Bits I κ}

theorem Extends.self (c : Bits I κ) : c.Extends c := fun _ _ _ h => h

theorem Extends.next (h : c.Extends d) (k : d.Extends e) : c.Extends e :=
  fun i j b x => k i j b (h i j b x)

def domain (c : Bits I κ) (p : I × κ) := ∃ b, c.bit p.1 p.2 b

open DiagramStage.Construction (ShortDomain Size)

theorem short (c : Bits I κ) : ShortDomain κ (Subtype c.domain) := by
  obtain ⟨J,s,f,h⟩ := c.thin
  have z (p : Subtype c.domain) : ∃ n, f n = some p.val :=
    let ⟨b,l⟩ := p.property
    h _ _ b l
  refine ⟨J,s,fun p => Classical.choose (z p),?_⟩
  intro p q e
  exact Subtype.ext (Option.some.inj ((Classical.choose_spec (z p)).symm.trans
    ((congrArg f e).trans (Classical.choose_spec (z q)))))

theorem unionSmall {X : Type _} (a : ShortDomain κ X) (f : X → Bits I κ) :
    Thin (fun i j b => ∃ x, (f x).bit i j b) := by
  classical
  obtain ⟨J,s,u,h⟩ := a.indexed (fun i => (f i).short)
  let t (j : J) : Option (I × κ) := if e : ∃ x, u x = j then
    some (Classical.choose e).2.val else none
  refine ⟨J,s,t,?_⟩
  rintro i k b ⟨x,w⟩
  let p : Σ i, Subtype (f i).domain := ⟨x,(i,k),b,w⟩
  have e : ∃ y, u y = u p := ⟨_,rfl⟩
  exact ⟨u p,by unfold t; rw [dif_pos e,h (Classical.choose_spec e)]⟩

theorem countablyClosed (f : Nat → Bits I κ) (a : ∀ n, (f n).Extends (f (n+1))) :
    ∃ d, ∀ n, (f n).Extends d := by
  have later {m n : Nat} (h : m ≤ n) : (f m).Extends (f n) := by
    induction h with
    | refl => exact Extends.self _
    | @step n _ ih => exact ih.next (a n)
  refine ⟨⟨fun i j b => ∃ n, (f n).bit i j b,?_,?_⟩,fun n _ _ _ x => ⟨n,x⟩⟩
  · rintro i j v w ⟨m,h⟩ ⟨n,k⟩
    exact (f (max m n)).clear (later (Nat.le_max_left m n) i j v h)
      (later (Nat.le_max_right m n) i j w k)
  · exact unionSmall (ShortDomain.ofCount (Size.same Nat)) f

def Decides (R : Nat → A → Bits I κ → Prop) (d : Bits I κ) :=
  ∃ f : Nat → A, ∀ n, R n (f n) d

theorem simultaneous {R : Nat → A → Bits I κ → Prop}
    (h : ∀ n, c.Dense (fun d => ∃ a, R n a d))
    (up : ∀ {n a d e}, R n a d → d.Extends e → R n a e) :
    c.Dense (Decides R) := by
  intro b u
  let B := {d : Bits I κ // c.Extends d}
  have step (n : Nat) (d : B) : ∃ e : B, d.val.Extends e.val ∧ ∃ a, R n a e.val := by
    obtain ⟨e,l,k⟩ := h n d.val d.property
    exact ⟨⟨e,d.property.next l⟩,l,k⟩
  let f : Nat → B := Nat.rec ⟨b,u⟩ (fun n d => Classical.choose (step n d))
  have p (n) : (f n).val.Extends (f (n+1)).val ∧ ∃ a, R n a (f (n+1)).val :=
    Classical.choose_spec (step n (f n))
  obtain ⟨e,k⟩ := countablyClosed (fun n => (f n).val) (fun n => (p n).1)
  exact ⟨e,k 0,fun n => Classical.choose (p n).2,
    fun n => up (Classical.choose_spec (p n).2) (k (n+1))⟩

end
end DiagramForcing.Bits
