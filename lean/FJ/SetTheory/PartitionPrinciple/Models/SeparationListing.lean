import FJ.SetTheory.PartitionPrinciple.Models.SeparationStatement
import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.WorldZF
import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.ClosureTerms

/-! Enumerate the interpreted membership structure without repetition. -/

namespace ChoiceProofs
open Material (Language Pairing Sets)
variable {V : Type 2} [Language V]


theorem numbers [Pairing V] (h : Material.ZF V) : ∃ f : Nat → V, Function.Injective f := by
  obtain ⟨e,k⟩ := h.empty
  let f : Nat → V := Nat.rec e (fun _ x => Pairing.two x x)
  have step (n : Nat) (z : V) : z ∈ f (n+1) ↔ z = f n := Pairing.mem.trans ⟨fun h => h.elim id id,Or.inl⟩
  have nz (m : Nat) : f (m+1) ≠ f 0 := by
    intro t
    exact k _ (t ▸ (step m _).mpr rfl : f m ∈ f 0)
  refine ⟨f,?_⟩
  intro i
  induction i with
  | zero =>
    rintro (_|m) w
    · rfl
    · exact (nz m w.symm).elim
  | succ i ih =>
    rintro (_|m) w
    · exact (nz i w).elim
    · exact congrArg Nat.succ (ih ((step m _).mp
        (w ▸ (step i _).mpr rfl : f i ∈ f (m+1))))

structure Listing (V : Type 2) where
  tag : Nat → V
  inj : Function.Injective tag
  surj : ∀ x, ∃ n, tag n = x

namespace Listing
variable (f : Nat → V) (g : V → Nat)

/-- The part sent forward in the Cantor–Bernstein bijection. -/
inductive Forward : Nat → Prop where
  | fresh (n) : (∀ x, g x ≠ n) → Forward n
  | step {n} : Forward n → Forward (g (f n))

omit [Language V] in
theorem enumerate (a : Function.Injective f) (b : Function.Injective g) :
    Nonempty (Listing V) := by
  classical
  let j (n : Nat) (x : V) := (Forward f g n ∧ f n = x) ∨ (¬Forward f g n ∧ g x = n)
  have all (n : Nat) : ∃ x, j n x := by
    by_cases p : Forward f g n
    · exact ⟨_,.inl ⟨p,rfl⟩⟩
    have t : ∃ x, g x = n :=
      Classical.byContradiction fun k => p (.fresh _ fun x w => k ⟨x,w⟩)
    exact ⟨_,.inr ⟨p,Classical.choose_spec t⟩⟩
  let e n := Classical.choose (all n)
  have l (n) : j n (e n) := Classical.choose_spec (all n)
  refine ⟨e,?_,?_⟩
  · intro i k w
    rcases l i with ⟨p,x⟩|⟨p,x⟩ <;> rcases l k with ⟨q,y⟩|⟨q,y⟩
    · exact a (x.trans (w.trans y.symm))
    · exact (q ((congrArg g (x.trans w) |>.trans y) ▸ p.step)).elim
    · exact (p ((congrArg g (y.trans w.symm) |>.trans x) ▸ q.step)).elim
    · exact x.symm.trans ((congrArg g w).trans y)
  intro x
  by_cases p : Forward f g (g x)
  · have w : ∀ k, Forward f g k → k = g x → ∃ n, Forward f g n ∧ f n = x := by
      rintro _ (⟨i,u⟩|⟨v⟩) s
      · exact (u x s.symm).elim
      exact ⟨_,v,b s⟩
    obtain ⟨n,q,s⟩ := w _ p rfl
    exact ⟨n,((l n).resolve_right fun u => u.1 q).2.symm.trans s⟩
  exact ⟨g x,b ((l _).resolve_left fun u => p u.1).2⟩

theorem existsListing [Pairing V] (z : Material.ZF V)
    (w : CountableGround.Closure.Bound Nat V) : Nonempty (Listing V) := by
  obtain ⟨f,a⟩ := numbers z
  obtain ⟨g,b⟩ := w
  exact enumerate f g a b

variable (d : Listing V)
def rel : Relation := fun i j => d.tag i ∈ d.tag j

theorem wf (h : WellFounded (fun a b : V => a ∈ b)) : WellFounded d.rel := by
  have back (x : V) : ∀ n, d.tag n = x → Acc d.rel n := by
    induction x using h.induction with
    | h x ih =>
      rintro n rfl
      exact Acc.intro n fun m e => ih (d.tag m) e m rfl
  exact ⟨fun n => back _ n rfl⟩
end Listing
end ChoiceProofs
#print axioms ChoiceProofs.Listing.existsListing
