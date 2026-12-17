import FJ.SetTheory.PartitionPrinciple.Logic.Forcing.Dense

/-! Transport a finite derivation to the selected structure.
Each occurrence of a ground axiom requires only one additional dense test. -/

namespace ChoiceProofs.Logic.Forcing
open CountableGround Event DiagramStage.Construction DiagramForcing LocalClasses
open SymmetricTree Tree Name Shelf
open LiftedProbe (Order)
noncomputable section
variable [ArraySize] {D I P C : Type 1} [Order D] [Order P]

variable (L : Stage D I P C) (S : Shelf C)
  {T : Theory} {n : Nat} {Γ : List (Formula n)} {p : Formula n}

theorem register (h : ∀ s, T s → Valid L S s) (d : Derives T Γ p) :
    Possible (fun e : State D I => Closure.Bound Nat (Subtype e.act) →
      Derives (readIn L S e) Γ p) := by
  induction d with
  | theory t => exact (tests L S (h _ t)).map fun _ u b => .theory (u b)
  | hyp a => exact Possible.fixed fun _ _ => .hyp a
  | weaken t _ u => exact u.map fun _ a b => .weaken t (a b)
  | rename f _ u => exact u.map fun _ a b => .rename f (a b)
  | nonempty _ u => exact u.map fun _ a b => .nonempty (a b)
  | cut _ _ u w => exact (u.and w).map fun _ a b => .cut (a.1 b) (a.2 b)
  | andI _ _ u w => exact (u.and w).map fun _ a b => .andI (a.1 b) (a.2 b)
  | andL _ u => exact u.map fun _ a b => .andL (a b)
  | andR _ u => exact u.map fun _ a b => .andR (a b)
  | negI _ _ u w => exact (u.and w).map fun _ a b => .negI (a.1 b) (a.2 b)
  | @absurd _ _ _ q _ _ _ u w =>
    exact (u.and w).map fun _ a b => .absurd (q:=q) (a.1 b) (a.2 b)
  | classical _ u => exact u.map fun _ a b => .classical (a b)
  | exI j _ u => exact u.map fun _ a b => .exI j (a b)
  | exE _ _ u w => exact (u.and w).map fun _ a b => .exE (a.1 b) (a.2 b)
  | refl j => exact Possible.fixed fun _ _ => .refl j
  | subst f _ _ u w => exact (u.and w).map fun _ a b => .subst f (a.1 b) (a.2 b)

theorem listing {e : State D I} (d : Listing (L.Model S e)) (s : Sentence) :
    trueIn d.rel s ↔ readIn L S e s := by
  have t := d.truth s Fin.elim0
  rw [show d.tag ∘ (Fin.elim0 : Fin 0 → Nat) = Fin.elim0 from
    funext fun i => Fin.elim0 i] at t
  exact t

def Enumerated := Possible (fun e : State D I => Closure.Bound Nat (Subtype e.act) →
  Nonempty (Listing (L.Model S e)))

theorem derivation (a : Enumerated L S) (h : ∀ s, T s → Valid L S s)
    {s : Sentence} (r : Proves T s) : Tests L S s := by
  apply ((register L S h r).and a).map
  rintro e ⟨f,g⟩ b
  obtain ⟨d⟩ := g b
  exact (listing L S d _).mp (sentenceSound (fun q => (listing L S d q).mpr) (f b))

end
end ChoiceProofs.Logic.Forcing
