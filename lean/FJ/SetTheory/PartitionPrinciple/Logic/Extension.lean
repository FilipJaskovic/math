import FJ.SetTheory.PartitionPrinciple.Logic.ProofRules

/-! Restrict consistency along an inclusion of theories. -/

namespace ChoiceProofs.Logic
variable {n : Nat} {Γ : List (Formula n)} {p : Formula n} {T U : Theory}

theorem Derives.mono (d : Derives T Γ p) (i : ∀ s, T s → U s) : Derives U Γ p := by
  induction d with
  | theory t => exact .theory (i _ t)
  | hyp a => exact .hyp a
  | weaken b _ u => exact .weaken b u
  | rename f _ u => exact .rename f u
  | nonempty _ u => exact .nonempty u
  | cut _ _ u w => exact .cut u w
  | andI _ _ u w => exact .andI u w
  | andL _ u => exact .andL u
  | andR _ u => exact .andR u
  | negI _ _ u w => exact .negI u w
  | @absurd _ _ _ q _ _ _ u w => exact .absurd (q:=q) u w
  | classical _ u => exact .classical u
  | exI j _ u => exact .exI j u
  | exE _ _ u w => exact .exE u w
  | refl j => exact .refl j
  | subst a _ _ u w => exact .subst a u w

theorem Consistent.restrict (c : Consistent U) (i : ∀ s, T s → U s) : Consistent T :=
  fun ⟨s,p,q⟩ => c ⟨s,Derives.mono p i,Derives.mono q i⟩

end ChoiceProofs.Logic
