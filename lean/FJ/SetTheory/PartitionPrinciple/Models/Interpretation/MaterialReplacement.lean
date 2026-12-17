import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.WorldCollection

/-! Collection and first-order Separation yield Replacement.
To express the range, interchange the two free variables and
bind the variable for the argument. -/
namespace Material
open Language
universe u
variable {V : Type u} [Language V]

variable {Δ Γ : Type u} {ρ : Vars V Δ} {σ : Vars V Γ}
def accepts (ρ : Vars V Δ) (σ : Vars V Γ) (f : Γ → Δ) :=
  ∀ x, ρ x → σ (fun z => x (f z))

theorem shiftTerm {x : Δ → V} (a : Term ρ x) {f : Γ → Δ} (h : accepts ρ σ f) :
    Term σ (fun z => x (f z)) := by
  induction a with
  | param p => exact .param p
  | var v => exact .var (h _ v)
  | pair _ _ k l => exact .pair k l

omit [Language V] in
theorem shiftBind {f : Γ → Δ} (h : accepts ρ σ f) :
    accepts (bind ρ) (bind σ) (fun z => (f z.1,z.2)) := by
  rintro x (rfl|⟨g,u,rfl⟩)
  · exact .inl rfl
  exact .inr ⟨_,h g u,rfl⟩

theorem shiftFormula {p : Δ → Prop} (a : Formula ρ p) {f : Γ → Δ}
    (h : accepts ρ σ f) : Formula σ (fun z => p (f z)) := by
  induction a generalizing Γ with
  | mem x y => exact .mem (shiftTerm x h) (shiftTerm y h)
  | eq x y => exact .eq (shiftTerm x h) (shiftTerm y h)
  | and _ _ x y => exact .and (x h) (y h)
  | or _ _ x y => exact .or (x h) (y h)
  | iff _ _ x y => exact .iff (x h) (y h)
  | imp _ _ x y => exact .imp (x h) (y h)
  | neg _ x => exact .neg (x h)
  | ex _ x => exact .ex (x (shiftBind h))
  | all _ x => exact .all (x (shiftBind h))

theorem rangeFormula {p : V → V → Prop} (a : Binary p) (x : V) :
    Formula current (fun w => ∃ z, z ∈ x ∧ p z w) := by
  have s : accepts (bind current) (bind current) (fun w : V × V => (w.2,w.1)) := by
    rintro y (rfl|⟨g,r,rfl⟩)
    · exact .inr ⟨id,rfl,rfl⟩
    cases show g = id from r
    exact .inl rfl
  exact .ex (.and (.mem Term.last (.param _)) (shiftFormula a s))

def Replaces (V : Type u) [Language V] :=
  ∀ {p : V → V → Prop}, Binary p → ∀ x : V,
    (∀ z, z ∈ x → ∀ v w, p z v → p z w → v = w) →
    ∃ y : V, ∀ w, w ∈ y ↔ ∃ z, z ∈ x ∧ p z w

theorem replace (s : Separates V) (b : Collects V) : Replaces V := by
  intro p a x k
  obtain ⟨t,c⟩ := b a x
  obtain ⟨y,j⟩ := s (rangeFormula a x) t
  refine ⟨y,fun w => (j w).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨z,v,u⟩
  obtain ⟨r,n,q⟩ := c z v ⟨w,u⟩
  exact k z v r w q u ▸ n

end Material
#print axioms Material.replace
