import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelSeed

/-! Descriptions of the allowed choices are themselves formulas.
In particular only graphs from the internal power set can be chosen. -/
namespace Material
universe u
variable {V : Type u} [Language V] [Sets V]
open Language Sets

section
variable {Γ : Type u} {ρ : Vars V Γ}
omit [Sets V]
theorem Formula.change {p q : Γ → Prop} (d : Formula ρ p) (e : ∀ z, p z ↔ q z) :
    Formula ρ q := (funext fun z => propext (e z)) ▸ d

theorem Formula.single {r : Γ → V} (f : Term ρ r) :
    Formula ρ (fun z => Material.single (r z)) :=
  .all (.all (.all (.imp (.edge f.prev.prev.prev Term.last.prev.prev Term.last.prev)
    (.imp (.edge f.prev.prev.prev Term.last.prev.prev .last) (.eq Term.last.prev .last)))))

theorem Formula.distinct {r : Γ → V} (f : Term ρ r) :
    Formula ρ (fun z => Material.distinct (r z)) :=
  .all (.all (.all (.imp (.edge f.prev.prev.prev Term.last.prev.prev .last)
    (.imp (.edge f.prev.prev.prev Term.last.prev .last)
      (.eq Term.last.prev.prev Term.last.prev)))))

theorem defined_inj {p q : V → V → Prop} (d : Defined₂ p) (e : Defined₂ q) :
    Defined₂ (fun x r => Injection (p x) (q x) r) := by
  intro Γ ρ x y i f
  let test (z : Γ) :=
    (∀ a, p (x z) a ↔ ∃ b, edge (y z) a b) ∧
    (∀ a b, edge (y z) a b → q (x z) b) ∧ single (y z) ∧ distinct (y z)
  have g : Formula ρ test :=
    .and (.all (.iff (d i.prev .last)
      (.ex (.edge f.prev.prev Term.last.prev .last))))
      (.and (.all (.all (.imp (.edge f.prev.prev Term.last.prev .last) (e i.prev.prev .last))))
        (.and (.single f) (.distinct f)))
  exact g.change fun _ => ⟨fun ⟨a,b,c,d⟩ => ⟨⟨a,b,c⟩,d⟩,
    fun h => ⟨h.defined,h.within,h.unique,h.separates⟩⟩

end
end Material
#print axioms Material.defined_inj
