import FJ.SetTheory.PartitionPrinciple.Cardinals.Maps
import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelSums

/-! Formulas for graphs and their internal quantifiers. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V]


variable {Γ : Type u} {ρ : Vars V Γ} {x y z : Γ → V}

omit [Sets V] in
theorem Expr.maps (u : Expr ρ x) (v : Expr ρ y) (w : Expr ρ z) :
    Formula ρ (fun s => Maps (el (x s)) (el (y s)) (z s)) := by
  have a : Formula ρ (fun s =>
      (∀ k, k ∈ x s ↔ ∃ l, Material.edge (z s) k l) ∧
      (∀ k l, Material.edge (z s) k l → l ∈ y s) ∧ single (z s)) :=
    .and (.all (.iff (last.mem u.prev) (.ex (w.prev.prev.edge last.prev last))))
      (.and (.all (.all (.imp (w.prev.prev.edge last.prev last) (last.mem v.prev.prev))))
        (.all (.all (.all (.imp (w.prev.prev.prev.edge last.prev.prev last.prev)
          (.imp (w.prev.prev.prev.edge last.prev.prev last) (last.prev.eq last)))))))
  exact a.change fun _ => ⟨fun ⟨i,j,k⟩ => ⟨i,j,k⟩,fun k => ⟨k.defined,k.within,k.unique⟩⟩

theorem Expr.indexed (u : Expr ρ x) (v : Expr ρ y) :
    Formula ρ (fun s => Material.indexed (x s) (y s)) :=
  .ex (.and (v.prev.sub (u.prev.prod last)) (u.prev.maps last v.prev))

end
end Material.Cardinals
