import FJ.SetTheory.PartitionPrinciple.Cardinals.Powers

/-! Project a sequence of pairs to its two coordinate sequences inside the model. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V] [Base V]

variable {I A B : V}

theorem projectFunctions (I A B : V) :
    functions I (A ⊗ B) ≼ functions I A ⊗ functions I B := by
  let F (f i : V) := left (ev f i)
  let G (f i : V) := right (ev f i)
  have d (f) : Fn (F f) := fun i => (fnEv f i).left
  have c (f) : Fn (G f) := fun i => (fnEv f i).right
  have x : Fn (fun f => table I (F f)) := fun f =>
    (Expr.const I).image (f:=fun _ i => pair i (F _ i))
      (Expr.last.pair (f.prev.ev Expr.last).left)
  have y : Fn (fun f => table I (G f)) := fun f =>
    (Expr.const I).image (f:=fun _ i => pair i (G _ i))
      (Expr.last.pair (f.prev.ev Expr.last).right)
  have coords {f i} (z : f ∈ functions I (A ⊗ B)) (k : i ∈ I) :
      F f i ∈ A ∧ G f i ∈ B ∧ ev f i = pair (F f i) (G f i) := by
    obtain ⟨v,w,t,u,q⟩ := prod_mem.mp (at_val (mem_functions.mp z).2 k)
    simp only [F,G,q,left_pair,right_pair,t,u,and_self]
  refine embed (f:=fun f => pair (table I (F f)) (table I (G f)))
    (fun f => (x f).pair (y f)) (fun {f} z => product.mpr
      ⟨table_mem (d f) (fun _ k => (coords z k).1),table_mem (c f) (fun _ k => (coords z k).2.1)⟩) ?_
  intro f g u v s
  obtain ⟨a,b⟩ := pair_eq s
  refine fnExt u v fun i m => (coords u m).2.2.trans
    ((pair_congr ?_ ?_).trans (coords v m).2.2.symm)
  · exact (ev_table (d f) m).symm.trans ((congrArg (fun t => ev t i) a).trans (ev_table (d g) m))
  exact (ev_table (c f) m).symm.trans ((congrArg (fun t => ev t i) b).trans (ev_table (c g) m))

theorem stableProduct (b : Inh I) (u : functions I A ≈ₛ A) (v : functions I B ≈ₛ B) :
    functions I (A ⊗ B) ≈ₛ A ⊗ B :=
  ⟨(projectFunctions ..).trans (u.prod v).fwd,const_le b _⟩

end
end Material.Cardinals
