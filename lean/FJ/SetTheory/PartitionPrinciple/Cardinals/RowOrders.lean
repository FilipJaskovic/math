import FJ.SetTheory.PartitionPrinciple.Cardinals.GlobalLabels

/-! Pull back one wellorder on the label set. Both the orders and
their least elements are assembled into functions in the model. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V] [Base V]


variable {I W l g r : V} {F : V → V}

/-- Simultaneously specified wellorders on the members of a family. -/
def RowOrders (I : V) (F : V → V) (r : V) :=
  indexed I r ∧ ∀ i, i ∈ I → sub (ev r i) (F i ⊗ F i) ∧ OrderOn (F i) (ev r i)

def pull (F : V → V) (g l i : V) := cut (F i ⊗ F i) fun z =>
  edge l (ev g (pair i (left z))) (ev g (pair i (right z)))

theorem fnPull (d : Fn F) (g l : V) : Fn (pull F g l) := by
  intro Γ ρ x i
  exact ((d i).prod (d i)).cut (p:=fun s z =>
    edge l (ev g (pair (x s) (left z))) (ev g (pair (x s) (right z))))
      ((Expr.const _).edge (fnEv g (i.prev.pair Expr.last.left))
        (fnEv g (i.prev.pair Expr.last.right)))

theorem memPull {i x y : V} :
    edge (pull F g l i) x y ↔ x ∈ F i ∧ y ∈ F i ∧
      edge l (ev g (pair i x)) (ev g (pair i y)) := by
  unfold pull edge
  rw [mem_cut (p:=fun z => pair (ev g (pair i (left z))) (ev g (pair i (right z))) ∈ l)
    (fun z => ((fnEv g ((Expr.const _).pair z.left)).pair
      (fnEv g ((Expr.const _).pair z.right))).mem (.const _)),
    product,left_pair,right_pair,and_assoc]

theorem Labels.orders (k : Labels I F W (ev g)) (d : Fn F) (o : OrderOn W l) :
    ∃ r, RowOrders I F r := by
  obtain ⟨r,a,b⟩ := graphOf I (fnPull d g l)
  refine ⟨r,a,fun i m => ?_⟩
  rw [b _ m]
  constructor
  · intro z t
    exact ((mem_cut (p:=fun z => edge l (ev g (pair i (left z))) (ev g (pair i (right z))))
      (fun z => (Expr.const _).edge (fnEv g ((Expr.const _).pair z.left))
        (fnEv g ((Expr.const _).pair z.right)))).mp t).1
  constructor
  · intro x y u v p q
    exact (k i m x u).2 _ v (o.antisymm _ _ (k i m x u).1 (k i m y v).1
      (memPull.mp p).2.2 (memPull.mp q).2.2)
  rintro D s ⟨x,c⟩
  have t : Fn (fun x => ev g (pair i x)) := fun x => fnEv g ((Expr.const _).pair x)
  obtain ⟨_,v,f⟩ := o.least _ (subImage t (A:=D) fun y u => (k i m y (s _ u)).1)
    ⟨_,(mem_image t).mpr ⟨x,c,rfl⟩⟩
  obtain ⟨w,u,rfl⟩ := (mem_image t).mp v
  exact ⟨w,u,fun y z => memPull.mpr ⟨s _ u,s _ z,f _ ((mem_image t).mpr ⟨y,z,rfl⟩)⟩⟩

theorem RowOrders.select (a : RowOrders I F r) (d : Fn F) (n : ∀ i, i ∈ I → Inh (F i)) :
    ∃ c, indexed I c ∧ ∀ i, i ∈ I → ev c i ∈ F i := by
  let R i x := i ∈ I ∧ x ∈ F i ∧ ∀ y, y ∈ F i → edge (ev r i) x y
  have b : Pred₂ R := fun i x =>
    .and (i.mem (.const I)) (.and (x.mem (d i)) (.all (.imp (Expr.last.mem (d i.prev))
      ((fnEv r i.prev).edge x.prev .last))))
  have one (i x y : V) (p : R i x) (q : R i y) : x = y :=
    (a.2 i p.1).2.antisymm _ _ p.2.1 q.2.1 (p.2.2 y q.2.1) (q.2.2 x p.2.1)
  let C i := pick (R i)
  have f : Fn C := by
    intro Γ ρ z i
    exact Expr.pick (p:=fun s => R (z s)) (b i.prev .last) (fun _ => one _)
  obtain ⟨c,u,v⟩ := graphOf I f
  refine ⟨c,u,fun i t => ?_⟩
  obtain ⟨x,p,q⟩ := (a.2 i t).2.least _ (fun _ h => h) (n _ t)
  have k : R i x := ⟨t,p,q⟩
  rw [v _ t,show C i = x from pick_unique k (fun _ s => one i _ _ s k)]
  exact p

end
end Material.Cardinals
