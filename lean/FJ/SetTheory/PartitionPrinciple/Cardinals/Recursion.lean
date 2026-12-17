import FJ.SetTheory.PartitionPrinciple.Cardinals.Lex

/-! Transfinite recursion along an internal wellorder. A stage
depends on a graph only through its preceding values. The least
counterexamples used below are internal definable subsets. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V] [Base V]


variable {I A r l : V} {F : V → V} {R : V → V → V}

theorem graphOf (I : V) (d : Fn F) : ∃ g, indexed I g ∧ ∀ i, i ∈ I → ev g i = F i := by
  obtain ⟨g,k,w⟩ := toGraph I d
  exact ⟨g,k,fun i a => ((readGraph k i _).mp ((w ..).mpr ⟨a,rfl⟩)).2.symm⟩

theorem inductionOn {P : V → Prop} (o : OrderOn I l) (d : Pred P)
    (step : ∀ i, i ∈ I → (∀ j, j ∈ seg I l i → P j) → P i) :
    ∀ i, i ∈ I → P i := by
  intro i m
  apply Classical.byContradiction
  intro n
  obtain ⟨x,a,b,h⟩ := o.find (p:=fun x => ¬P x)
    (fun x => .neg (d (.term x))) ⟨i,m,n⟩
  apply b (step x a ?_)
  intro y g
  obtain ⟨u,v⟩ := mem_seg.mp g
  exact Classical.byContradiction fun w => v (h _ u w)

omit [Sets V] in
theorem earlier {i j : V} (o : OrderOn I l) (m : i ∈ I) (u : j ∈ seg I l i) :
    sub (seg I l j) (seg I l i) := by
  intro x w
  rw [← segSeg o m u] at w
  exact (mem_seg.mp w).1

def LocalStep (I l : V) (R : V → V → V) : Prop :=
  ∀ i, i ∈ I → ∀ f g, (∀ x, x ∈ seg I l i → ev f x = ev g x) → R i f = R i g

theorem recursion (o : OrderOn I l) (d : Fn₂ R) (s : LocalStep I l R) :
    ∃ g, indexed I g ∧ ∀ i, i ∈ I → ev g i = R i g := by
  let E i f := ∀ j, j ∈ seg I l i → ev f j = R j f
  have e : Pred₂ E := fun i f => .all (.imp
    (Expr.last.mem ((Expr.const I).seg (.const l) i.prev))
    ((f.prev.ev .last).eq (d .last f.prev)))
  let Q i v := i ∈ I ∧ ∃ f, E i f ∧ v = R i f
  have q : Pred₂ Q := fun i v => .and (i.mem (.const I))
    (.ex (.and (e i.prev .last) (v.prev.eq (d i.prev .last))))
  have uniq (i v w : V) (a : Q i v) (b : Q i w) : v = w := by
    obtain ⟨m,f,h,rfl⟩ := a
    obtain ⟨_,g,k,rfl⟩ := b
    apply s i m
    apply inductionOn (P:=fun x => ev f x = ev g x)
      (orderSub o (B:=seg I l i) fun _ u => (mem_seg.mp u).1)
      (fun x => (fnEv f x).eq (fnEv g x))
    intro j n ih
    rw [segSeg o m n] at ih
    exact (h _ n).trans ((s _ (mem_seg.mp n).1 _ _ ih).trans (k _ n).symm)
  let F i := pick (Q i)
  have t : Fn F := by
    intro Γ ρ x i
    exact Expr.pick (p:=fun s => Q (x s)) (q i.prev .last) (fun _ => uniq _)
  obtain ⟨g,w,k⟩ := graphOf I t
  refine ⟨g,w,?_⟩
  apply inductionOn (P:=fun i => ev g i = R i g) o
    (fun i => (fnEv g i).eq (d i (.const g)))
  intro i m a
  have u : Q i (R i g) := ⟨m,g,a,rfl⟩
  exact (k i m).trans (pick_unique u fun _ p => uniq _ _ _ p u)

end
end Material.Cardinals
