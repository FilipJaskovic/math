import FJ.SetTheory.PartitionPrinciple.Cardinals.Lex

/-! Multiplying a larger wellordered set by a square-absorbing
wellordered cardinal. The proof takes a least bad segment of a
given internal wellorder, without induction on external ordinals. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V] [Base V]


variable {A W B l r x y z : V}

theorem leastFailure {P : V → Prop} (o : OrderOn A l) (p : Pred P) (h : P A) :
    ∃ D, OrderOn D l ∧ P D ∧ ∀ i, i ∈ D → ¬ P (seg D l i) := by
  by_cases c : ∃ z, z ∈ A ∧ P (seg A l z)
  · obtain ⟨z,m,n,k⟩ := o.find (p:=fun i => P (seg A l i))
      (fun i => p ((Expr.const _).seg (.const _) (.term i))) c
    refine ⟨_,orderSub o (B:=seg A l z) (fun _ v => (mem_seg.mp v).1),n,?_⟩
    intro i u
    rw [segSeg o m u]
    exact fun a => (mem_seg.mp u).2 (k _ (mem_seg.mp u).1 a)
  exact ⟨A,o,h,fun i u a => c ⟨i,u,a⟩⟩

theorem boundedSegment (o : OrderOn A l) (w : WO W) (h : ¬A ⊗ W ≼ A) :
    ∃ i, i ∈ A ∧ A ≼ (seg A l i ⊗ W) ⊕ₛ W := by
  obtain ⟨m,k,b⟩ := lexOrder o w
  obtain ⟨z,u,r⟩ := asSegment k (show WO A from ⟨_,o⟩) h
  obtain ⟨i,x,a,g,rfl⟩ := prod_mem.mp u
  let D := two i i
  have e : D ⊗ W ≼ W := by
    apply embed (f:=right) (fun x => x.right)
    · intro _ n
      obtain ⟨_,_,_,q,rfl⟩ := prod_mem.mp n
      rwa [right_pair]
    intro _ _ t v l
    obtain ⟨_,_,p,_,rfl⟩ := prod_mem.mp t
    obtain ⟨_,_,q,_,rfl⟩ := prod_mem.mp v
    simp only [D,mem_two,or_self] at p q
    rw [right_pair,right_pair] at l
    rw [p,q,l]
  refine ⟨i,a,r.bwd.trans (Material.embeds.trans ?_ (plusLe (le_refl _) e))⟩
  apply coverLe
  intro _ n
  obtain ⟨v,s⟩ := mem_seg.mp n
  obtain ⟨j,y,j₁,j₂,rfl⟩ := prod_mem.mp v
  by_cases c : i = j
  · exact .inr (product.mpr ⟨mem_two.mpr (.inl c.symm),j₂⟩)
  exact .inl (product.mpr ⟨mem_seg.mpr ⟨j₁,fun t => s (b i x j y a g j₁ j₂ t c)⟩,j₂⟩)

theorem absorbSmaller (o : WO A) (w : WO W) (u : Inh W) (d : Doubles W) (s : W ⊗ W ≼ W)
    (h : W ≼ A) : A ⊗ W ≼ A := by
  obtain ⟨l,o⟩ := o
  apply Classical.byContradiction
  intro n
  let P (X : V) := W ≼ X ∧ ¬ X ⊗ W ≼ X
  have p : Pred P := fun x => .and ((Expr.const W).le x) (.neg ((x.prod (.const W)).le x))
  obtain ⟨D,g,⟨a,b⟩,k⟩ := leastFailure o p ⟨h,n⟩
  obtain ⟨i,m,r⟩ := boundedSegment g w b
  rcases (wo_seg g i).compare w with t|t
  · have v := r.trans (d.add ((prodLe t (le_refl _)).trans s) (le_refl W))
    exact b ((prodLe v (le_refl _)).trans (s.trans a))
  have f : seg D l i ⊗ W ≼ seg D l i := Classical.byContradiction fun v => k _ m ⟨t,v⟩
  obtain ⟨_,j⟩ := u
  have q : Doubles (seg D l i) := (d.prod _).move ⟨f,coord₁ j⟩
  exact b ((prodLe (r.trans (q.add f t)) (le_refl _)).trans (f.trans
    (sub_le fun _ v => (mem_seg.mp v).1)))

theorem Basis.scale {B H : V} (t : Basis B H) (m : Width H W)
    (o : WO A) (h : W ≼ A) : A ⊗ W ≼ A :=
  absorbSmaller o m.wo (t.hm m) (t.dm m) (t.mm m) h

theorem Basis.double {B H : V} (t : Basis B H) (m : Width H W)
    (o : WO A) (h : W ≼ A) : Doubles A := by
  obtain ⟨_,j⟩ := t.hm m
  exact ((t.dm m).prod _).move ⟨t.scale m o h,coord₁ j⟩

end
end Material.Cardinals
