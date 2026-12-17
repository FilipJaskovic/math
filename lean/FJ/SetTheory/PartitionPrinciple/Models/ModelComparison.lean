import FJ.SetTheory.PartitionPrinciple.Models.ModelMatch

/-! The matching is single-valued, is one-to-one, and exhausts at
least one of the two orders. -/
namespace Material
universe u
variable {V : Type u} [Language V] [Sets V]
open Language Sets

namespace Compare
variable {A l B m t x y z : V}

theorem unique (o : OrderOn A l) (p : OrderOn B m) (h : Fixed A l B m t) :
    single t := by
  let bad i := ∃ x y, edge t i x ∧ edge t i y ∧ x ≠ y
  have d : Defined bad := fun i => .ex (.ex (.and (.edge (.param _) i.prev.prev Term.last.prev)
    (.and (.edge (.param _) i.prev.prev .last) (.neg (.eq Term.last.prev .last)))))
  intro i x y f g
  apply Classical.byContradiction
  intro n
  obtain ⟨j,_,⟨a,b,u,v,k⟩,least⟩ := o.find (p:=bad) d
    ⟨i,((h ..).mp f).1,x,y,f,g,n⟩
  have wrong : ∀ {a b}, edge t j a → edge t j b → before B m a b → False := by
    intro a b ea eb lt
    obtain ⟨r,w,c⟩ := ((h ..).mp eb).2.2.2 _ lt
    obtain ⟨s,q,e⟩ := ((h ..).mp ea).2.2.1 _ w
    exact w.2.2 (least _ w.1 ⟨s,a,e,c,q.2.1⟩)
  exact wrong v u (other p ((h ..).mp u).2.1 ((h ..).mp v).2.1 k (wrong u v))

theorem oneToOne (o : OrderOn A l) (p : OrderOn B m) (h : Fixed A l B m t) :
    distinct t := by
  have s := unique o p h
  intro x y z u v
  have wrong : ∀ {i j}, edge t i z → edge t j z → before A l i j → False := by
    intro i j a b lt
    obtain ⟨w,r,c⟩ := ((h ..).mp b).2.2.1 _ lt
    exact r.2.1 (s _ _ _ c a)
  exact Classical.byContradiction fun k =>
    wrong v u (other o ((h ..).mp u).1 ((h ..).mp v).1 k (wrong u v))

theorem covers (o : OrderOn A l) (p : OrderOn B m) (h : Fixed A l B m t) :
    (∀ i, i ∈ A → ∃ x, edge t i x) ∨ (∀ x, x ∈ B → ∃ i, edge t i x) := by
  let left i := ¬∃ x, edge t i x
  let right x := ¬∃ i, edge t i x
  have dl : Defined left := fun i => .neg (.ex (.edge (.param _) i.prev .last))
  have dr : Defined right := fun x => .neg (.ex (.edge (.param _) .last x.prev))
  refine Classical.or_iff_not_imp_left.mpr fun n x b => Classical.byContradiction fun e => ?_
  have someLeft : ∃ i, i ∈ A ∧ left i :=
    Classical.byContradiction fun k => n (fun i a => Classical.byContradiction
      fun r => k ⟨i,a,r⟩)
  obtain ⟨j,a,q,l₁⟩ := o.find (p:=left) dl someLeft
  obtain ⟨y,c,r,l₂⟩ := p.find (p:=right) dr ⟨x,b,e⟩
  refine q ⟨y,(h ..).mpr ⟨a,c,?_,?_⟩⟩
  · intro u k
    obtain ⟨v,w⟩ : ∃ v, edge t u v :=
      Classical.byContradiction fun n => k.2.2 (l₁ _ k.1 n)
    have hv := (h ..).mp w
    refine ⟨v,?_,w⟩
    apply Classical.byContradiction
    intro f
    have ne : v ≠ y := fun eq => r ⟨_,eq ▸ w⟩
    obtain ⟨z,_,t'⟩ := hv.2.2.2 _ (other p hv.2.1 c ne f)
    exact r ⟨z,t'⟩
  intro v k
  obtain ⟨u,w⟩ : ∃ u, edge t u v :=
    Classical.byContradiction fun n => k.2.2 (l₂ _ k.1 n)
  have hu := (h ..).mp w
  refine ⟨u,?_,w⟩
  apply Classical.byContradiction
  intro f
  have ne : u ≠ j := fun eq => q ⟨_,eq ▸ w⟩
  obtain ⟨z,_,t'⟩ := hu.2.2.1 _ (other o hu.1 a ne f)
  exact q ⟨z,t'⟩

end Compare
open Compare

theorem OrderOn.compare {A l B m : V} (o : OrderOn A l) (p : OrderOn B m) :
    embeds A B ∨ embeds B A := by
  obtain ⟨t,h⟩ := existsFixed A l B m
  have s := unique o p h
  have d := oneToOne o p h
  rcases covers o p h with a|b
  · have i : Injection (el A) (el B) t :=
      ⟨⟨fun x => ⟨a x,fun ⟨_,e⟩ => ((h ..).mp e).1⟩,
        fun _ _ e => ((h ..).mp e).2.1,s⟩,d⟩
    exact .inl i.cleaned
  obtain ⟨u,v,g⟩ := graph B A (p:=fun y x => edge t x y)
    (fun y x => .edge (.param _) x y) (fun _ _ e =>
      ⟨((h ..).mp e).2.1,((h ..).mp e).1⟩)
  right
  refine ⟨u,v,⟨⟨?_,fun _ _ e => ((h ..).mp ((g ..).mp e)).1,?_⟩,?_⟩⟩
  · intro x
    exact ⟨fun k => (b x k).imp fun _ l => (g ..).mpr l,
      fun ⟨_,e⟩ => ((h ..).mp ((g ..).mp e)).2.1⟩
  · exact fun _ _ _ i j => d _ _ _ ((g ..).mp i) ((g ..).mp j)
  exact fun _ _ _ i j => s _ _ _ ((g ..).mp i) ((g ..).mp j)

end Material
#print axioms Material.OrderOn.compare
