import FJ.SetTheory.PartitionPrinciple.Cardinals.NormalForm

/-! Internal wellorders, strict segments and lexicographic products. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V] [Base V]


variable {A W B l r x y z : V}

omit [Sets V] [Base V] in
theorem orderSub (o : OrderOn A l) (h : sub B A) : OrderOn B l :=
  ⟨fun _ _ a b => o.antisymm _ _ (h _ a) (h _ b),
    fun _ t => o.least _ (fun _ a => h _ (t _ a))⟩

omit [Sets V] in
theorem orderRefl (o : OrderOn A l) (h : x ∈ A) : edge l x x := by
  obtain ⟨i,k,w⟩ := o.least (two x x) (by
    intro i u; rcases mem_two.mp u with rfl|rfl <;> exact h)
    ⟨x,mem_two.mpr (.inl rfl)⟩
  rcases mem_two.mp k with rfl|rfl <;> exact w _ k

omit [Sets V] in
theorem orderTotal (o : OrderOn A l) (h : x ∈ A) (k : y ∈ A) : edge l x y ∨ edge l y x := by
  obtain ⟨i,u,w⟩ := o.least (two x y) (by
    intro i v; rcases mem_two.mp v with rfl|rfl; exact h; exact k)
    ⟨x,mem_two.mpr (.inl rfl)⟩
  rcases mem_two.mp u with rfl|rfl
  · exact .inl (w _ (mem_two.mpr (.inr rfl)))
  exact .inr (w _ (mem_two.mpr (.inl rfl)))

omit [Sets V] in
theorem orderTrans (o : OrderOn A l) (h : x ∈ A) (k : y ∈ A) (m : z ∈ A)
    (i : edge l x y) (j : edge l y z) : edge l x z := by
  let U := join (two x y) (two z z)
  have a : x ∈ U := by simp [U]
  have b : y ∈ U := by simp [U]
  have c : z ∈ U := by simp [U]
  obtain ⟨d,u,w⟩ := o.least U (by
    intro d v; simp only [U,mem_join,mem_two,or_self] at v
    rcases v with (rfl|rfl)|rfl; exact h; exact k; exact m) ⟨x,a⟩
  simp only [U,mem_join,mem_two,or_self] at u
  rcases u with (rfl|rfl)|rfl
  · exact w _ c
  · exact (o.antisymm _ _ h k i (w _ a)).symm ▸ j
  exact o.antisymm _ _ k m j (w _ b) ▸ i

omit [Sets V] in
theorem segSeg (o : OrderOn A l) (h : z ∈ A) (k : y ∈ seg A l z) :
    seg (seg A l z) l y = seg A l y := by
  apply Base.zf.ext
  intro x
  rw [mem_seg,mem_seg,mem_seg]
  constructor
  · exact fun v => ⟨v.1.1,v.2⟩
  rintro ⟨m,n⟩
  obtain ⟨u,v⟩ := mem_seg.mp k
  exact ⟨⟨m,fun t => v (orderTrans o h m u t ((orderTotal o m u).resolve_right n))⟩,n⟩

theorem lexOrder (o : OrderOn A l) (w : WO W) :
    ∃ m, OrderOn (A ⊗ W) m ∧ ∀ i x j y, i ∈ A → x ∈ W → j ∈ A → y ∈ W →
      edge l i j → i ≠ j → edge m (pair i x) (pair j y) := by
  obtain ⟨r,h⟩ := w
  let P x y := edge l (left x) (left y) ∧ (left x = left y → edge r (right x) (right y))
  have p : Pred₂ P := fun x y => .and ((Expr.const _).edge x.left y.left)
    (.imp (x.left.eq y.left) ((Expr.const _).edge x.right y.right))
  obtain ⟨m,_,t⟩ := formTable (A ⊗ W) (A ⊗ W) (isDefined₂ p)
  refine ⟨m,⟨?_,?_⟩,?_⟩
  · intro x y a b u v
    have d := ((t ..).mp u).2.2
    have e := ((t ..).mp v).2.2
    obtain ⟨_,_,i,j,rfl⟩ := prod_mem.mp a
    obtain ⟨_,_,k,g,rfl⟩ := prod_mem.mp b
    simp only [P,left_pair,right_pair] at d e
    cases o.antisymm _ _ i k d.1 e.1
    exact congrArg _ (h.antisymm _ _ j g (d.2 rfl) (e.2 rfl))
  · rintro U s ⟨_,n⟩
    let P₁ i := ∃ x, x ∈ W ∧ pair i x ∈ U
    have d : Defined P₁ :=
      fun i => .ex (.and (.mem .last (.param W)) (.mem (.pair i.prev .last) (.param U)))
    obtain ⟨_,_,a,b,rfl⟩ := prod_mem.mp (s _ n)
    obtain ⟨i,e,⟨x,k,q⟩,v⟩ := o.find d ⟨_,a,_,b,n⟩
    obtain ⟨j,g,y,z⟩ := h.find (p:=fun j => pair i j ∈ U)
      (fun j => .mem (.pair (.param _) j) (.param _)) ⟨x,k,q⟩
    refine ⟨_,y,fun _ m => (t ..).mpr ⟨s _ y,s _ m,?_⟩⟩
    obtain ⟨_,_,p₁,p₂,rfl⟩ := prod_mem.mp (s _ m)
    simp only [P,left_pair,right_pair]
    exact ⟨v _ p₁ ⟨_,p₂,m⟩,by intro a; cases a; exact z _ p₂ m⟩
  intro i x j y a b c d u v
  apply (t ..).mpr
  refine ⟨product.mpr ⟨a,b⟩,product.mpr ⟨c,d⟩,?_⟩
  simp [P,u,v]

end
end Material.Cardinals
