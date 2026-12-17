import FJ.SetTheory.PartitionPrinciple.Cardinals.Enumeration

/-! Section 14. For wellorderable summands the comparison can even be
made separately in each row. The only choices of injections are indexed
by pairs of order types, drawn from a wellorderable product. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V] [Base V]


variable {S H I A B W l m r s : V} {F G P Q D E : V → V}

theorem Enumerates.compare (ac : ChoiceWO V)
    (p : Enumerates I F A l P D) (q : Enumerates I G B m Q E)
    (u : WO A) (v : WO B) (k : ∀ i, i ∈ I → F i ≼ G i) :
    ∃ h, ∀ i, i ∈ I → Injection (el (seg A l (P i))) (el (seg B m (Q i)))
      (ev h (pair (P i) (Q i))) := by
  let U z := seg A l (left z)
  let T z := seg B m (right z)
  have d : Fn U := fun z => (Expr.const _).seg (.const _) z.left
  have e : Fn T := fun z => (Expr.const _).seg (.const _) z.right
  let R z f := U z ≼ T z → Injection (el (U z)) (el (T z)) f
  have a : Pred₂ R := fun z f => .imp ((d z).le (e z)) ((d z).injects (e z) f)
  obtain ⟨h,t⟩ := (u.prod v).choose ac a (by
    intro z _
    by_cases w : U z ≼ T z
    · obtain ⟨f,_,b⟩ := w
      exact ⟨f,fun _ => b⟩
    exact ⟨nil,fun b => (w b).elim⟩)
  refine ⟨h,fun i a => ?_⟩
  obtain ⟨b,c,_⟩ := p i a
  obtain ⟨j,o,y⟩ := q i a
  have w := t _ (product.mpr ⟨b,j⟩)
  simp only [R,U,T,left_pair,right_pair] at w
  exact w (c.cleaned.trans ((k i a).trans (ontoSize o y).bwd))

/-- A function in the model which preserves the row index and is injective
on every row. -/
def FitsRows (I : V) (F G : V → V) (r : V) :=
  indexed (total I F) r ∧ ∀ i, i ∈ I → ∀ x, x ∈ F i → ev r (pair i x) ∈ G i ∧
    ∀ y, y ∈ F i → ev r (pair i x) = ev r (pair i y) → x = y

theorem RowOrders.fit (seed : Seed S) (f : Fn F) (g : Fn G)
    (a : RowOrders I F r) (b : RowOrders I G s)
    (k : ∀ i, i ∈ I → F i ≼ G i) : ∃ t, FitsRows I F G t := by
  obtain ⟨A,⟨l,o⟩,d⟩ := large seed (un (image I F))
  obtain ⟨B,⟨m,w⟩,e⟩ := large seed (un (image I G))
  obtain ⟨P,D,p,h,j⟩ := a.enumerate f o d
  obtain ⟨Q,E,q,v,y⟩ := b.enumerate g w e
  obtain ⟨t,z⟩ := j.compare seed.choiceWO y ⟨_,o⟩ ⟨_,w⟩ k
  let C i := ev t (pair (P i) (Q i))
  let L x := ev (E (left x)) (ev (C (left x)) (reverseAt (D (left x)) (right x)))
  have c : Fn C := fun i => fnEv t ((p i).pair (q i))
  have l : Fn L := fun x => (v x.left).ev ((c x.left).ev ((h x.left).reverseAt x.right))
  obtain ⟨t',u,r'⟩ := graphOf (total I F) l
  refine ⟨t',u,fun i m x n => ?_⟩
  have eq (x : V) (n : x ∈ F i) :
      ev t' (pair i x) = ev (E i) (ev (C i) (reverseAt (D i) x)) := by
    rw [r' _ ((tag f).mpr ⟨m,n⟩)]
    simp only [L,left_pair,right_pair]
  obtain ⟨_,i₁,o₁⟩ := j i m
  obtain ⟨_,i₂,_⟩ := y i m
  have z' := z i m
  obtain ⟨k₁,b₁⟩ := back i₁ o₁ n
  have a₁ := at_val z'.toMaps k₁
  rw [eq _ n]
  refine ⟨at_val i₂.toMaps a₁,?_⟩
  intro y' n' r''
  rw [eq _ n'] at r''
  obtain ⟨k₂,b₂⟩ := back i₁ o₁ n'
  have z'' := cancel z' k₁ k₂ (cancel i₂ a₁ (at_val z'.toMaps k₂) r'')
  rw [← z''] at b₂
  exact i₁.val b₁ b₂

theorem FitsRows.le (f : Fn F) (g : Fn G) (v : FitsRows I F G r) :
    total I F ≼ total I G := by
  apply embed (f:=fun z => pair (left z) (ev r z)) (fun z => z.left.pair (fnEv r z))
  · intro z t
    obtain ⟨i,x,m,n,rfl⟩ := (mem_total f).mp t
    rw [left_pair]
    exact (tag g).mpr ⟨m,(v.2 i m x n).1⟩
  intro x y a b h
  obtain ⟨i,x,m,n,rfl⟩ := (mem_total f).mp a
  obtain ⟨j,y,_,o,rfl⟩ := (mem_total f).mp b
  rw [left_pair,left_pair] at h
  obtain ⟨rfl,d⟩ := pair_eq h
  exact congrArg (pair i) ((v.2 i m x n).2 y o d)

/-- The index set is arbitrary. It is the members of the family
which must individually admit wellorders. -/
structure MemberChoice (V : Type u) [Language V] [Sets V] [Base V] : Prop where
  orders : ∀ I f : V, indexed I f → (∀ i, i ∈ I → WO (ev f i)) →
    ∃ r, RowOrders I (ev f) r
  choose : ∀ I f : V, indexed I f → (∀ i, i ∈ I → WO (ev f i) ∧ Inh (ev f i)) →
    ∃ c, indexed I c ∧ ∀ i, i ∈ I → ev c i ∈ ev f i
  sum : ∀ I f g X Y : V, indexed I f → indexed I g →
    (∀ i x y, edge f i x → edge g i y → WO x ∧ bijects x y) →
    sumOf I f X → sumOf I g Y → bijects X Y

theorem LocalLabels.choice (a : LocalLabels S W) (o : WO W) (pp : PP V) (s : Seed S) :
    MemberChoice V := by
  have orders (I f : V) (_ : indexed I f) (m : ∀ i, i ∈ I → WO (ev f i)) :
      ∃ t, RowOrders I (ev f) t := by
    obtain ⟨_,_,⟨_,k⟩,l⟩ := a.global o pp s (fnEv f) m
    exact l.orders (fnEv f) k
  refine ⟨orders,?_,?_⟩
  · intro I f k m
    obtain ⟨r,t⟩ := orders I f k (fun i a => (m i a).1)
    exact t.select (fnEv f) fun i a => (m i a).2
  intro I f g X Y u v t x y
  have p (i : V) (b : i ∈ I) : WO (ev f i) ∧ ev f i ≈ₛ ev g i := by
    obtain ⟨m,n⟩ := t i _ _ ((readGraph u ..).mpr ⟨b,rfl⟩) ((readGraph v ..).mpr ⟨b,rfl⟩)
    exact ⟨m,ofBij n⟩
  obtain ⟨_,q⟩ := orders _ _ u fun i b => (p i b).1
  obtain ⟨_,k⟩ := orders _ _ v fun i b => (p i b).1.down (p i b).2.bwd
  obtain ⟨_,l⟩ := q.fit s (fnEv f) (fnEv g) k fun i b => (p i b).2.fwd
  obtain ⟨_,r⟩ := k.fit s (fnEv g) (fnEv f) q fun i b => (p i b).2.bwd
  rw [sumEq u x,sumEq v y]
  exact Same.bij ⟨l.le (fnEv f) (fnEv g),r.le (fnEv g) (fnEv f)⟩

end
end Material.Cardinals
