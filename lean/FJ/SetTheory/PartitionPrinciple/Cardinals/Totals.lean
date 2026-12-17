import FJ.SetTheory.PartitionPrinciple.Cardinals.Ordered

/-! A wellordered assembly of internal comparisons. All the chosen
graphs are retrieved by evaluation of one function in the model. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V] [Base V]

variable {I J X Y A B r : V} {F G : V → V}

theorem WO.image (h : WO I) (d : Fn F) : WO (Cardinals.image I F) := by
  obtain ⟨l,o⟩ := h
  have rel : Defined₂ (fun y x => y = F x) :=
    isDefined₂ (p:=fun y x => y = F x) (fun y x => y.eq (d x))
  have t : Defined₂ (fun y x => first I l (fun v => y = F v) x) :=
    defined_first (p:=fun y x => y = F x) I l rel
  let p := fun y x => first I l (fun v => y = F v) x
  obtain ⟨a,s,q⟩ := graph (Cardinals.image I F) I (p:=p) t (fun y x k =>
    ⟨(mem_image d).mpr ⟨x,k.1,k.2.1⟩,k.1⟩)
  apply WO.down (show WO I from ⟨_,o⟩)
  refine ⟨a,s,⟨⟨?_,fun _ _ e => ((q ..).mp e).1,fun _ _ _ e f =>
    o.one ((q ..).mp e) ((q ..).mp f)⟩,
    fun _ _ _ e f => ((q ..).mp e).2.1.trans ((q ..).mp f).2.1.symm⟩⟩
  intro y
  constructor
  · intro k
    exact (o.find (p:=fun x => y = F x) (fun x => rel (.param _) x)
      ((mem_image d).mp k)).imp (fun _ m => (q ..).mpr m)
  rintro ⟨x,e⟩
  exact (product.mp (s _ e)).1

theorem imageLe (pp : PP V) (d : Fn F) (X : V) : image X F ≼ X := by
  apply pp
  apply onto d (fun a => (mem_image d).mpr ⟨_,a,rfl⟩)
  intro _ w
  obtain ⟨_,a,rfl⟩ := (mem_image d).mp w
  exact ⟨_,a,rfl⟩

theorem totalLe (o : WO I) (ac : ChoiceWO V) (d : Fn F) (e : Fn G)
    (k : ∀ i, i ∈ I → F i ≼ G i) : total I F ≼ total I G := by
  let p i r := Injection (el (F i)) (el (G i)) r
  have h : Pred₂ p := fun i r => (d i).injects (e i) r
  obtain ⟨g,t⟩ := o.choose ac h (fun i v => by obtain ⟨r,_,a⟩ := k i v; exact ⟨r,a⟩)
  apply embed (f:=fun z => pair (left z) (ev (ev g (left z)) (right z)))
    (fun z => z.left.pair (((Expr.const g).ev z.left).ev z.right))
  · intro _ b
    obtain ⟨_,_,m,n,rfl⟩ := (mem_total d).mp b
    rw [left_pair,right_pair]
    exact (tag e).mpr ⟨m,at_val (t _ m).toMaps n⟩
  intro _ _ b c a
  obtain ⟨_,_,m,n,rfl⟩ := (mem_total d).mp b
  obtain ⟨_,_,_,w,rfl⟩ := (mem_total d).mp c
  simp only [left_pair,right_pair] at a
  cases (pair_eq a).1
  exact congrArg _ (cancel (t _ m) n w (pair_eq a).2)

theorem totalSame (o : WO I) (ac : ChoiceWO V) (d : Fn F) (e : Fn G)
    (k : ∀ i, i ∈ I → F i ≈ₛ G i) : total I F ≈ₛ total I G :=
  ⟨totalLe o ac d e fun i h => (k i h).fwd,totalLe o ac e d fun i h => (k i h).bwd⟩

theorem rowLe (d : Fn F) {i : V} (m : i ∈ I) : F i ≼ total I F :=
  embed (f:=pair i) (fun v => (Expr.const _).pair v)
    (fun k => (tag d).mpr ⟨m,k⟩) (fun _ _ e => (pair_eq e).2)

theorem inclLe (d : Fn F) (h : sub J I) : total J F ≼ total I F := by
  apply sub_le
  intro z u
  obtain ⟨i,x,m,n,rfl⟩ := (mem_total d).mp u
  exact (tag d).mpr ⟨h i m,n⟩

theorem indexLe (pp : PP V) (d : Fn F) (k : ∀ i, i ∈ I → Inh (F i)) :
    I ≼ total I F := by
  apply pp
  apply onto (f:=left) (fun z => z.left)
  · intro _ m
    obtain ⟨_,_,b,_,rfl⟩ := (mem_total d).mp m
    rwa [left_pair]
  intro i b
  obtain ⟨x,n⟩ := k i b
  exact ⟨_,(tag d).mpr ⟨b,n⟩,left_pair i x⟩

theorem toGraph (I : V) (d : Fn F) :
    ∃ g, indexed I g ∧ ∀ i y, edge g i y ↔ i ∈ I ∧ y = F i := by
  obtain ⟨g,s,h,t⟩ := into (A:=I) (B:=image I F) d
    (fun m => (mem_image d).mpr ⟨_,m,rfl⟩)
  exact ⟨g,⟨_,s,h⟩,t⟩

omit [Sets V] in
theorem sumGraph (d : Fn F) (h : ∀ i y, edge r i y ↔ i ∈ I ∧ y = F i) :
    sumOf I r (total I F) := by
  intro z
  rw [mem_total d]
  constructor
  · rintro ⟨i,x,m,n,e⟩
    exact ⟨i,F i,x,m,(h ..).mpr ⟨m,rfl⟩,n,e⟩
  rintro ⟨i,A,x,m,k,n,e⟩
  cases ((h ..).mp k).2
  exact ⟨i,x,m,n,e⟩

theorem readGraph (h : indexed I r) : ∀ i y, edge r i y ↔ i ∈ I ∧ y = ev r i := by
  obtain ⟨_,_,m⟩ := h
  intro i y
  constructor
  · exact fun u => ⟨m.src u,(value m.unique u).symm⟩
  rintro ⟨v,rfl⟩
  exact app m v

theorem sumEq (h : indexed I r) (k : sumOf I r X) : X = total I (ev r) :=
  Sets.ext fun z => (k z).trans
    (sumGraph (F:=ev r) (fun x => (Expr.const _).ev x) (readGraph h) z).symm

theorem totalEq (d : Fn F) (e : Fn G) (h : ∀ i, i ∈ I → F i = G i) :
    total I F = total I G := by
  apply Sets.ext
  intro z
  rw [mem_total d,mem_total e]
  exact ⟨fun ⟨i,x,u,v,k⟩ => ⟨i,x,u,h _ u ▸ v,k⟩,
    fun ⟨i,x,u,v,k⟩ => ⟨i,x,u,(h _ u).symm ▸ v,k⟩⟩

theorem totalProd (d : Fn F) (I A : V) :
    total I (fun i => F i ⊗ A) ≈ₛ total I F ⊗ A := by
  have u : Fn (fun i => F i ⊗ A) := fun i => (d i).prod (.const _)
  let f (z : V) := pair (pair (left z) (left (right z))) (right (right z))
  let g (z : V) := pair (left (left z)) (pair (right (left z)) (right z))
  have i : ∀ z, z ∈ total I (fun i => F i ⊗ A) → f z ∈ total I F ⊗ A ∧ g (f z) = z := by
    intro _ k
    obtain ⟨_,_,p,q,rfl⟩ := (mem_total u).mp k
    obtain ⟨_,_,a,b,rfl⟩ := prod_mem.mp q
    simp [g,f,product,tag d,a,b,p]
  have j : ∀ z, z ∈ total I F ⊗ A → g z ∈ total I (fun i => F i ⊗ A) ∧ f (g z) = z := by
    intro _ k
    obtain ⟨_,_,p,q,rfl⟩ := prod_mem.mp k
    obtain ⟨_,_,a,b,rfl⟩ := (mem_total d).mp p
    simp [g,f,tag (A:=fun i => F i ⊗ A) u,product,a,b,q]
  exact ⟨embed (f:=f) (fun z => (z.left.pair z.right.left).pair z.right.right)
    (fun k => (i _ k).1)
    (fun a b t => (i _ a).2.symm.trans ((congrArg g t).trans (i _ b).2)),
    embed (f:=g) (fun z => z.left.left.pair (z.left.right.pair z.right))
    (fun k => (j _ k).1)
    (fun a b t => (j _ a).2.symm.trans ((congrArg f t).trans (j _ b).2))⟩

end
end Material.Cardinals
