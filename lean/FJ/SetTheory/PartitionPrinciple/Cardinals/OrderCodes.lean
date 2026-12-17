import FJ.SetTheory.PartitionPrinciple.Cardinals.Recursion

/-! Coding a wellorder on a different carrier. A common code for
two distinct strict segments would induce a descent at a least
position. Only the internal least-element property is used. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V] [Base V]


variable {I D E A X Y l f g i j x y : V}
variable {Γ : Type u} {ρ : Vars V Γ} {u v w : Γ → V}

def orderCode (D l f : V) :=
  image (cut (D ⊗ D) (fun z => edge l (left z) (right z)))
    (fun z => pair (ev f (left z)) (ev f (right z)))

theorem Expr.orderCode (a : Expr ρ u) (b : Expr ρ v) (c : Expr ρ w) :
    Expr ρ (fun s => Cardinals.orderCode (u s) (v s) (w s)) :=
  ((a.prod a).cut (p:=fun s z => Material.edge (v s) (Cardinals.left z) (Cardinals.right z))
    (b.prev.edge last.left last.right)).image
      (f:=fun s z => Language.pair (Cardinals.ev (w s) (Cardinals.left z))
        (Cardinals.ev (w s) (Cardinals.right z)))
      ((c.prev.ev last.left).pair (c.prev.ev last.right))

theorem mem_code {z : V} : z ∈ orderCode D l f ↔
    ∃ x y, x ∈ D ∧ y ∈ D ∧ edge l x y ∧ z = pair (ev f x) (ev f y) := by
  let P z := edge l (left z) (right z)
  let F z := pair (ev f (left z)) (ev f (right z))
  have p : Pred P := fun z => (Expr.const l).edge z.left z.right
  have h : Fn F := fun z => (fnEv f z.left).pair (fnEv f z.right)
  rw [orderCode,mem_image h]
  constructor
  · rintro ⟨_,m,rfl⟩
    obtain ⟨n,a⟩ := (mem_cut p).mp m
    obtain ⟨x,y,u,v,rfl⟩ := prod_mem.mp n
    exact ⟨x,y,u,v,by simpa [P] using a,by simp [F]⟩
  rintro ⟨x,y,u,v,k,rfl⟩
  exact ⟨_,(mem_cut p).mpr ⟨product.mpr ⟨u,v⟩,by simpa [P] using k⟩,by simp [F]⟩

theorem codeBound (m : Injection (el D) (el X) f) (l : V) :
    orderCode D l f ∈ power (X ⊗ X) := by
  apply power_mem.mpr
  intro _ k
  obtain ⟨_,_,u,v,_,rfl⟩ := mem_code.mp k
  exact product.mpr ⟨at_val m.toMaps u,at_val m.toMaps v⟩

theorem readOrder (m : Injection (el D) (el X) f) (u : x ∈ D) (v : y ∈ D) :
    edge (orderCode D l f) (ev f x) (ev f y) ↔ edge l x y := by
  constructor
  · intro h
    obtain ⟨_,_,a,b,k,e⟩ := mem_code.mp h
    rwa [cancel m u a (pair_eq e).1,cancel m v b (pair_eq e).2]
  exact fun k => mem_code.mpr ⟨x,y,u,v,k,rfl⟩

omit [Sets V] in
theorem earlierEither (o : OrderOn I l) (a : i ∈ I) (b : j ∈ I) (n : i ≠ j) :
    i ∈ seg I l j ∨ j ∈ seg I l i := by
  by_cases c : edge l j i
  · exact .inr (mem_seg.mpr ⟨b,fun w => n (o.antisymm _ _ a b w c)⟩)
  exact .inl (mem_seg.mpr ⟨a,c⟩)

theorem noDescent (o : OrderOn I l) (b : j ∈ I) (u : i ∈ seg I l j)
    (m : Injection (el (seg I l i)) (el X) f)
    (n : Injection (el (seg I l j)) (el Y) g) :
    orderCode (seg I l i) l f ≠ orderCode (seg I l j) l g := by
  intro e
  let P x := ∃ y, y ∈ seg I l i ∧ ev f y = ev g x ∧ ¬edge l x y
  have d : Defined P := fun x => .ex (.and (.mem .last (.param _))
    (.and ((fnEv f .last).eq (fnEv g (.term x.prev)))
      (.neg (.edge (.param _) x.prev .last))))
  have matchAt (v : V) (h : v ∈ seg I l j) :
      ∃ z, z ∈ seg I l i ∧ ev f z = ev g v := by
    have k := (readOrder (l:=l) n h h).mpr (orderRefl o (mem_seg.mp h).1)
    rw [← e] at k
    obtain ⟨_,_,a,_,_,r⟩ := mem_code.mp k
    exact ⟨_,a,(pair_eq r).1.symm⟩
  obtain ⟨z,k,t⟩ := matchAt _ u
  have q : OrderOn (seg I l j) l := orderSub o fun _ a => (mem_seg.mp a).1
  obtain ⟨x,h,⟨y,a,r,v⟩,s⟩ := q.find d ⟨i,u,z,k,t,(mem_seg.mp k).2⟩
  have yj := earlier o b u _ a
  obtain ⟨w,w₁,w₂⟩ := matchAt y yj
  have l' : ¬edge l y w := by
    intro j'
    have z := (readOrder m a w₁).mpr j'
    rw [e,r,w₂] at z
    exact v ((readOrder n h yj).mp z)
  exact v (s y yj ⟨w,w₁,w₂,l'⟩)

end
end Material.Cardinals
