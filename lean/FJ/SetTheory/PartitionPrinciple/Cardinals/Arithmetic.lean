import FJ.SetTheory.PartitionPrinciple.Cardinals.Maps

/-! Finite cardinal arithmetic with internal injections. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V] [Base V]
variable {A B C D X Y : V}
open Classical

theorem zero_le (a : V) : (nil : V) ≼ a := sub_le fun _ h => (not_nil _ h).elim
theorem le_empty (h : A ≼ (nil : V)) : A = nil := by
  obtain ⟨_,_,f⟩ := h
  exact Sets.ext fun x => ⟨fun k => False.elim (not_nil _ (at_val f.toMaps k)),
    fun k => (not_nil _ k).elim⟩

theorem one_le {x : V} (h : x ∈ A) : (one : V) ≼ A :=
  embed (f:=fun _ => x) (fun _ => .const _) (fun _ => h)
    fun m k _ => (mem_one.mp m).trans (mem_one.mp k).symm

omit [Base V] [Sets V] in
theorem pair_congr {x y z w : V} (p : x = y) (q : z = w) : pair x z = pair y w := by rw [p,q]

theorem prodLe (h : A ≼ C) (k : B ≼ D) : A ⊗ B ≼ C ⊗ D := by
  obtain ⟨f,_,a⟩ := h
  obtain ⟨g,_,b⟩ := k
  apply embed (f:=fun z => pair (ev f (left z)) (ev g (right z)))
    (fun z => ((Expr.const f).ev z.left).pair ((Expr.const g).ev z.right))
  · intro z t
    obtain ⟨x,y,m,n,rfl⟩ := prod_mem.mp t
    simp only [left_pair,right_pair]
    exact product.mpr ⟨at_val a.toMaps m,at_val b.toMaps n⟩
  intro _ _ i j e
  obtain ⟨x,y,m,n,rfl⟩ := prod_mem.mp i
  obtain ⟨v,w,p,q,rfl⟩ := prod_mem.mp j
  simp only [left_pair,right_pair] at e
  exact pair_congr (cancel a m p (pair_eq e).1) (cancel b n q (pair_eq e).2)

theorem Same.prod (h : A ≈ₛ C) (k : B ≈ₛ D) : A ⊗ B ≈ₛ C ⊗ D :=
  ⟨prodLe h.fwd k.fwd,prodLe h.bwd k.bwd⟩

omit [Base V] in
theorem coord₁ {b : V} (k : b ∈ B) : A ≼ A ⊗ B :=
  embed (f:=fun x => pair x b) (fun x => x.pair (.const _))
    (fun a => product.mpr ⟨a,k⟩) (fun _ _ t => (pair_eq t).1)
omit [Base V] in
theorem coord₂ {a : V} (k : a ∈ A) : B ≼ A ⊗ B :=
  embed (f:=fun y => pair a y) (fun y => (Expr.const a).pair y)
    (fun b => product.mpr ⟨k,b⟩) (fun _ _ t => (pair_eq t).2)

theorem swapLe (a b : V) : a ⊗ b ≼ b ⊗ a := by
  apply embed (f:=fun z => pair (right z) (left z)) (fun z => z.right.pair z.left)
  · intro _ k
    obtain ⟨_,_,x,y,rfl⟩ := prod_mem.mp k
    simpa only [right_pair,left_pair,product] using And.intro y x
  intro _ _ v w t
  obtain ⟨_,_,_,_,rfl⟩ := prod_mem.mp v
  obtain ⟨_,_,_,_,rfl⟩ := prod_mem.mp w
  simp only [right_pair,left_pair] at t
  exact pair_congr (pair_eq t).2 (pair_eq t).1

theorem swap (a b : V) : a ⊗ b ≈ₛ b ⊗ a := ⟨swapLe a b,swapLe b a⟩

theorem one_prod (a : V) : (one : V) ⊗ a ≈ₛ a := by
  refine ⟨?_,coord₂ (mem_one.mpr rfl)⟩
  apply embed (f:=right) (fun z => z.right)
  · intro _ u
    obtain ⟨_,_,_,t,rfl⟩ := prod_mem.mp u
    rw [right_pair]
    exact t
  intro _ _ u v h
  obtain ⟨_,_,m,_,rfl⟩ := prod_mem.mp u
  obtain ⟨_,_,n,_,rfl⟩ := prod_mem.mp v
  rw [right_pair,right_pair] at h
  exact pair_congr ((mem_one.mp m).trans (mem_one.mp n).symm) h

theorem nil_prod (a : V) : (nil : V) ⊗ a = nil := by
  apply Sets.ext
  intro z
  simp [prod_mem]

theorem assoc (a b c : V) : (a ⊗ b) ⊗ c ≈ₛ a ⊗ b ⊗ c := by
  constructor
  · apply embed (f:=fun z => pair (left (left z)) (pair (right (left z)) (right z)))
      (fun z => z.left.left.pair (z.left.right.pair z.right))
    · intro _ s
      obtain ⟨_,_,p,q,rfl⟩ := prod_mem.mp s
      obtain ⟨_,_,i,j,rfl⟩ := prod_mem.mp p
      simp [product,i,j,q]
    intro _ _ s t h
    obtain ⟨_,_,p,_,rfl⟩ := prod_mem.mp s
    obtain ⟨_,_,i,_,rfl⟩ := prod_mem.mp t
    obtain ⟨_,_,_,_,rfl⟩ := prod_mem.mp p
    obtain ⟨_,_,_,_,rfl⟩ := prod_mem.mp i
    simp only [left_pair,right_pair] at h
    exact pair_congr (pair_congr (pair_eq h).1 (pair_eq (pair_eq h).2).1)
      (pair_eq (pair_eq h).2).2
  apply embed (f:=fun z => pair (pair (left z) (left (right z))) (right (right z)))
    (fun z => (z.left.pair z.right.left).pair z.right.right)
  · intro _ s
    obtain ⟨_,_,p,q,rfl⟩ := prod_mem.mp s
    obtain ⟨_,_,i,j,rfl⟩ := prod_mem.mp q
    simp [product,i,j,p]
  intro _ _ s t h
  obtain ⟨_,_,_,p,rfl⟩ := prod_mem.mp s
  obtain ⟨_,_,_,i,rfl⟩ := prod_mem.mp t
  obtain ⟨_,_,_,_,rfl⟩ := prod_mem.mp p
  obtain ⟨_,_,_,_,rfl⟩ := prod_mem.mp i
  simp only [left_pair,right_pair] at h
  exact pair_congr (pair_eq (pair_eq h).1).1 (pair_congr
    (pair_eq (pair_eq h).1).2 (pair_eq h).2)

end
end Material.Cardinals
