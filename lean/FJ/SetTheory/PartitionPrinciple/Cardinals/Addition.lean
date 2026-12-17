import FJ.SetTheory.PartitionPrinciple.Cardinals.Arithmetic

/-! Disjoint unions. Construct one injection when its two parts use
disjoint images, or when its domain splits by a definable test. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V] [Base V]

open Classical
variable {A B C D X Y : V}

theorem inlLe (a b : V) : a ≼ a ⊕ₛ b :=
  embed (f:=pair nil) (fun x => (Expr.const nil).pair x)
    (fun h => mem_left.mpr h) (fun _ _ e => (pair_eq e).2)

theorem inrLe (a b : V) : b ≼ a ⊕ₛ b :=
  embed (f:=pair one) (fun x => (Expr.const one).pair x)
    (fun h => mem_right.mpr h) (fun _ _ e => (pair_eq e).2)

theorem splitLe {f g : V → V} (u : Fn f) (v : Fn g)
    (m : ∀ {x}, x ∈ A → f x ∈ C) (n : ∀ {x}, x ∈ B → g x ∈ C)
    (i : ∀ {x y}, x ∈ A → y ∈ A → f x = f y → x = y)
    (j : ∀ {x y}, x ∈ B → y ∈ B → g x = g y → x = y)
    (k : ∀ {x y}, x ∈ A → y ∈ B → f x ≠ g y) : A ⊕ₛ B ≼ C := by
  let w (z : V) := if left z = nil then f (right z) else g (right z)
  have dw : Fn w := fun z =>
    Expr.branch (p:=fun s => _ = nil) (z.left.eq (.const nil)) (u z.right) (v z.right)
  have hl (x : V) : w (pair nil x) = f x := by simp [w]
  have hr (x : V) : w (pair one x) = g x := by simp [w,Ne.symm diff]
  apply embed dw
  · intro _ h
    rcases mem_plus.mp h with ⟨_,a,rfl⟩|⟨_,b,rfl⟩
    · rw [hl]; exact m a
    rw [hr]; exact n b
  intro _ _ p q e
  rcases mem_plus.mp p with ⟨_,a,rfl⟩|⟨_,a,rfl⟩ <;>
    rcases mem_plus.mp q with ⟨_,b,rfl⟩|⟨_,b,rfl⟩ <;> simp only [hl,hr] at e
  · exact congrArg (pair nil) (i a b e)
  · exact (k a b e).elim
  · exact (k b a e.symm).elim
  exact congrArg (pair one) (j a b e)

theorem plusLe (h : A ≼ C) (k : B ≼ D) : A ⊕ₛ B ≼ C ⊕ₛ D := by
  obtain ⟨f,_,a⟩ := h
  obtain ⟨g,_,b⟩ := k
  exact splitLe (f:=fun x => pair nil (ev f x)) (g:=fun y => pair one (ev g y))
    (fun x => (Expr.const nil).pair ((Expr.const f).ev x))
    (fun x => (Expr.const one).pair ((Expr.const g).ev x))
    (fun u => mem_left.mpr (at_val a.toMaps u))
    (fun u => mem_right.mpr (at_val b.toMaps u))
    (fun u v e => cancel a u v (pair_eq e).2)
    (fun u v e => cancel b u v (pair_eq e).2)
    (fun _ _ e => diff (pair_eq e).1)

theorem Same.plus (h : A ≈ₛ C) (k : B ≈ₛ D) : A ⊕ₛ B ≈ₛ C ⊕ₛ D :=
  ⟨plusLe h.fwd k.fwd,plusLe h.bwd k.bwd⟩

theorem coverLe (d : ∀ z, z ∈ C → z ∈ A ∨ z ∈ B) : C ≼ A ⊕ₛ B := by
  let g (z : V) := pair (if z ∈ A then nil else one) z
  have e : Fn g := by
    intro Γ ρ f a
    exact (Expr.branch (p:=fun s => f s ∈ A) (a.mem (.const A))
      (.const nil) (.const one)).pair a
  apply embed e
  · intro z t
    by_cases h : z ∈ A
    · simp [g,h]
    simpa [g,h] using (d _ t).resolve_left h
  exact fun _ _ h => (pair_eq h).2

theorem disjointLe (a : sub A C) (b : sub B C) (d : ∀ z, z ∈ A → z ∉ B) :
    A ⊕ₛ B ≼ C :=
  splitLe (f:=id) (g:=id) (fun x => x) (fun x => x)
    (a _) (b _) (fun _ _ e => e) (fun _ _ e => e) (fun h k t => d _ h (Eq.subst (motive:=fun u => u ∈ B) t.symm k))

theorem plusComm (a b : V) : a ⊕ₛ b ≈ₛ b ⊕ₛ a := by
  have g (x y : V) : x ⊕ₛ y ≼ y ⊕ₛ x :=
    splitLe (f:=pair one) (g:=pair nil)
      (fun t => (Expr.const _).pair t) (fun t => (Expr.const _).pair t)
      (fun u => mem_right.mpr u) (fun u => mem_left.mpr u)
      (fun _ _ e => (pair_eq e).2) (fun _ _ e => (pair_eq e).2)
      (fun _ _ e => diff (pair_eq e.symm).1)
  exact ⟨g a b,g b a⟩

theorem plus_nil (a : V) : a ⊕ₛ nil ≈ₛ a := by
  refine ⟨?_,inlLe a nil⟩
  exact disjointLe (fun _ t => t) (fun _ t => (not_nil _ t).elim) (fun _ _ => not_nil _)

theorem double {x y : V} (s : x ∈ X) (t : y ∈ X) (n : x ≠ y) : A ⊕ₛ A ≼ X ⊗ A :=
  splitLe (f:=pair x) (g:=pair y) (fun z => (Expr.const x).pair z)
    (fun z => (Expr.const y).pair z)
    (fun a => product.mpr ⟨s,a⟩) (fun a => product.mpr ⟨t,a⟩)
    (fun _ _ e => (pair_eq e).2) (fun _ _ e => (pair_eq e).2)
    (fun _ _ e => n (pair_eq e).1)

theorem timesPlus (a b c : V) : (a ⊕ₛ b) ⊗ c ≈ₛ (a ⊗ c) ⊕ₛ (b ⊗ c) := by
  let f (z : V) := pair (left (left z)) (pair (right (left z)) (right z))
  let g (z : V) := pair (pair (left z) (left (right z))) (right (right z))
  have u : Fn f := fun z => z.left.left.pair (z.left.right.pair z.right)
  have v : Fn g := fun z => (z.left.pair z.right.left).pair z.right.right
  have i : ∀ z, z ∈ (a ⊕ₛ b) ⊗ c → f z ∈ (a ⊗ c) ⊕ₛ (b ⊗ c) ∧ g (f z) = z := by
    intro z k
    obtain ⟨_,_,p,q,rfl⟩ := prod_mem.mp k
    rcases mem_plus.mp p with ⟨_,w,rfl⟩|⟨_,w,rfl⟩ <;> simp [g,f,product,w,q]
  have j : ∀ z, z ∈ (a ⊗ c) ⊕ₛ (b ⊗ c) → g z ∈ (a ⊕ₛ b) ⊗ c ∧ f (g z) = z := by
    intro _ k
    rcases mem_plus.mp k with ⟨_,w,rfl⟩|⟨_,w,rfl⟩ <;>
      obtain ⟨_,_,p,q,rfl⟩ := prod_mem.mp w <;> simp [f,g,product,p,q]
  exact ⟨embed u (fun k => (i _ k).1)
    (fun a b t => (i _ a).2.symm.trans ((congrArg g t).trans (i _ b).2)),
    embed v (fun k => (j _ k).1)
    (fun a b t => (j _ a).2.symm.trans ((congrArg f t).trans (j _ b).2))⟩

end
end Material.Cardinals
