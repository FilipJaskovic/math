import FJ.SetTheory.PartitionPrinciple.Cardinals.Restrictions

/-! Regrouping tagged sums, distributing products and absorbing
finite multiples. The isomorphisms all live inside the set model. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V] [Base V]


open Classical
variable {A B C D X Y I : V} {F G : V → V}

theorem nil_plus (a : V) : nil ⊕ₛ a ≈ₛ a := (plusComm _ _).trans (plus_nil _)

theorem plusAssoc (a b c : V) : (a ⊕ₛ b) ⊕ₛ c ≈ₛ a ⊕ₛ b ⊕ₛ c := by
  let f (z : V) :=
    if left z = nil then
      if left (right z) = nil then right z else pair one (pair nil (right (right z)))
    else pair one z
  let g (z : V) :=
    if left z = nil then pair nil z else
      if left (right z) = nil then pair nil (pair one (right (right z))) else right z
  have u : Fn f := fun z =>
    Expr.branch (p:=fun s => _ = nil) (z.left.eq (.const nil))
      (Expr.branch (p:=fun s => _ = nil) (z.right.left.eq (.const nil))
        z.right ((Expr.const one).pair ((Expr.const nil).pair z.right.right)))
      ((Expr.const one).pair z)
  have v : Fn g := fun z =>
    Expr.branch (p:=fun s => _ = nil) (z.left.eq (.const nil))
      ((Expr.const nil).pair z)
      (Expr.branch (p:=fun s => _ = nil) (z.right.left.eq (.const nil))
        ((Expr.const nil).pair ((Expr.const one).pair z.right.right)) z.right)
  have m : ∀ z, z ∈ (a ⊕ₛ b) ⊕ₛ c → f z ∈ a ⊕ₛ b ⊕ₛ c ∧ g (f z) = z := by
    intro _ k
    rcases mem_plus.mp k with ⟨_,w,rfl⟩|⟨_,w,rfl⟩
    · rcases mem_plus.mp w with ⟨_,t,rfl⟩|⟨_,t,rfl⟩ <;> simp [f,g,Ne.symm diff,t]
    simp [f,g,Ne.symm diff,w]
  have n : ∀ z, z ∈ a ⊕ₛ b ⊕ₛ c → g z ∈ (a ⊕ₛ b) ⊕ₛ c ∧ f (g z) = z := by
    intro _ k
    rcases mem_plus.mp k with ⟨_,w,rfl⟩|⟨_,w,rfl⟩
    · simp [f,g,w]
    rcases mem_plus.mp w with ⟨_,t,rfl⟩|⟨_,t,rfl⟩ <;> simp [f,g,Ne.symm diff,t]
  exact ⟨embed u (fun k => (m _ k).1)
    (fun a b t => (m _ a).2.symm.trans ((congrArg g t).trans (m _ b).2)),
    embed v (fun k => (n _ k).1)
    (fun a b t => (n _ a).2.symm.trans ((congrArg f t).trans (n _ b).2))⟩

theorem permute (a b c : V) : a ⊕ₛ b ⊕ₛ c ≈ₛ b ⊕ₛ a ⊕ₛ c :=
  (plusAssoc _ _ _).symm.trans (((plusComm _ _).plus (.refl _)).trans (plusAssoc _ _ _))

theorem four (a b c d : V) : (a ⊕ₛ b) ⊕ₛ c ⊕ₛ d ≈ₛ (a ⊕ₛ c) ⊕ₛ b ⊕ₛ d :=
  (plusAssoc _ _ _).trans (((Same.refl _).plus (permute _ _ _)).trans (plusAssoc _ _ _).symm)

theorem plusTimes (a b c : V) : a ⊗ (b ⊕ₛ c) ≈ₛ (a ⊗ b) ⊕ₛ (a ⊗ c) :=
  (swap _ _).trans ((timesPlus _ _ _).trans ((swap _ _).plus (swap _ _)))

theorem cross (a b c : V) : a ⊗ b ⊗ c ≈ₛ b ⊗ a ⊗ c :=
  (assoc _ _ _).symm.trans (((swap _ _).prod (.refl _)).trans (assoc _ _ _))

def Doubles (X : V) := X ⊕ₛ X ≼ X

theorem Doubles.add (x : Doubles X) (a : A ≼ X) (b : B ≼ X) : A ⊕ₛ B ≼ X :=
  (plusLe a b).trans x

theorem Doubles.absorb (x : Doubles X) (a : A ≼ X) : X ⊕ₛ A ≈ₛ X :=
  ⟨x.add (le_refl _) a,inlLe _ _⟩

theorem Doubles.prod (x : Doubles X) (a : V) : Doubles (a ⊗ X) :=
  (plusTimes a X X).bwd.trans (prodLe (le_refl a) x)

theorem Doubles.plus (x : Doubles X) (y : Doubles Y) : Doubles (X ⊕ₛ Y) :=
  (four X Y X Y).fwd.trans (plusLe x y)

theorem Doubles.move (x : Doubles X) (h : X ≈ₛ Y) : Doubles Y :=
  (x.add h.bwd h.bwd).trans h.fwd

theorem totalPlus (d : Fn F) (e : Fn G) (I : V) :
    total I (fun i => F i ⊕ₛ G i) ≈ₛ total I F ⊕ₛ total I G := by
  let L i := F i ⊕ₛ G i
  have u : Fn L := fun i => (d i).plus (e i)
  let f (z : V) := pair (left (right z)) (pair (left z) (right (right z)))
  have v : Fn f := fun z => z.right.left.pair (z.left.pair z.right.right)
  have m : ∀ z, z ∈ total I L → f z ∈ total I F ⊕ₛ total I G ∧ f (f z) = z := by
    intro _ k
    obtain ⟨_,_,p,q,rfl⟩ := (mem_total u).mp k
    rcases mem_plus.mp q with ⟨_,w,rfl⟩|⟨_,w,rfl⟩ <;> simp [f,tag d,tag e,w,p]
  have n : ∀ z, z ∈ total I F ⊕ₛ total I G → f z ∈ total I L ∧ f (f z) = z := by
    intro _ k
    rcases mem_plus.mp k with ⟨_,w,rfl⟩|⟨_,w,rfl⟩
    · obtain ⟨_,_,p,q,rfl⟩ := (mem_total d).mp w
      simp [f,tag u,p,L,q]
    obtain ⟨_,_,p,q,rfl⟩ := (mem_total e).mp w
    simp [f,tag u,p,L,q]
  exact ⟨embed v (fun k => (m _ k).1)
    (fun a b t => (m _ a).2.symm.trans ((congrArg f t).trans (m _ b).2)),
    embed v (fun k => (n _ k).1)
    (fun a b t => (n _ a).2.symm.trans ((congrArg f t).trans (n _ b).2))⟩

theorem totalCut {p : V → Prop} (d : Pred p) (e : Fn F) (I : V) :
    total I (fun i => if p i then F i else nil) = total (cut I p) F := by
  let G i := if p i then F i else nil
  have g : Fn G := by
    intro Γ ρ x i
    exact Expr.branch (p:=fun s => p (x s)) (d i) (e i) (.const _)
  apply Sets.ext
  intro z
  rw [mem_total g,mem_total e]
  constructor
  · rintro ⟨i,x,u,v,a⟩
    by_cases k : p i
    · exact ⟨_,_,(mem_cut d).mpr ⟨u,k⟩,by simpa [G,k] using v,a⟩
    simp [G,k] at v
  rintro ⟨i,x,u,v,a⟩
  obtain ⟨h,k⟩ := (mem_cut d).mp u
  exact ⟨_,_,h,by simpa [G,k] using v,a⟩

end
end Material.Cardinals
