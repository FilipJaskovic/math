import FJ.SetTheory.PartitionPrinciple.Cardinals.Comprehension

/-! Internal graph calculus. We pass between definable functions and
graphs belonging to the model. All cardinal comparisons use Material.embeds. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V] {A B C r x y : V}
variable {Γ : Type u} {ρ : Vars V Γ} {a b c : Γ → V}

scoped infix:50 " ≼ " => Material.embeds
scoped infixr:70 " ⊗ " => Material.Sets.prod
scoped infixr:65 " ⊕ₛ " => Material.Cardinals.plus

structure Same (a b : V) : Prop where
  fwd : a ≼ b
  bwd : b ≼ a
scoped infix:50 " ≈ₛ " => Material.Cardinals.Same

theorem le_refl (A : V) : A ≼ A := by
  obtain ⟨f,l,t⟩ := graph A A (p:=fun x y => x ∈ A ∧ x = y)
    (fun x y => .and (.mem x (.param _)) (.eq x y)) (fun _ _ h => ⟨h.1,h.2 ▸ h.1⟩)
  exact ⟨f,l,⟨⟨fun x => ⟨fun m => ⟨x,(t ..).mpr ⟨m,rfl⟩⟩,
    fun ⟨_,u⟩ => ((t ..).mp u).1⟩,fun _ _ u => (product.mp (l _ u)).2,
    fun _ _ _ u v => ((t ..).mp u).2.symm.trans ((t ..).mp v).2⟩,
    fun _ _ _ u v => ((t ..).mp u).2.trans ((t ..).mp v).2.symm⟩⟩

theorem _root_.Material.embeds.trans {V : Type u} [Language V] [Sets V] {A B C : V}
    (a : embeds A B) (b : embeds B C) : embeds A C := by
  obtain ⟨_,_,i⟩ := a
  obtain ⟨_,_,j⟩ := b
  exact i.compose j (fun _ h => h) (fun _ h => h)

theorem Same.refl (A : V) : A ≈ₛ A := ⟨le_refl A,le_refl A⟩
theorem Same.symm (d : A ≈ₛ B) : B ≈ₛ A := ⟨d.bwd,d.fwd⟩
theorem Same.trans (d : A ≈ₛ B) (e : B ≈ₛ C) : A ≈ₛ C :=
  ⟨d.fwd.trans e.fwd,e.bwd.trans d.bwd⟩
theorem Same.bij (d : A ≈ₛ B) : bijects A B :=
  cantorBernstein (fun _ _ => Classical.em _) d.fwd d.bwd

theorem ofBij (d : bijects A B) : A ≈ₛ B := by
  obtain ⟨r,h,i,u⟩ := d
  obtain ⟨g,l,t⟩ := graph B A (p:=fun b a => edge r a b)
    (fun x y => .edge (.param r) y x) (fun _ _ h => ⟨i.dst h,i.src h⟩)
  exact ⟨⟨_,h,i⟩,g,l,⟨⟨fun y => ⟨fun m => (u _ m).imp (fun _ e => (t ..).mpr e),
    fun ⟨_,e⟩ => i.dst ((t ..).mp e)⟩,fun _ _ e => i.src ((t ..).mp e),
    fun _ _ _ e f => i.inj ((t ..).mp e) ((t ..).mp f)⟩,
    fun _ _ _ e f => i.val ((t ..).mp e) ((t ..).mp f)⟩⟩

omit [Sets V] in
theorem Expr.injects (u : Expr ρ a) (v : Expr ρ b) (w : Expr ρ c) :
    Formula ρ (fun s => Injection (el (a s)) (el (b s)) (c s)) := by
  let t (s : Γ) :=
    (∀ k, k ∈ a s ↔ ∃ l, Material.edge (c s) k l) ∧
    (∀ k l, Material.edge (c s) k l → l ∈ b s) ∧ single (c s) ∧ distinct (c s)
  have one : Formula ρ (fun s => single (c s)) :=
    .all (.all (.all (.imp (w.prev.prev.prev.edge last.prev.prev last.prev)
      (.imp (w.prev.prev.prev.edge last.prev.prev last) (last.prev.eq last)))))
  have two : Formula ρ (fun s => distinct (c s)) :=
    .all (.all (.all (.imp (w.prev.prev.prev.edge last.prev.prev last)
      (.imp (w.prev.prev.prev.edge last.prev last) (last.prev.prev.eq last.prev)))))
  have d : Formula ρ t :=
    .and (.all (.iff (last.mem u.prev) (.ex (w.prev.prev.edge last.prev last))))
      (.and (.all (.all (.imp (w.prev.prev.edge last.prev last) (last.mem v.prev.prev))))
        (.and one two))
  exact d.change fun _ => ⟨fun ⟨a,b,c,d⟩ => ⟨⟨a,b,c⟩,d⟩,
    fun h => ⟨h.defined,h.within,h.unique,h.separates⟩⟩

theorem Expr.le (u : Expr ρ a) (v : Expr ρ b) :
    Formula ρ (fun s => a s ≼ b s) :=
  .ex (.and (last.sub (u.prev.prod v.prev)) (u.prev.injects v.prev last))

theorem Expr.same (u : Expr ρ a) (v : Expr ρ b) :
    Formula ρ (fun s => a s ≈ₛ b s) :=
  (Formula.and (u.le v) (v.le u)).change fun _ =>
    ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.fwd,h.bwd⟩⟩

theorem Expr.bij (u : Expr ρ a) (v : Expr ρ b) :
    Formula ρ (fun s => bijects (a s) (b s)) :=
  (u.same v).change fun _ => ⟨Same.bij,ofBij⟩

theorem into {f : V → V} (d : Fn f) (m : ∀ {x}, x ∈ A → f x ∈ B) :
    ∃ g, sub g (A ⊗ B) ∧ Maps (el A) (el B) g ∧ ∀ x y, edge g x y ↔ x ∈ A ∧ y = f x := by
  obtain ⟨g,k,h⟩ := graph A B (p:=fun x y => x ∈ A ∧ y = f x)
    (isDefined₂ (p:=fun x y => x ∈ A ∧ y = f x) (fun a b => .and (a.mem (.const _)) (b.eq (d a))))
    (fun _ _ ⟨a,b⟩ => ⟨a,b.symm ▸ m a⟩)
  exact ⟨g,k,⟨fun x => ⟨fun u => ⟨_,(h ..).mpr ⟨u,rfl⟩⟩,fun ⟨_,u⟩ => ((h ..).mp u).1⟩,
    fun _ _ u => (product.mp (k _ u)).2,
    fun _ _ _ u v => ((h ..).mp u).2.trans ((h ..).mp v).2.symm⟩,h⟩

theorem embed {f : V → V} (d : Fn f) (m : ∀ {x}, x ∈ A → f x ∈ B)
    (inj : ∀ {x y}, x ∈ A → y ∈ A → f x = f y → x = y) : A ≼ B := by
  obtain ⟨g,k,l,h⟩ := into d m
  exact ⟨g,k,⟨l,fun _ _ _ u v => inj (l.src u) (l.src v)
    (((h ..).mp u).2.symm.trans ((h ..).mp v).2)⟩⟩

theorem sub_le (h : sub A B) : A ≼ B :=
  embed (f:=id) (fun x => x) (h _) fun _ _ e => e

theorem onto {f : V → V} (d : Fn f) (m : ∀ {x}, x ∈ A → f x ∈ B)
    (u : ∀ {y}, y ∈ B → ∃ x, x ∈ A ∧ f x = y) : surjects A B := by
  obtain ⟨g,k,l,h⟩ := into d m
  refine ⟨g,k,l,fun y p => ?_⟩
  obtain ⟨x,v,rfl⟩ := u p
  exact ⟨x,(h ..).mpr ⟨v,rfl⟩⟩

variable [Base V]
omit [Sets V] in
theorem app {p q : V → Prop} (m : Maps p q r) (a : p x) : edge r x (ev r x) := by
  obtain ⟨_,u⟩ := m.apply a
  rw [value m.unique u]
  exact u

omit [Sets V] in
theorem at_val {p q : V → Prop} (m : Maps p q r) (a : p x) : q (ev r x) := m.dst (app m a)

omit [Sets V] in
theorem cancel {p q : V → Prop} (m : Injection p q r)
    (a : p x) (b : p y) (u : ev r x = ev r y) : x = y :=
  m.inj (app m.toMaps a) (u.symm ▸ app m.toMaps b)

end
end Material.Cardinals
