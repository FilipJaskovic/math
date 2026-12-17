import FJ.SetTheory.PartitionPrinciple.Cardinals.Addition

/-! Wellorderability and choice. The order is a graph and tests
least elements on internal subsets only. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] {A B I J X l m : V}
variable {Γ : Type u} {ρ : Vars V Γ} {a b : Γ → V}


def WO (x : V) := ∃ r, OrderOn x r
def Inh (x : V) := ∃ z, z ∈ x

theorem Expr.inh (x : Expr ρ a) : Formula ρ (fun s => Inh (a s)) :=
  .ex (last.mem x.prev)

theorem Expr.order (x : Expr ρ a) (r : Expr ρ b) :
    Formula ρ (fun s => OrderOn (a s) (b s)) := by
  let p (s : Γ) :=
    (∀ i j, i ∈ a s → j ∈ a s → Material.edge (b s) i j → Material.edge (b s) j i → i = j) ∧
    ∀ U, Material.sub U (a s) → Inh U → ∃ i, i ∈ U ∧ ∀ j, j ∈ U → Material.edge (b s) i j
  have h : Formula ρ p :=
    .and (.all (.all (.imp (last.prev.mem x.prev.prev) (.imp (last.mem x.prev.prev)
      (.imp (r.prev.prev.edge last.prev last) (.imp
        (r.prev.prev.edge last last.prev) (last.prev.eq last)))))))
      (.all (.imp (last.sub x.prev) (.imp last.inh
        (.ex (.and (last.mem last.prev) (.all (.imp (last.mem last.prev.prev)
          (r.prev.prev.prev.edge last.prev last))))))))
  exact h.change fun _ => ⟨fun k => ⟨k.1,k.2⟩,fun k => ⟨k.antisymm,k.least⟩⟩

theorem Expr.wo (x : Expr ρ a) : Formula ρ (fun s => WO (a s)) := .ex (x.prev.order last)

theorem WO.subset (h : WO B) (k : sub A B) : WO A := by
  obtain ⟨l,o⟩ := h
  exact ⟨l,fun _ _ x y => o.antisymm _ _ (k _ x) (k _ y),
    fun D v => o.least D (fun _ t => k _ (v _ t))⟩

variable [Sets V]
theorem WO.compare (h : WO A) (k : WO B) : A ≼ B ∨ B ≼ A := by
  obtain ⟨_,a⟩ := h
  obtain ⟨_,b⟩ := k
  exact a.compare b

variable [Base V]
omit [Sets V] in
theorem wo_nil : WO (nil : V) :=
  ⟨nil,fun _ _ h => (not_nil _ h).elim,
    fun _ k ⟨x,h⟩ => (not_nil x (k _ h)).elim⟩

omit [Sets V] in
theorem wo_one : WO (one : V) :=
  ⟨two (pair (nil : V) nil) (pair nil nil),
    fun _ _ x y _ _ => (mem_one.mp x).trans (mem_one.mp y).symm,
    fun _ k ⟨x,h⟩ => ⟨x,h,fun _ t => mem_two.mpr
      (.inl (by rw [mem_one.mp (k _ h),mem_one.mp (k _ t)]))⟩⟩

omit [Sets V] in
theorem wo_two (x y : V) : WO (two x y) := by
  let r := join (two (pair x x) (pair y y)) (two (pair x y) (pair x y))
  have intro₁ (t : V) (h : t ∈ two x y) : edge r x t := by
    rcases mem_two.mp h with rfl|rfl <;> simp [edge,r]
  refine ⟨r,?_,?_⟩
  · intro a b _ _ u v
    simp only [edge,r,mem_join,mem_two,or_self] at u v
    rcases u with (u|u)|u
    · exact (pair_eq u).1.trans (pair_eq u).2.symm
    · exact (pair_eq u).1.trans (pair_eq u).2.symm
    rcases v with (v|v)|v
    · exact (pair_eq v).2.trans (pair_eq v).1.symm
    · exact (pair_eq v).2.trans (pair_eq v).1.symm
    exact (pair_eq u).1.trans (pair_eq v).1.symm
  intro U k t
  by_cases h : x ∈ U
  · exact ⟨x,h,fun _ b => intro₁ _ (k _ b)⟩
  have f (a : V) (m : a ∈ U) : a = y :=
    (mem_two.mp (k _ m)).resolve_left (fun e => h (e ▸ m))
  obtain ⟨a,u⟩ := t
  exact ⟨a,u,fun z m => by rw [f a u,f z m]; simp [edge,r]⟩

theorem WO.down (o : WO B) (u : A ≼ B) : WO A := by
  obtain ⟨k,d⟩ := o
  obtain ⟨f,_,i⟩ := u
  have e : Fn (ev f) := fun x => (Expr.const _).ev x
  obtain ⟨r,_,h⟩ := formTable A A (p:=fun x y => edge k (ev f x) (ev f y))
    (isDefined₂ (p:=fun x y => edge k (ev f x) (ev f y))
      (fun x y => (Expr.const _).edge (e x) (e y)))
  refine ⟨r,fun _ _ x y a b => cancel i x y
    (d.antisymm _ _ (at_val i.toMaps x) (at_val i.toMaps y)
      ((h ..).mp a).2.2 ((h ..).mp b).2.2),?_⟩
  rintro U s ⟨x,m⟩
  have t : sub (image U (ev f)) B := by
    intro _ v
    obtain ⟨_,w,rfl⟩ := (mem_image e).mp v
    exact at_val i.toMaps (s _ w)
  obtain ⟨_,v,b⟩ := d.least _ t ⟨_,(mem_image e).mpr ⟨x,m,rfl⟩⟩
  obtain ⟨_,w,rfl⟩ := (mem_image e).mp v
  exact ⟨_,w,fun z a => (h ..).mpr ⟨s _ w,s _ a,b _ ((mem_image e).mpr ⟨z,a,rfl⟩)⟩⟩

omit [Sets V] in
theorem WO.choose (h : WO I) (ac : ChoiceWO V) {p : V → V → Prop}
    (d : Pred₂ p) (s : ∀ x, x ∈ I → ∃ y, p x y) :
    ∃ r : V, ∀ x, x ∈ I → p x (ev r x) := by
  obtain ⟨l,o⟩ := h
  obtain ⟨b,k⟩ := Base.zf.collection (p:=p) (d (Expr.term Term.start).prev .last) I
  obtain ⟨r,u,v⟩ := ac I l o b p (isDefined₂ d) (fun _ i => k _ i (s _ i))
  exact ⟨r,fun _ i => v _ _ (app u i)⟩

theorem wellorderTotal {F : V → V} (d : Fn F) (o : OrderOn I l)
    (k : ∀ i, i ∈ I → OrderOn (F i) (ev m i)) : WO (total I F) := by
  let r x y := edge l (left x) (left y) ∧
    (left x = left y → edge (ev m (left x)) (right x) (right y))
  have dr : Pred₂ r := fun x y => .and ((Expr.const l).edge x.left y.left)
    (.imp (x.left.eq y.left) (((Expr.const m).ev x.left).edge x.right y.right))
  obtain ⟨a,_,t⟩ := formTable (total I F) (total I F) (isDefined₂ dr)
  refine ⟨a,?_,?_⟩
  · intro x y g h u v
    have i := ((t ..).mp u).2.2
    have j := ((t ..).mp v).2.2
    obtain ⟨x₁,x₂,b,c,rfl⟩ := (mem_total d).mp g
    obtain ⟨y₁,y₂,e,f,rfl⟩ := (mem_total d).mp h
    simp only [r,left_pair,right_pair] at i j
    cases o.antisymm _ _ b e i.1 j.1
    exact congrArg _ ((k _ b).antisymm _ _ c f (i.2 rfl) (j.2 rfl))
  rintro U h ⟨x,b⟩
  have e : Fn (left (V:=V)) := fun x => x.left
  have s : sub (image U left) I := by
    intro _ u
    obtain ⟨z,w,rfl⟩ := (mem_image e).mp u
    obtain ⟨_,_,a,_,rfl⟩ := (mem_total d).mp (h z w)
    rwa [left_pair]
  obtain ⟨i,w,f⟩ := o.least _ s ⟨_,(mem_image e).mpr ⟨_,b,rfl⟩⟩
  have g := s _ w
  obtain ⟨z,q,rfl⟩ := (mem_image e).mp w
  obtain ⟨i,y,p,j,rfl⟩ := (mem_total d).mp (h z q)
  simp only [left_pair] at f g
  obtain ⟨v,_,r₀,c⟩ := (k _ g).find (p:=fun v => pair i v ∈ U)
    (fun v => .mem (.pair (.param _) v) (.param _)) ⟨y,j,q⟩
  refine ⟨_,r₀,fun z u => (t ..).mpr ⟨h _ r₀,h _ u,?_⟩⟩
  obtain ⟨a,b,_,e',rfl⟩ := (mem_total d).mp (h z u)
  simp only [r,left_pair,right_pair]
  exact ⟨f _ ((mem_image e).mpr ⟨_,u,(left_pair _ _).symm⟩), by
    intro eq; cases eq; exact c _ e' u⟩

theorem WO.total {F : V → V} (h : WO I) (ac : ChoiceWO V)
    (d : Fn F) (k : ∀ i, i ∈ I → WO (F i)) : WO (Cardinals.total I F) := by
  obtain ⟨m,t⟩ := h.choose ac (p:=fun i r => OrderOn (F i) r)
    (fun i r => (d i).order r) k
  obtain ⟨_,o⟩ := h
  exact wellorderTotal d o t

theorem const_total (a b : V) : total a (fun _ => b) = a ⊗ b :=
  Sets.ext fun _ => (mem_total (A:=fun _ => b) (fun _ => .const b)).trans prod_mem.symm

theorem WO.prod (h : WO A) (k : WO B) : WO (A ⊗ B) := by
  obtain ⟨l,o⟩ := h
  obtain ⟨m,q⟩ := k
  obtain ⟨r,_,s,t⟩ := into (A:=A) (B:=two m m) (f:=fun _ => m) (fun _ => .const m)
    (fun _ => mem_two.mpr (.inl rfl))
  rw [← const_total]
  refine wellorderTotal (fun _ => .const B) o (m:=r) ?_
  intro i u
  rw [value s.unique ((t ..).mpr ⟨u,rfl⟩)]
  exact q

theorem WO.plus (h : WO A) (k : WO B) : WO (A ⊕ₛ B) := by
  obtain ⟨a,g⟩ := h
  obtain ⟨b,j⟩ := k
  classical
  let F := fun i : V => if i = nil then A else B
  let G := fun i : V => if i = nil then a else b
  have d : Fn F := by
    intro Γ ρ x u
    exact Expr.branch (p:=fun s => x s = nil) (u.eq (.const nil)) (.const _) (.const _)
  have e : Fn G := by
    intro Γ ρ x u
    exact Expr.branch (p:=fun s => x s = nil) (u.eq (.const nil)) (.const _) (.const _)
  have l : sub (A ⊕ₛ B) (Cardinals.total (two nil one) F) := by
    intro z u
    rcases mem_plus.mp u with ⟨_,v,rfl⟩|⟨_,v,rfl⟩ <;>
      simp [tag d,F,v,Ne.symm diff]
  obtain ⟨_,o⟩ := wo_two (nil : V) one
  obtain ⟨r,_,s,t⟩ := into (A:=two nil one) (B:=two a b) e
    (fun _ => by simp only [G,mem_two]; split <;> simp)
  refine (wellorderTotal d o (m:=r) ?_).subset l
  intro i u
  rw [value s.unique ((t ..).mpr ⟨u,rfl⟩)]
  by_cases c : i = nil
  · simpa [F,G,c] using g
  simpa [F,G,c] using j

end
end Material.Cardinals
