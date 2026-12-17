import FJ.SetTheory.PartitionPrinciple.Cardinals.Operations

/-! Separation, functional replacement and tagged sums of definable families. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Base V]
variable {Γ : Type u} {ρ : Vars V Γ} {x y : Γ → V}

def collect (p : V → Prop) : V := pick (fun a => ∀ z, z ∈ a ↔ p z)

theorem collected {p : V → Prop} (h : ∃ a : V, ∀ z, z ∈ a ↔ p z) (z : V) :
    z ∈ collect p ↔ p z := by
  obtain ⟨a,e⟩ := h
  have k : collect p = a := pick_unique (p:=fun b => ∀ t, t ∈ b ↔ p t) e
    (fun _ u => Base.zf.ext fun t => (u t).trans (e t).symm)
  exact k.symm ▸ e z

theorem Expr.collect {p : Γ → V → Prop}
    (d : Formula (bind ρ) (fun s => p s.1 s.2)) :
    Expr ρ (fun s => Cardinals.collect (p s)) := by
  have b := shiftFormula d (shiftBind (σ:=bind ρ) (f:=Prod.fst)
    (fun g h => .inr ⟨g,h,rfl⟩))
  exact Expr.pick (p:=fun s a => ∀ z, z ∈ a ↔ p s z)
    (.all (.iff (last.mem last.prev) b))
    (fun _ _ _ g h => Base.zf.ext fun t => (g t).trans (h t).symm)

def cut (a : V) (p : V → Prop) := collect fun z => z ∈ a ∧ p z
theorem mem_cut {p : V → Prop} (h : Pred p) {a z : V} :
    z ∈ cut a p ↔ z ∈ a ∧ p z :=
  collected (Base.zf.separation (h (.term Term.start)) a) z

theorem Expr.cut {p : Γ → V → Prop} (a : Expr ρ x)
    (h : Formula (bind ρ) (fun s => p s.1 s.2)) :
    Expr ρ (fun s => Cardinals.cut (x s) (p s)) :=
  Expr.collect (p:=fun s t => t ∈ x s ∧ p s t) (.and (last.mem a.prev) h)

def image (a : V) (f : V → V) := collect fun z => ∃ x, x ∈ a ∧ z = f x

theorem mem_image {f : V → V} (h : Fn f) {a z : V} :
    z ∈ image a f ↔ ∃ x, x ∈ a ∧ z = f x := by
  apply collected
  exact Base.zf.replacement (p:=fun x y => y = f x) (h (.term Term.start)).graph
    a (fun _ _ _ _ g k => g.trans k.symm)

theorem Expr.image {f : Γ → V → V} (a : Expr ρ x)
    (d : Expr (bind ρ) (fun s => f s.1 s.2)) :
    Expr ρ (fun s => Cardinals.image (x s) (f s)) := by
  apply Expr.collect (p:=fun s t => ∃ w, w ∈ x s ∧ t = f s w)
  have b := shiftFormula d.graph (shiftBind (shiftBind (σ:=bind ρ) (f:=Prod.fst)
    (fun g h => .inr ⟨g,h,rfl⟩)))
  have v : Expr (bind (bind ρ)) (fun s => f s.1.1 s.2) := ⟨b⟩
  exact .ex (.and (last.mem a.prev.prev) (last.prev.eq v))

omit [Base V] in
theorem Expr.branch {p : Γ → Prop} [DecidablePred p] (d : Formula ρ p)
    (a : Expr ρ x) (b : Expr ρ y) :
    Expr ρ (fun s => if p s then x s else y s) := by
  constructor
  apply Formula.change (p:=fun s => p s.1 ∧ s.2 = x s.1 ∨ ¬p s.1 ∧ s.2 = y s.1)
  · exact .or (.and (liftForm d) a.graph) (.and (.neg (liftForm d)) b.graph)
  intro s
  by_cases h : p s.1 <;> simp [h]

def total (I : V) (A : V → V) :=
  un (image I (fun i => image (A i) (fun x => pair i x)))

theorem mem_total {I z : V} {A : V → V} (h : Fn A) :
    z ∈ total I A ↔ ∃ i x, i ∈ I ∧ x ∈ A i ∧ z = pair i x := by
  have d : Fn (fun i => image (A i) (fun x => pair i x)) :=
    fun i => (h i).image (f:=fun s x => pair _ x) (i.prev.pair .last)
  rw [total,mem_un]
  constructor
  · rintro ⟨y,u,v⟩
    obtain ⟨i,k,rfl⟩ := (mem_image d).mp u
    obtain ⟨x,e,r⟩ := (mem_image (f:=fun x => pair i x) (fun t => (Expr.const i).pair t)).mp v
    exact ⟨i,x,k,e,r⟩
  rintro ⟨i,x,k,e,rfl⟩
  exact ⟨_,(mem_image d).mpr ⟨i,k,rfl⟩,
    (mem_image (f:=fun z => pair i z) (fun t => (Expr.const i).pair t)).mpr ⟨x,e,rfl⟩⟩

theorem tag {I i x : V} {A : V → V} (h : Fn A) :
    pair i x ∈ total I A ↔ i ∈ I ∧ x ∈ A i := by
  rw [mem_total h]
  constructor
  · rintro ⟨_,_,k,e,v⟩
    obtain ⟨rfl,rfl⟩ := pair_eq v
    exact ⟨k,e⟩
  exact fun ⟨k,e⟩ => ⟨_,_,k,e,rfl⟩

variable [Sets V]
theorem Expr.total {f : Γ → V → V} (a : Expr ρ x)
    (d : Expr (bind ρ) (fun s => f s.1 s.2)) :
    Expr ρ (fun s => Cardinals.total (x s) (f s)) :=
  (a.image (f:=fun s i => Cardinals.image (f s i) (fun v => Language.pair i v))
    (d.image (f:=fun s v => Language.pair s.2 v) (last.prev.pair last))).un

end
end Material.Cardinals
