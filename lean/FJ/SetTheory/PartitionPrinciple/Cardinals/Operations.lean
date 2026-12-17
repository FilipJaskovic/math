import FJ.SetTheory.PartitionPrinciple.Cardinals.Definable

/-! Set operations and definability of their values. The function ev uses the
empty set on inputs where the graph has no unique value. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Base V]
variable {Γ : Type u} {ρ : Vars V Γ} {x y z : Γ → V}

def nil : V := Classical.choose (Base.zf (V:=V)).empty

@[simp] theorem not_nil (x : V) : x ∉ (nil : V) :=
  Classical.choose_spec (Base.zf (V:=V)).empty x

def two (x y : V) : V := Classical.choose (Base.zf.pair x y)
@[simp] theorem mem_two {x y t : V} : t ∈ two x y ↔ t = x ∨ t = y :=
  Classical.choose_spec (Base.zf.pair x y) t

def one : V := two (nil : V) nil
@[simp] theorem mem_one {x : V} : x ∈ (one : V) ↔ x = nil := by simp [one]
@[simp] theorem diff : (nil : V) ≠ one := fun e =>
  not_nil nil (e.symm ▸ (mem_one.mpr rfl : (nil : V) ∈ one))

def un (a : V) : V := Classical.choose (Base.zf.union a)
theorem mem_un {x a : V} : x ∈ un a ↔ ∃ y, y ∈ a ∧ x ∈ y :=
  Classical.choose_spec (Base.zf.union a) x

def join (a b : V) : V := un (two a b)
@[simp] theorem mem_join {x a b : V} : x ∈ join a b ↔ x ∈ a ∨ x ∈ b := by
  rw [join,mem_un]
  constructor
  · rintro ⟨y,h,g⟩
    rcases mem_two.mp h with rfl|rfl
    · exact .inl g
    exact .inr g
  rintro (h|h)
  · exact ⟨_,mem_two.mpr (.inl rfl),h⟩
  exact ⟨_,mem_two.mpr (.inr rfl),h⟩

section
variable [Sets V]

def plus (a b : V) : V := join (prod one a) (prod (two one one) b)
theorem mem_plus {v a b : V} : v ∈ plus a b ↔
    (∃ x, x ∈ a ∧ v = pair nil x) ∨ (∃ y, y ∈ b ∧ v = pair one y) := by
  simp [plus,prod_mem]
@[simp] theorem mem_left {x a b : V} : pair nil x ∈ plus a b ↔ x ∈ a := by
  rw [mem_plus]
  constructor
  · rintro (⟨_,u,t⟩|⟨_,_,t⟩)
    · exact (pair_eq t).2.symm ▸ u
    exact False.elim (diff (pair_eq t).1)
  exact fun u => .inl ⟨_,u,rfl⟩

@[simp] theorem mem_right {x a b : V} : pair one x ∈ plus a b ↔ x ∈ b := by
  rw [mem_plus]
  constructor
  · rintro (⟨_,_,t⟩|⟨_,u,t⟩)
    · exact False.elim (diff (pair_eq t.symm).1)
    exact (pair_eq t).2.symm ▸ u
  exact fun u => .inr ⟨_,u,rfl⟩

end

def pick (p : V → Prop) : V :=
  open Classical in if h : ∃ x, p x then Classical.choose h else nil

theorem pick_unique {p : V → Prop} {x : V} (h : p x)
    (d : ∀ y, p y → y = x) : pick p = x := by
  rw [pick,dif_pos (show ∃ x, p x from ⟨_,h⟩)]
  exact d _ (Classical.choose_spec _)

def left (z : V) := pick (fun a => ∃ b, z = pair a b)
def right (z : V) := pick (fun b => ∃ a, z = pair a b)
@[simp] theorem left_pair (a b : V) : left (pair a b) = a :=
  pick_unique ⟨b,rfl⟩ fun _ ⟨_,e⟩ => (pair_eq e.symm).1
@[simp] theorem right_pair (a b : V) : right (pair a b) = b :=
  pick_unique ⟨a,rfl⟩ fun _ ⟨_,e⟩ => (pair_eq e.symm).2

def ev (f x : V) : V := pick (fun y => edge f x y ∧ ∀ z, edge f x z → z = y)
theorem value {f x y : V} (a : single f) (u : edge f x y) : ev f x = y :=
  pick_unique ⟨u,fun _ e => a _ _ _ e u⟩ (fun _ h => a _ _ _ h.1 u)

namespace Expr
theorem two (a : Expr ρ x) (b : Expr ρ y) :
    Expr ρ (fun s => Cardinals.two (x s) (y s)) := by
  constructor
  apply Formula.change (p:=fun s => ∀ v, v ∈ s.2 ↔ v = x s.1 ∨ v = y s.1)
  · exact .all (.iff (last.mem last.prev)
      (.or (last.eq a.prev.prev) (last.eq b.prev.prev)))
  intro z
  exact ⟨fun h => Base.zf.ext fun t => (h t).trans mem_two.symm,
    fun h => by rw [h]; exact fun _ => mem_two⟩

section
variable [Sets V]

theorem un (a : Expr ρ x) : Expr ρ (fun s => Cardinals.un (x s)) := by
  apply byMem
  apply Formula.change _ (fun _ => mem_un.symm)
  exact .ex (.and (last.mem a.prev.prev) (last.prev.mem last))

theorem join (a : Expr ρ x) (b : Expr ρ y) :
    Expr ρ (fun s => Cardinals.join (x s) (y s)) := (a.two b).un

theorem plus (a : Expr ρ x) (b : Expr ρ y) :
    Expr ρ (fun s => Cardinals.plus (x s) (y s)) :=
  ((const one).prod a).join ((const (Cardinals.two one one)).prod b)

end

theorem pick {p : Γ → V → Prop} (d : Formula (bind ρ) (fun s => p s.1 s.2))
    (u : ∀ s v w, p s v → p s w → v = w) : Expr ρ (fun s => Cardinals.pick (p s)) := by
  constructor
  apply Formula.change (p:=fun s => p s.1 s.2 ∨ (¬∃ w, p s.1 w) ∧ s.2 = nil)
  · exact .or d (.and (.neg (liftForm (Formula.ex (p:=p) d))) (.eq .last (.param _)))
  intro s
  by_cases h : ∃ v, p s.1 v
  · obtain ⟨v,e⟩ := h
    rw [pick_unique e (fun _ t => u _ _ _ t e)]
    exact ⟨fun r => u _ _ _ (r.resolve_right fun c => c.1 ⟨_,e⟩) e,
      fun g => .inl (g.symm ▸ e)⟩
  rw [Cardinals.pick, dif_neg h]
  exact ⟨fun g => (g.resolve_left fun t => h ⟨_,t⟩).2,fun t => .inr ⟨h,t⟩⟩

theorem left (a : Expr ρ x) : Expr ρ (fun s => Cardinals.left (x s)) :=
  pick (p:=fun s v => ∃ w, x s = Language.pair v w)
    (.ex (a.prev.prev.eq (last.prev.pair last))) fun _ _ _ ⟨_,h⟩ ⟨_,g⟩ =>
      (pair_eq (h.symm.trans g)).1

theorem right (a : Expr ρ x) : Expr ρ (fun s => Cardinals.right (x s)) :=
  pick (p:=fun s v => ∃ w, x s = Language.pair w v)
    (.ex (a.prev.prev.eq (last.pair last.prev))) fun _ _ _ ⟨_,h⟩ ⟨_,g⟩ =>
      (pair_eq (h.symm.trans g)).2

theorem ev (a : Expr ρ x) (b : Expr ρ y) : Expr ρ (fun s => Cardinals.ev (x s) (y s)) :=
  pick (p:=fun s v => Material.edge (x s) (y s) v ∧ ∀ w, Material.edge (x s) (y s) w → w = v)
    (.and (a.prev.edge b.prev last)
      (.all (.imp (a.prev.prev.edge b.prev.prev last) (last.eq last.prev))))
    fun _ _ _ h g => g.2 _ h.1

end Expr

end
end Material.Cardinals
