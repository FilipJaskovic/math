import FJ.Combinatorics.HadamardOrders.Numbering

/-! Extend a local matrix by zero along an injective placement. -/
namespace Skew.Extension
open Index Band
open scoped Classical
set_option linter.unusedSectionVars false

structure Embedding (α β : Type) where
  loc : α → β
  inj : ∀ i j, loc i = loc j → i = j

variable {α β γ : Type} [Index α] [DecidableEq α] [Index β] [DecidableEq β]
  [Index γ] [DecidableEq γ] (f : Embedding α β)

def In (f : Embedding α β) (i : β) := ∃ a, f.loc a = i

theorem member (a : α) : In f (f.loc a) := ⟨a,rfl⟩

noncomputable def val (i : β) (h : In f i) := Classical.choose h

theorem val_eq (i : β) (h : In f i) : f.loc (val f i h) = i := Classical.choose_spec h

theorem at_val (a : α) (h : In f (f.loc a)) : val f (f.loc a) h = a :=
  f.inj _ _ (val_eq _ _ _)

noncomputable def pad (A : Mat α) : Mat β :=
  ⟨fun i j => if h : In f i then if k : In f j then A (val f i h) (val f j k)
    else 0 else 0⟩

theorem pad_at (A : Mat α) (i j : α) :
    pad f A (f.loc i) (f.loc j) = A i j := by
  simp [pad,member,at_val]

theorem pad_active (A : Mat α) (i j : β) (ne : pad f A i j ≠ 0) : In f i ∧ In f j := by
  by_cases a : In f i <;> by_cases b : In f j <;> simp_all [pad]

theorem sum_in (g : β → Int) (z : ∀ i, ¬In f i → g i = 0) :
    sum elems g = sum elems (fun x => g (f.loc x)) := by
  let d (i : β) (x : α) := if f.loc x = i then g i else 0
  have a (i : β) : sum elems (d i) = g i := by
    by_cases h : In f i
    · obtain ⟨x,rfl⟩ := h
      rw [sum_single elems nodup x (mem x)]
      · simp [d]
      · intro t ne
        simp [d,show f.loc t ≠ f.loc x from fun e => ne (f.inj _ _ e)]
    · rw [z i h]; apply sum_vanish; intro t
      simp [d,z i h]
  have b (x : α) : sum elems (fun i => d i x) = g (f.loc x) := by
    unfold d
    rw [sum_delta elems nodup,if_pos (mem _)]
  rw [← show (fun i => sum elems (d i)) = g from funext a, sum_swap _ _ d]
  simp only [b,a]

theorem pad_rows {A : Mat α} {u : Int} (h : A * Aᵀ = u •ₘ 1) (i j : β) :
    sum elems (fun k => pad f A i k * pad f A j k) =
    if i = j then (if In f i then u else 0) else 0 := by
  by_cases a : In f i
  · by_cases b : In f j
    · obtain ⟨x,rfl⟩ := a
      obtain ⟨y,rfl⟩ := b
      rw [sum_in f]
      · simp only [pad_at]
        change (A*Aᵀ) x y = _
        rw [h,if_pos (member f x)]
        have e : f.loc x = f.loc y ↔ x = y := ⟨f.inj x y,congrArg _⟩
        by_cases q : x = y <;> simp [e,q]
      · intro i ne; simp [pad,ne]
    · have ne : i ≠ j := by intro e; exact b (e ▸ a)
      rw [if_neg ne]; apply sum_vanish; intro x; simp [pad,b]
  · simp only [if_neg a,ite_self]
    apply sum_vanish; intro x; simp [pad,a]

def withMore (γ : Type) : Embedding (α × γ) (β × γ) where
  loc x := (f.loc x.1,x.2)
  inj i j e := Prod.ext (f.inj i.1 j.1 (Prod.mk.inj e).1) (Prod.mk.inj e).2

theorem in_more (x : β × γ) : In (withMore f γ) x ↔ In f x.1 := by
  constructor
  · rintro ⟨i,rfl⟩; exact member f i.1
  · rintro ⟨i,e⟩; exact ⟨(i,x.2),Prod.ext e rfl⟩

end Skew.Extension
