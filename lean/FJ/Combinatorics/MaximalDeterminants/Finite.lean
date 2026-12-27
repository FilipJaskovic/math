import Init

/-!
Rational finite sums and products. Indices run through explicit lists.
All determinant statements below use square minors on duplicate-free lists,
so neither an ordering nor a global finiteness instance is required.
-/

namespace FJ.MaxDet

variable {α β : Type}

def total : List α → (α → Rat) → Rat
  | [], _ => 0
  | i :: l, f => f i + total l f

def prod : List α → (α → Rat) → Rat
  | [], _ => 1
  | i :: l, f => f i * prod l f

@[simp] theorem total_nil (f : α → Rat) : total [] f = 0 := rfl
@[simp] theorem total_cons (i : α) (l : List α) (f : α → Rat) :
    total (i :: l) f = f i + total l f := rfl
@[simp] theorem prod_nil (f : α → Rat) : prod [] f = 1 := rfl
@[simp] theorem prod_cons (i : α) (l : List α) (f : α → Rat) :
    prod (i :: l) f = f i * prod l f := rfl

theorem total_congr {l : List α} {f g : α → Rat} (h : ∀ i ∈ l, f i = g i) :
    total l f = total l g := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [total_cons]; rw [h i (by simp), ih (by grind)]

theorem prod_congr {l : List α} {f g : α → Rat} (h : ∀ i ∈ l, f i = g i) :
    prod l f = prod l g := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [prod_cons]; rw [h i (by simp), ih (by grind)]

theorem total_perm {l k : List α} (e : l.Perm k) (f : α → Rat) :
    total l f = total k f := by
  induction e with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [total_cons]; grind
  | trans _ _ h g => exact h.trans g

theorem prod_perm {l k : List α} (e : l.Perm k) (f : α → Rat) :
    prod l f = prod k f := by
  induction e with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [prod_cons]; grind
  | trans _ _ h g => exact h.trans g

@[simp] theorem total_const (l : List α) (x : Rat) :
    total l (fun _ => x) = l.length * x := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [ih, Rat.natCast_add]; grind

@[simp] theorem prod_const (l : List α) (x : Rat) :
    prod l (fun _ => x) = x ^ l.length := by
  induction l <;> simp [*, Rat.pow_succ, Rat.mul_comm]

@[simp] theorem total_map (l : List α) (g : α → β) (f : β → Rat) :
    total (l.map g) f = total l (fun i => f (g i)) := by
  induction l <;> simp [*]

@[simp] theorem prod_map (l : List α) (g : α → β) (f : β → Rat) :
    prod (l.map g) f = prod l (fun i => f (g i)) := by
  induction l <;> simp [*]

theorem total_append (l k : List α) (f : α → Rat) :
    total (l ++ k) f = total l f + total k f := by
  induction l <;> simp [*, Rat.add_assoc, Rat.zero_add]

theorem total_add (l : List α) (f g : α → Rat) :
    total l (fun i => f i + g i) = total l f + total l g := by
  induction l <;> simp only [total_cons, total_nil, *] <;> grind

theorem total_sub (l : List α) (f g : α → Rat) :
    total l (fun i => f i - g i) = total l f - total l g := by
  induction l <;> simp only [total_cons, total_nil, *] <;> grind

theorem total_mul (l : List α) (f : α → Rat) (x : Rat) :
    total l (fun i => f i * x) = total l f * x := by
  induction l <;> simp [*, Rat.add_mul]

theorem mul_total (l : List α) (x : Rat) (f : α → Rat) :
    total l (fun i => x * f i) = x * total l f := by
  induction l <;> simp [*, Rat.mul_add]

theorem total_comm (l : List α) (k : List β) (f : α → β → Rat) :
    total l (fun i => total k (f i)) = total k (fun j => total l (fun i => f i j)) := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [ih, total_add]

theorem total_nonneg {l : List α} {f : α → Rat} (h : ∀ i ∈ l, 0 ≤ f i) :
    0 ≤ total l f := by
  induction l with
  | nil => exact Rat.le_refl
  | cons i l ih => exact Rat.add_nonneg (h i (by simp)) (ih (by grind))

theorem total_mono {l : List α} {f g : α → Rat} (h : ∀ i ∈ l, f i ≤ g i) :
    total l f ≤ total l g := by
  rw [Rat.le_iff_sub_nonneg, ← total_sub]
  exact total_nonneg fun i hi => (Rat.le_iff_sub_nonneg _ _).mp (h i hi)

theorem term_le_total {l : List α} {f : α → Rat} (h : ∀ i ∈ l, 0 ≤ f i)
    {i : α} (hi : i ∈ l) : f i ≤ total l f := by
  obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp hi
  rw [total_append,total_cons]
  have hp := total_nonneg (l := p) (f := f) (by grind)
  have hq := total_nonneg (l := q) (f := f) (by grind)
  grind

theorem total_zero_iff {l : List α} {f : α → Rat} (h : ∀ i ∈ l, 0 ≤ f i) :
    total l f = 0 ↔ ∀ i ∈ l, f i = 0 := by
  constructor
  · intro hz i hi
    have := term_le_total h hi
    exact Rat.le_antisymm (hz ▸ this : f i ≤ 0) (h i hi)
  · intro hz
    rw [total_congr (g := fun _ => 0) hz]; simp

theorem prod_pos {l : List α} {f : α → Rat} (h : ∀ i ∈ l, 0 < f i) :
    0 < prod l f := by
  induction l with
  | nil => exact (by decide : (0 : Rat) < 1)
  | cons i l ih => exact Rat.mul_pos (h i (by simp)) (ih (by grind))

theorem perm_of_len {l k : List α} (d : l.Nodup) (sub : l ⊆ k)
    (len : l.length = k.length) : l.Perm k := by
  classical
  induction l generalizing k with
  | nil => cases k <;> simp_all
  | cons a l ih =>
    obtain ⟨ha,dl⟩ := List.nodup_cons.mp d
    have p := List.perm_cons_erase (sub (List.mem_cons_self (a := a) (l := l)))
    refine List.Perm.trans (.cons a (ih dl ?_ ?_)) p.symm
    · intro i hi
      have ne : i ≠ a := by grind
      exact (List.mem_erase_of_ne ne).mpr (sub (by simp [hi]))
    · have := p.length_eq
      simp only [List.length_cons] at len this
      omega

def δ [DecidableEq α] (i j : α) : Rat := if i = j then 1 else 0
@[simp] theorem δ_self [DecidableEq α] (i : α) : δ i i = 1 := by simp [δ]
theorem δ_zero [DecidableEq α] {i j : α} (h : i ≠ j) : δ i j = 0 := if_neg h
theorem δ_symm [DecidableEq α] (i j : α) : δ i j = δ j i := by simp [δ,eq_comm]

theorem total_δ [DecidableEq α] {l : List α} (d : l.Nodup)
    {i : α} (h : i ∈ l) (f : α → Rat) :
    total l (fun j => δ i j * f j) = f i := by
  have p := List.perm_cons_erase h
  have e := (List.nodup_cons.mp (p.nodup d)).1
  rw [total_perm p,total_cons,total_congr (g := fun _ => 0) (by
    intro x hx; rw [δ_zero (by grind),Rat.zero_mul])]
  simp [Rat.add_zero]

theorem sq_nonneg (x : Rat) : 0 ≤ x * x := by
  rcases (Rat.le_total : 0 ≤ x ∨ x ≤ 0) with h|h
  · exact Rat.mul_nonneg h h
  · have hh : 0 ≤ -x := by grind
    have := Rat.mul_nonneg hh hh
    rwa [show -x * -x = x*x by grind] at this

theorem sq_pos {x : Rat} (h : x ≠ 0) : 0 < x * x := by
  apply Rat.lt_of_le_of_ne (sq_nonneg _)
  intro e
  exact (Rat.mul_eq_zero.mp e.symm).elim h h

theorem div_pos {x y : Rat} (hx : 0 < x) (hy : 0 < y) : 0 < x/y := by
  rw [Rat.div_def]
  exact Rat.mul_pos hx (Rat.inv_pos.mpr hy)

theorem div_le {a b c : Rat} (h : 0 < b) : a / b ≤ c ↔ a ≤ c * b := by
  constructor
  · intro ha
    have t := Rat.mul_le_mul_of_nonneg_right ha (Rat.le_of_lt h)
    rwa [Rat.div_mul_cancel (Rat.ne_of_gt h)] at t
  · intro ha
    apply Rat.le_of_mul_le_mul_right _ h
    rwa [Rat.div_mul_cancel (Rat.ne_of_gt h)]

end FJ.MaxDet
