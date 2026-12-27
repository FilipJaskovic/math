import Std

/-!
# Basic Linear Algebra, Finite Sums, Gram-Schmidt, and Integer Subgroup Bases

Purely algebraic foundation over `Int` and `Rat` with zero external dependencies.
-/
namespace FJ.Lattices.LongShadows

open Classical

/-! ### Minimal witness on `Nat` and `Fin` helpers -/

theorem exists_min_nat (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ k < m, ¬P k := by
  have go : ∀ n, P n → ∃ m, P m ∧ ∀ k < m, ¬P k := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases hmin : ∀ k < n, ¬P k
      · exact ⟨n, hn, hmin⟩
      · have hex : ∃ k, k < n ∧ P k :=
          Classical.byContradiction fun hno => hmin fun k hlt hk => hno ⟨k, hlt, hk⟩
        obtain ⟨k, hlt, hk⟩ := hex
        exact ih k hlt hk
  obtain ⟨n, hn⟩ := h
  exact go n hn

def finSuccAbove {n : Nat} (p : Fin (n + 1)) (k : Fin n) : Fin (n + 1) :=
  if k.val < p.val then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩

theorem finSuccAbove_ne {n : Nat} (p : Fin (n + 1)) (k : Fin n) : finSuccAbove p k ≠ p := by
  unfold finSuccAbove
  by_cases h : k.val < p.val
  · rw [if_pos h]; intro heq; have := congrArg Fin.val heq; simp at this; omega
  · rw [if_neg h]; intro heq; have := congrArg Fin.val heq; simp at this; omega

theorem finSuccAbove_inj {n : Nat} (p : Fin (n + 1)) {k₁ k₂ : Fin n}
    (h : finSuccAbove p k₁ = finSuccAbove p k₂) : k₁ = k₂ := by
  unfold finSuccAbove at h
  by_cases h1 : k₁.val < p.val <;> by_cases h2 : k₂.val < p.val
  · rw [if_pos h1, if_pos h2] at h; exact Fin.ext (by have := congrArg Fin.val h; simpa using this)
  · rw [if_pos h1, if_neg h2] at h; have := congrArg Fin.val h; simp at this; omega
  · rw [if_neg h1, if_pos h2] at h; have := congrArg Fin.val h; simp at this; omega
  · rw [if_neg h1, if_neg h2] at h; exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega)

/-! ### Rational and integer helpers -/

theorem rat_natCast_ne_zero {n : Nat} (h : n ≠ 0) : (n : Rat) ≠ 0 := by
  intro heq
  exact h (Rat.natCast_inj.mp heq)

theorem rat_natCast_pos {n : Nat} (h : 0 < n) : (0 : Rat) < (n : Rat) := by
  have : ((0 : Nat) : Rat) < (n : Rat) := by
    rw [Rat.lt_iff_le_and_not_ge]
    exact ⟨Rat.natCast_le_natCast.mpr (Nat.zero_le n), fun hge => by
      have := Rat.natCast_le_natCast.mp hge; omega⟩
  simpa using this

theorem rat_intCast_ne_zero {z : Int} (h : z ≠ 0) : (z : Rat) ≠ 0 := by
  intro heq
  exact h (Rat.intCast_inj.mp heq)

theorem rat_mul_den (q : Rat) : q * (q.den : Rat) = (q.num : Rat) := by
  have h1 : q = (q.num : Rat) / ((q.den : Int) : Rat) := by
    rw [← Rat.divInt_eq_div, Rat.num_divInt_den]
  have hden : ((q.den : Int) : Rat) = (q.den : Rat) := by rfl
  have hnz : (q.den : Rat) ≠ 0 := rat_natCast_ne_zero q.den_nz
  rw [hden] at h1
  calc
    q * (q.den : Rat) = ((q.num : Rat) / (q.den : Rat)) * (q.den : Rat) := by rw [← h1]
    _ = (q.num : Rat) * ((q.den : Rat)⁻¹ * (q.den : Rat)) := by rw [Rat.div_def, Rat.mul_assoc]
    _ = (q.num : Rat) * 1 := by rw [Rat.inv_mul_cancel _ hnz]
    _ = (q.num : Rat) := by rw [Rat.mul_one]

theorem rat_sq_nonneg (x : Rat) : 0 ≤ x * x := by
  rcases @Rat.le_total 0 x with h | h
  · exact Rat.mul_nonneg h h
  · have hn : 0 ≤ -x := by grind
    have hmul : 0 ≤ (-x) * (-x) := Rat.mul_nonneg hn hn
    have heq : (-x) * (-x) = x * x := by grind
    rw [← heq]; exact hmul

theorem rat_sq_pos {x : Rat} (h : x ≠ 0) : 0 < x * x := by
  rcases @Rat.le_total 0 x with hx | hx
  · have hp : 0 < x := by
      rw [Rat.lt_iff_le_and_not_ge]
      exact ⟨hx, fun h0 => h (by grind)⟩
    exact Rat.mul_pos hp hp
  · have hp : 0 < -x := by
      rw [Rat.lt_iff_le_and_not_ge]
      exact ⟨by grind, fun h0 => h (by grind)⟩
    have hmul : 0 < (-x) * (-x) := Rat.mul_pos hp hp
    have heq : (-x) * (-x) = x * x := by grind
    rw [← heq]; exact hmul

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have := Int.mul_nonneg hn hn
    have heq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    omega

theorem int_sq_pos {x : Int} (h : x ≠ 0) : 0 < x * x := by
  by_cases hp : 0 < x
  · exact Int.mul_pos hp hp
  · have hn : 0 < -x := by omega
    have := Int.mul_pos hn hn
    have heq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    omega

theorem rat_div_mul_cancel {a b : Rat} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hb, Rat.mul_one]

theorem rat_mul_div_cancel {a b : Rat} (hb : b ≠ 0) : (a * b) / b = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel _ hb, Rat.mul_one]

theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  have hinv : 0 < b⁻¹ := by
    apply Classical.byContradiction
    intro h
    rw [Rat.not_lt] at h
    have hnz : b ≠ 0 := by grind
    have h1 : b * b⁻¹ = 1 := Rat.mul_inv_cancel _ hnz
    have h2 : 0 ≤ b * (-b⁻¹) := Rat.mul_nonneg (by grind) (by grind)
    grind
  exact Rat.mul_pos ha hinv

/-! ### Finite sums over lists and `Fin n` -/

def sumListRat (l : List Rat) : Rat :=
  l.foldr (· + ·) 0

def sumListInt (l : List Int) : Int :=
  l.foldr (· + ·) 0

@[simp] theorem sumListRat_nil : sumListRat [] = 0 := rfl
@[simp] theorem sumListRat_cons (a : Rat) (l : List Rat) :
    sumListRat (a :: l) = a + sumListRat l := rfl

@[simp] theorem sumListInt_nil : sumListInt [] = 0 := rfl
@[simp] theorem sumListInt_cons (a : Int) (l : List Int) :
    sumListInt (a :: l) = a + sumListInt l := rfl

theorem sumListRat_append (l₁ l₂ : List Rat) :
    sumListRat (l₁ ++ l₂) = sumListRat l₁ + sumListRat l₂ := by
  induction l₁ with
  | nil => simp; grind
  | cons a l ih => simp [ih]; grind

theorem sumListInt_append (l₁ l₂ : List Int) :
    sumListInt (l₁ ++ l₂) = sumListInt l₁ + sumListInt l₂ := by
  induction l₁ with
  | nil => simp
  | cons a l ih => simp [ih]; omega

theorem sumListRat_map_add {α : Type _} (l : List α) (f g : α → Rat) :
    sumListRat (l.map fun x => f x + g x) = sumListRat (l.map f) + sumListRat (l.map g) := by
  induction l with
  | nil => simp; grind
  | cons a l ih => simp [ih]; grind

theorem sumListRat_map_sub {α : Type _} (l : List α) (f g : α → Rat) :
    sumListRat (l.map fun x => f x - g x) = sumListRat (l.map f) - sumListRat (l.map g) := by
  induction l with
  | nil => simp; grind
  | cons a l ih => simp [ih]; grind

theorem sumListRat_map_neg {α : Type _} (l : List α) (f : α → Rat) :
    sumListRat (l.map fun x => -f x) = -sumListRat (l.map f) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; grind

theorem sumListRat_map_mul_left {α : Type _} (l : List α) (c : Rat) (f : α → Rat) :
    sumListRat (l.map fun x => c * f x) = c * sumListRat (l.map f) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; grind

theorem sumListRat_map_mul_right {α : Type _} (l : List α) (c : Rat) (f : α → Rat) :
    sumListRat (l.map fun x => f x * c) = sumListRat (l.map f) * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; grind

theorem sumListRat_map_zero {α : Type _} (l : List α) (f : α → Rat)
    (h : ∀ x ∈ l, f x = 0) : sumListRat (l.map f) = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, sumListRat_cons]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]; grind

theorem sumListRat_map_congr {α : Type _} (l : List α) {f g : α → Rat}
    (h : ∀ x ∈ l, f x = g x) : sumListRat (l.map f) = sumListRat (l.map g) := by
  congr 1
  exact List.map_congr_left h

theorem sumListRat_map_nonneg {α : Type _} (l : List α) (f : α → Rat)
    (h : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ sumListRat (l.map f) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, sumListRat_cons]
    have ha := h a (by simp)
    have hl := ih (fun x hx => h x (by simp [hx]))
    grind

theorem sumListRat_map_eq_zero_iff_of_nonneg {α : Type _} (l : List α) (f : α → Rat)
    (h : ∀ x ∈ l, 0 ≤ f x) :
    sumListRat (l.map f) = 0 ↔ ∀ x ∈ l, f x = 0 := by
  constructor
  · intro hsum x hx
    induction l with
    | nil => cases hx
    | cons a l ih =>
      simp only [List.map_cons, sumListRat_cons] at hsum
      have ha := h a (by simp)
      have hl := sumListRat_map_nonneg l f (fun y hy => h y (by simp [hy]))
      have ha0 : f a = 0 := by grind
      have hl0 : sumListRat (l.map f) = 0 := by grind
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ha0
      · exact ih (fun y hy => h y (by simp [hy])) hl0 hx'
  · exact sumListRat_map_zero l f

theorem sumListRat_map_swap {α β : Type _} (la : List α) (lb : List β) (f : α → β → Rat) :
    sumListRat (la.map fun a => sumListRat (lb.map fun b => f a b)) =
    sumListRat (lb.map fun b => sumListRat (la.map fun a => f a b)) := by
  induction la with
  | nil =>
    simp only [List.map_nil, sumListRat_nil]
    symm
    exact sumListRat_map_zero lb _ (fun _ _ => rfl)
  | cons a la ih =>
    simp only [List.map_cons, sumListRat_cons, ih]
    rw [← sumListRat_map_add]

theorem sumListRat_map_single {α : Type _} (l : List α) (hl : l.Nodup) (a : α) (f : α → Rat)
    [DecidablePred (· = a)] :
    sumListRat (l.map fun x => if x = a then f x else 0) = if a ∈ l then f a else 0 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    obtain ⟨hbn, hnd⟩ := List.nodup_cons.mp hl
    simp only [List.map_cons, sumListRat_cons, ih hnd]
    by_cases hba : b = a
    · subst hba; simp [hbn]; grind
    · have hab : a ≠ b := fun h => hba h.symm
      simp [hba, hab]; grind

theorem sumListRat_map_single_eq {α : Type _} (l : List α) (hl : l.Nodup) (a : α) (f : α → Rat)
    [DecidablePred (a = ·)] :
    sumListRat (l.map fun x => if a = x then f x else 0) = if a ∈ l then f a else 0 := by
  haveI : DecidablePred (· = a) := fun x =>
    if h : a = x then isTrue h.symm else isFalse (fun hx => h hx.symm)
  rw [sumListRat_map_congr l (g := fun x => if x = a then f x else 0) (fun x _ => by
    by_cases h : x = a
    · subst h; simp
    · have h' : a ≠ x := fun hx => h hx.symm
      simp [h, h'])]
  exact sumListRat_map_single l hl a f

theorem sumListRat_map_const {α : Type _} (l : List α) (c : Rat) :
    sumListRat (l.map fun _ => c) = (l.length : Rat) * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, sumListRat_cons, ih, List.length_cons]
    have h : ((l.length + 1 : Nat) : Rat) = (l.length : Rat) + 1 := by
      rw [Rat.natCast_add]; rfl
    rw [h]; grind

theorem sumListRat_perm {l₁ l₂ : List Rat} (h : l₁.Perm l₂) :
    sumListRat l₁ = sumListRat l₂ := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap a b l => simp; grind
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem nodup_map_on {α β : Type _} {l : List α} (hl : l.Nodup) {e : α → β}
    (hinj : ∀ x ∈ l, ∀ y ∈ l, e x = e y → x = y) : (l.map e).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨han, hnd⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, ih hnd (fun x hx y hy => hinj x (by simp [hx]) y (by simp [hy]))⟩
    obtain ⟨b, hb, hab⟩ := List.mem_map.mp hmem
    have := hinj b (by simp [hb]) a (by simp) hab
    subst this
    exact han hb

theorem sumListRat_map_bij {α β : Type _} (la : List α) (lb : List β)
    (ha : la.Nodup) (hb : lb.Nodup)
    (e : α → β) (einv : β → α)
    (he : ∀ x ∈ la, e x ∈ lb)
    (heinv : ∀ y ∈ lb, einv y ∈ la)
    (hleft : ∀ x ∈ la, einv (e x) = x)
    (hright : ∀ y ∈ lb, e (einv y) = y)
    (f : α → Rat) (g : β → Rat)
    (hfg : ∀ x ∈ la, f x = g (e x)) :
    sumListRat (la.map f) = sumListRat (lb.map g) := by
  have hperm : (la.map e).Perm lb := by
    apply (List.perm_ext_iff_of_nodup ?_ hb).mpr
    · intro y
      constructor
      · intro hy
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        exact he x hx
      · intro hy
        exact List.mem_map.mpr ⟨einv y, heinv y hy, hright y hy⟩
    · exact nodup_map_on ha (fun x₁ hx₁ x₂ hx₂ heq => by
        have := congrArg einv heq
        rw [hleft x₁ hx₁, hleft x₂ hx₂] at this
        exact this)
  calc
    sumListRat (la.map f) = sumListRat (la.map fun x => g (e x)) := sumListRat_map_congr la hfg
    _ = sumListRat ((la.map e).map g) := by rw [List.map_map]; rfl
    _ = sumListRat (lb.map g) := sumListRat_perm (hperm.map g)

theorem sumListInt_map_add {α : Type _} (l : List α) (f g : α → Int) :
    sumListInt (l.map fun x => f x + g x) = sumListInt (l.map f) + sumListInt (l.map g) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; omega

theorem sumListInt_map_sub {α : Type _} (l : List α) (f g : α → Int) :
    sumListInt (l.map fun x => f x - g x) = sumListInt (l.map f) - sumListInt (l.map g) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; omega

theorem sumListInt_map_neg {α : Type _} (l : List α) (f : α → Int) :
    sumListInt (l.map fun x => -f x) = -sumListInt (l.map f) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; omega

theorem sumListInt_map_mul_left {α : Type _} (l : List α) (c : Int) (f : α → Int) :
    sumListInt (l.map fun x => c * f x) = c * sumListInt (l.map f) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Int.mul_add]

theorem sumListInt_map_mul_right {α : Type _} (l : List α) (c : Int) (f : α → Int) :
    sumListInt (l.map fun x => f x * c) = sumListInt (l.map f) * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Int.add_mul]

theorem sumListInt_map_zero {α : Type _} (l : List α) (f : α → Int)
    (h : ∀ x ∈ l, f x = 0) : sumListInt (l.map f) = 0 := by
  induction l with
  | nil => simp
  | cons a l ih => simp [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem sumListInt_map_congr {α : Type _} (l : List α) {f g : α → Int}
    (h : ∀ x ∈ l, f x = g x) : sumListInt (l.map f) = sumListInt (l.map g) := by
  congr 1; exact List.map_congr_left h

theorem sumListInt_map_swap {α β : Type _} (la : List α) (lb : List β) (f : α → β → Int) :
    sumListInt (la.map fun a => sumListInt (lb.map fun b => f a b)) =
    sumListInt (lb.map fun b => sumListInt (la.map fun a => f a b)) := by
  induction la with
  | nil =>
    simp only [List.map_nil, sumListInt_nil]
    symm
    exact sumListInt_map_zero lb _ (fun _ _ => rfl)
  | cons a la ih =>
    simp only [List.map_cons, sumListInt_cons, ih]
    rw [← sumListInt_map_add]

theorem sumListInt_map_single {α : Type _} (l : List α) (hl : l.Nodup) (a : α) (f : α → Int)
    [DecidablePred (· = a)] :
    sumListInt (l.map fun x => if x = a then f x else 0) = if a ∈ l then f a else 0 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    obtain ⟨hbn, hnd⟩ := List.nodup_cons.mp hl
    simp only [List.map_cons, sumListInt_cons, ih hnd]
    by_cases hba : b = a
    · subst hba; simp [hbn]
    · have hab : a ≠ b := fun h => hba h.symm
      simp [hba, hab]

theorem sumListInt_cast_rat (l : List Int) :
    (sumListInt l : Rat) = sumListRat (l.map fun (z : Int) => (z : Rat)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [sumListInt_cons, List.map_cons, sumListRat_cons, Rat.intCast_add, ih]

def sumFinRat {n : Nat} (f : Fin n → Rat) : Rat :=
  sumListRat ((List.finRange n).map f)

def sumFinInt {n : Nat} (f : Fin n → Int) : Int :=
  sumListInt ((List.finRange n).map f)

theorem sumFinRat_add {n : Nat} (f g : Fin n → Rat) :
    sumFinRat (fun i => f i + g i) = sumFinRat f + sumFinRat g :=
  sumListRat_map_add _ f g

theorem sumFinRat_sub {n : Nat} (f g : Fin n → Rat) :
    sumFinRat (fun i => f i - g i) = sumFinRat f - sumFinRat g :=
  sumListRat_map_sub _ f g

theorem sumFinRat_neg {n : Nat} (f : Fin n → Rat) :
    sumFinRat (fun i => -f i) = -sumFinRat f :=
  sumListRat_map_neg _ f

theorem sumFinRat_mul_left {n : Nat} (c : Rat) (f : Fin n → Rat) :
    sumFinRat (fun i => c * f i) = c * sumFinRat f :=
  sumListRat_map_mul_left _ c f

theorem sumFinRat_mul_right {n : Nat} (c : Rat) (f : Fin n → Rat) :
    sumFinRat (fun i => f i * c) = sumFinRat f * c :=
  sumListRat_map_mul_right _ c f

theorem sumFinRat_zero {n : Nat} (f : Fin n → Rat) (h : ∀ i, f i = 0) :
    sumFinRat f = 0 :=
  sumListRat_map_zero _ f (fun i _ => h i)

theorem sumFinRat_congr {n : Nat} {f g : Fin n → Rat} (h : ∀ i, f i = g i) :
    sumFinRat f = sumFinRat g :=
  sumListRat_map_congr _ (fun i _ => h i)

theorem sumFinRat_nonneg {n : Nat} (f : Fin n → Rat) (h : ∀ i, 0 ≤ f i) :
    0 ≤ sumFinRat f :=
  sumListRat_map_nonneg _ f (fun i _ => h i)

theorem sumFinRat_swap {n m : Nat} (f : Fin n → Fin m → Rat) :
    sumFinRat (fun i => sumFinRat (fun j => f i j)) =
    sumFinRat (fun j => sumFinRat (fun i => f i j)) :=
  sumListRat_map_swap _ _ f

theorem sumFinRat_single {n : Nat} (a : Fin n) (f : Fin n → Rat) :
    sumFinRat (fun i => if i = a then f i else 0) = f a := by
  unfold sumFinRat
  rw [sumListRat_map_single (List.finRange n) (List.nodup_finRange n) a f,
      if_pos (List.mem_finRange a)]

theorem sumFinRat_single_eq {n : Nat} (a : Fin n) (f : Fin n → Rat) :
    sumFinRat (fun i => if a = i then f i else 0) = f a := by
  unfold sumFinRat
  rw [sumListRat_map_single_eq (List.finRange n) (List.nodup_finRange n) a f,
      if_pos (List.mem_finRange a)]

theorem sumFinInt_add {n : Nat} (f g : Fin n → Int) :
    sumFinInt (fun i => f i + g i) = sumFinInt f + sumFinInt g :=
  sumListInt_map_add _ f g

theorem sumFinInt_sub {n : Nat} (f g : Fin n → Int) :
    sumFinInt (fun i => f i - g i) = sumFinInt f - sumFinInt g :=
  sumListInt_map_sub _ f g

theorem sumFinInt_neg {n : Nat} (f : Fin n → Int) :
    sumFinInt (fun i => -f i) = -sumFinInt f :=
  sumListInt_map_neg _ f

theorem sumFinInt_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    sumFinInt (fun i => c * f i) = c * sumFinInt f :=
  sumListInt_map_mul_left _ c f

theorem sumFinInt_mul_right {n : Nat} (c : Int) (f : Fin n → Int) :
    sumFinInt (fun i => f i * c) = sumFinInt f * c :=
  sumListInt_map_mul_right _ c f

theorem sumFinInt_zero {n : Nat} (f : Fin n → Int) (h : ∀ i, f i = 0) :
    sumFinInt f = 0 :=
  sumListInt_map_zero _ f (fun i _ => h i)

theorem sumFinInt_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumFinInt f = sumFinInt g :=
  sumListInt_map_congr _ (fun i _ => h i)

theorem sumFinInt_swap {n m : Nat} (f : Fin n → Fin m → Int) :
    sumFinInt (fun i => sumFinInt (fun j => f i j)) =
    sumFinInt (fun j => sumFinInt (fun i => f i j)) :=
  sumListInt_map_swap _ _ f

theorem sumFinInt_single {n : Nat} (a : Fin n) (f : Fin n → Int) :
    sumFinInt (fun i => if i = a then f i else 0) = f a := by
  unfold sumFinInt
  rw [sumListInt_map_single (List.finRange n) (List.nodup_finRange n) a f,
      if_pos (List.mem_finRange a)]

theorem sumFinInt_cast_rat {n : Nat} (f : Fin n → Int) :
    (sumFinInt f : Rat) = sumFinRat (fun i => (f i : Rat)) := by
  unfold sumFinInt sumFinRat
  rw [sumListInt_cast_rat, List.map_map]
  rfl

theorem sumFinRat_succ {n : Nat} (f : Fin (n + 1) → Rat) :
    sumFinRat f = f 0 + sumFinRat (fun i : Fin n => f i.succ) := by
  unfold sumFinRat
  rw [List.finRange_succ, List.map_cons, sumListRat_cons, List.map_map]
  rfl

theorem sumFinRat_succ_last {n : Nat} (f : Fin (n + 1) → Rat) :
    sumFinRat f = sumFinRat (fun i : Fin n => f i.castSucc) + f (Fin.last n) := by
  unfold sumFinRat
  rw [List.finRange_succ_last, List.map_append, sumListRat_append,
      List.map_cons, List.map_nil, sumListRat_cons, sumListRat_nil, List.map_map]
  have hcomp : (f ∘ Fin.castSucc) = (fun i : Fin n => f i.castSucc) := rfl
  rw [hcomp]; grind

theorem sumFinInt_succ {n : Nat} (f : Fin (n + 1) → Int) :
    sumFinInt f = f 0 + sumFinInt (fun i : Fin n => f i.succ) := by
  unfold sumFinInt
  rw [List.finRange_succ, List.map_cons, sumListInt_cons, List.map_map]
  rfl

/-! ### Vectors over `Int` and `Rat` -/

abbrev IntVec (n : Nat) := Fin n → Int
abbrev RatVec (n : Nat) := Fin n → Rat

def zeroInt (n : Nat) : IntVec n := fun _ => 0
def addInt {n : Nat} (u v : IntVec n) : IntVec n := fun i => u i + v i
def subInt {n : Nat} (u v : IntVec n) : IntVec n := fun i => u i - v i
def negInt {n : Nat} (u : IntVec n) : IntVec n := fun i => -u i
def smulInt {n : Nat} (c : Int) (u : IntVec n) : IntVec n := fun i => c * u i
def unitInt {n : Nat} (i : Fin n) : IntVec n := fun j => if j = i then 1 else 0

def zeroRat (n : Nat) : RatVec n := fun _ => 0
def addRat {n : Nat} (u v : RatVec n) : RatVec n := fun i => u i + v i
def subRat {n : Nat} (u v : RatVec n) : RatVec n := fun i => u i - v i
def negRat {n : Nat} (u : RatVec n) : RatVec n := fun i => -u i
def smulRat {n : Nat} (c : Rat) (u : RatVec n) : RatVec n := fun i => c * u i
def unitRat {n : Nat} (i : Fin n) : RatVec n := fun j => if j = i then 1 else 0

def ofInt {n : Nat} (v : IntVec n) : RatVec n := fun i => (v i : Rat)

theorem ofInt_inj {n : Nat} {u v : IntVec n} (h : ofInt u = ofInt v) : u = v := by
  funext i
  exact Rat.intCast_inj.mp (congrFun h i)

theorem ofInt_zero (n : Nat) : ofInt (zeroInt n) = zeroRat n := by funext i; rfl
theorem ofInt_add {n : Nat} (u v : IntVec n) :
    ofInt (addInt u v) = addRat (ofInt u) (ofInt v) := by
  funext i; exact Rat.intCast_add _ _
theorem ofInt_sub {n : Nat} (u v : IntVec n) :
    ofInt (subInt u v) = subRat (ofInt u) (ofInt v) := by
  funext i; exact Rat.intCast_sub _ _
theorem ofInt_neg {n : Nat} (u : IntVec n) :
    ofInt (negInt u) = negRat (ofInt u) := by
  funext i; exact Rat.intCast_neg _
theorem ofInt_smul {n : Nat} (c : Int) (u : IntVec n) :
    ofInt (smulInt c u) = smulRat (c : Rat) (ofInt u) := by
  funext i; exact Rat.intCast_mul _ _

/-- Clear denominators of a rational vector: returns `d > 0` and `u : IntVec n` with `d • v = ofInt u`. -/
theorem clear_denoms {n : Nat} (v : RatVec n) :
    ∃ (d : Nat) (u : IntVec n), 0 < d ∧ smulRat (d : Rat) v = ofInt u := by
  let d : Nat := ((List.finRange n).map fun i => (v i).den).foldr (· * ·) 1
  have hd_pos : 0 < d := by
    have go : ∀ l : List Nat, (∀ x ∈ l, 0 < x) → 0 < l.foldr (· * ·) 1 := by
      intro l hl; induction l with
      | nil => decide
      | cons a l ih =>
        exact Nat.mul_pos (hl a (by simp)) (ih (fun x hx => hl x (by simp [hx])))
    exact go _ (fun x hx => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact Nat.pos_of_ne_zero (v i).den_nz)
  have hd_dvd : ∀ i : Fin n, (v i).den ∣ d := by
    have go : ∀ (l : List Nat) (x : Nat), x ∈ l → x ∣ l.foldr (· * ·) 1 := by
      intro l x hx; induction l with
      | nil => cases hx
      | cons a l ih =>
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Nat.dvd_mul_right x _
        · exact Nat.dvd_trans (ih hx') (Nat.dvd_mul_left _ a)
    intro i
    exact go _ _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
  let u : IntVec n := fun i => (v i).num * ((d / (v i).den : Nat) : Int)
  refine ⟨d, u, hd_pos, ?_⟩
  funext i
  simp only [smulRat, ofInt, u]
  have hmul : (v i).den * (d / (v i).den) = d := Nat.mul_div_cancel' (hd_dvd i)
  have hcast : (d : Rat) = ((v i).den : Rat) * ((d / (v i).den : Nat) : Rat) := by
    rw [← Rat.natCast_mul, hmul]
  rw [hcast]
  have hden := rat_mul_den (v i)
  have hnat : (((d / (v i).den : Nat) : Int) : Rat) = ((d / (v i).den : Nat) : Rat) := rfl
  rw [Rat.intCast_mul, hnat]
  calc
    ((v i).den : Rat) * ((d / (v i).den : Nat) : Rat) * v i
        = (v i * ((v i).den : Rat)) * ((d / (v i).den : Nat) : Rat) := by grind
    _ = ((v i).num : Rat) * ((d / (v i).den : Nat) : Rat) := by rw [hden]

/-! ### Symmetric positive definite bilinear forms over `Rat` -/

def dotIntGram {n : Nat} (G : Fin n → Fin n → Int) (u v : IntVec n) : Int :=
  sumFinInt fun i => sumFinInt fun j => G i j * u i * v j

def normIntGram {n : Nat} (G : Fin n → Fin n → Int) (u : IntVec n) : Int :=
  dotIntGram G u u

def dotRatGram {n : Nat} (B : Fin n → Fin n → Rat) (u v : RatVec n) : Rat :=
  sumFinRat fun i => sumFinRat fun j => B i j * u i * v j

def normRatGram {n : Nat} (B : Fin n → Fin n → Rat) (u : RatVec n) : Rat :=
  dotRatGram B u u

structure SymBilin (n : Nat) where
  mat : Fin n → Fin n → Rat
  symm : ∀ i j, mat i j = mat j i
  posDef : ∀ v : RatVec n, v ≠ zeroRat n → 0 < normRatGram mat v

namespace SymBilin

variable {n : Nat} (B : SymBilin n)

def dot (u v : RatVec n) : Rat := dotRatGram B.mat u v
def qform (u : RatVec n) : Rat := normRatGram B.mat u

theorem dot_comm (u v : RatVec n) : B.dot u v = B.dot v u := by
  unfold dot dotRatGram
  rw [sumFinRat_swap]
  apply sumFinRat_congr; intro i
  apply sumFinRat_congr; intro j
  rw [B.symm j i]; grind

theorem dot_zero_left (v : RatVec n) : B.dot (zeroRat n) v = 0 := by
  unfold dot dotRatGram zeroRat
  apply sumFinRat_zero; intro i
  apply sumFinRat_zero; intro j; grind

theorem dot_zero_right (u : RatVec n) : B.dot u (zeroRat n) = 0 := by
  rw [B.dot_comm]; exact B.dot_zero_left u

theorem dot_add_left (u₁ u₂ v : RatVec n) :
    B.dot (addRat u₁ u₂) v = B.dot u₁ v + B.dot u₂ v := by
  unfold dot dotRatGram addRat
  rw [← sumFinRat_add]
  apply sumFinRat_congr; intro i
  rw [← sumFinRat_add]
  apply sumFinRat_congr; intro j; grind

theorem dot_add_right (u v₁ v₂ : RatVec n) :
    B.dot u (addRat v₁ v₂) = B.dot u v₁ + B.dot u v₂ := by
  rw [B.dot_comm, B.dot_add_left, B.dot_comm u v₁, B.dot_comm u v₂]

theorem dot_smul_left (c : Rat) (u v : RatVec n) :
    B.dot (smulRat c u) v = c * B.dot u v := by
  unfold dot dotRatGram smulRat
  rw [← sumFinRat_mul_left]
  apply sumFinRat_congr; intro i
  rw [← sumFinRat_mul_left]
  apply sumFinRat_congr; intro j; grind

theorem dot_smul_right (c : Rat) (u v : RatVec n) :
    B.dot u (smulRat c v) = c * B.dot u v := by
  rw [B.dot_comm, B.dot_smul_left, B.dot_comm]

theorem dot_neg_left (u v : RatVec n) : B.dot (negRat u) v = -B.dot u v := by
  have : negRat u = smulRat (-1) u := by funext i; simp [negRat, smulRat]; grind
  rw [this, B.dot_smul_left]; grind

theorem dot_neg_right (u v : RatVec n) : B.dot u (negRat v) = -B.dot u v := by
  rw [B.dot_comm, B.dot_neg_left, B.dot_comm]

theorem dot_sub_left (u₁ u₂ v : RatVec n) :
    B.dot (subRat u₁ u₂) v = B.dot u₁ v - B.dot u₂ v := by
  have : subRat u₁ u₂ = addRat u₁ (negRat u₂) := by funext i; simp [subRat, addRat, negRat]; grind
  rw [this, B.dot_add_left, B.dot_neg_left]; grind

theorem dot_sub_right (u v₁ v₂ : RatVec n) :
    B.dot u (subRat v₁ v₂) = B.dot u v₁ - B.dot u v₂ := by
  rw [B.dot_comm, B.dot_sub_left, B.dot_comm u v₁, B.dot_comm u v₂]

theorem qform_nonneg (u : RatVec n) : 0 ≤ B.qform u := by
  by_cases h : u = zeroRat n
  · rw [h]; unfold qform normRatGram; change 0 ≤ B.dot (zeroRat n) (zeroRat n)
    rw [B.dot_zero_left]; grind
  · exact Rat.le_of_lt (B.posDef u h)

theorem qform_eq_zero_iff (u : RatVec n) : B.qform u = 0 ↔ u = zeroRat n := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hne
    have hp := B.posDef u hne
    change 0 < B.qform u at hp
    grind
  · rintro rfl; exact B.dot_zero_left (zeroRat n)

theorem qform_add (u v : RatVec n) :
    B.qform (addRat u v) = B.qform u + 2 * B.dot u v + B.qform v := by
  change B.dot (addRat u v) (addRat u v) = _
  rw [B.dot_add_left, B.dot_add_right, B.dot_add_right, B.dot_comm v u]
  unfold qform normRatGram dot; grind

theorem qform_sub (u v : RatVec n) :
    B.qform (subRat u v) = B.qform u - 2 * B.dot u v + B.qform v := by
  change B.dot (subRat u v) (subRat u v) = _
  rw [B.dot_sub_left, B.dot_sub_right, B.dot_sub_right, B.dot_comm v u]
  unfold qform normRatGram dot; grind

theorem qform_smul (c : Rat) (u : RatVec n) :
    B.qform (smulRat c u) = c * c * B.qform u := by
  change B.dot (smulRat c u) (smulRat c u) = _
  rw [B.dot_smul_left, B.dot_smul_right]
  unfold qform normRatGram dot; grind

theorem dot_list_sum_left {α : Type _} (l : List α) (f : α → RatVec n) (v : RatVec n) :
    B.dot (fun i => sumListRat (l.map fun a => f a i)) v =
    sumListRat (l.map fun a => B.dot (f a) v) := by
  induction l with
  | nil => exact B.dot_zero_left v
  | cons a l ih =>
    simp only [List.map_cons, sumListRat_cons]
    change B.dot (addRat (f a) (fun i => sumListRat (l.map fun b => f b i))) v = _
    rw [B.dot_add_left, ih]

theorem dot_list_sum_right {α : Type _} (l : List α) (u : RatVec n) (f : α → RatVec n) :
    B.dot u (fun i => sumListRat (l.map fun a => f a i)) =
    sumListRat (l.map fun a => B.dot u (f a)) := by
  rw [B.dot_comm, B.dot_list_sum_left]
  exact sumListRat_map_congr l (fun a _ => B.dot_comm (f a) u)

theorem dot_fin_sum_left {m : Nat} (f : Fin m → RatVec n) (v : RatVec n) :
    B.dot (fun i => sumFinRat fun k => f k i) v = sumFinRat (fun k => B.dot (f k) v) :=
  B.dot_list_sum_left (List.finRange m) f v

theorem dot_fin_sum_right {m : Nat} (u : RatVec n) (f : Fin m → RatVec n) :
    B.dot u (fun i => sumFinRat fun k => f k i) = sumFinRat (fun k => B.dot u (f k)) :=
  B.dot_list_sum_right (List.finRange m) u f

/-- Standard Euclidean bilinear form on `RatVec n`. -/
def std (n : Nat) : SymBilin n where
  mat := fun i j => if i = j then 1 else 0
  symm := fun i j => by
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := fun heq => h heq.symm
      simp [h, h']
  posDef := fun v hv => by
    have hex : ∃ i, v i ≠ 0 :=
      Classical.byContradiction fun hall => hv (funext fun i =>
        Classical.byContradiction fun hne => hall ⟨i, hne⟩)
    obtain ⟨i₀, hi₀⟩ := hex
    have hdiag : normRatGram (fun i j => if i = j then (1 : Rat) else 0) v =
        sumFinRat (fun i => v i * v i) := by
      unfold normRatGram dotRatGram
      apply sumFinRat_congr; intro i
      rw [sumFinRat_congr (g := fun j => if i = j then v i * v j else 0) (fun j => by
        by_cases h : i = j <;> simp [h] <;> grind)]
      rw [sumFinRat_single_eq]
    rw [hdiag]
    have hge : v i₀ * v i₀ ≤ sumFinRat (fun i => v i * v i) := by
      have hsub : sumFinRat (fun i => (if i = i₀ then v i * v i else 0)) ≤
          sumFinRat (fun i => v i * v i) := by
        have hdiff : 0 ≤ sumFinRat (fun i => v i * v i - if i = i₀ then v i * v i else 0) :=
          sumFinRat_nonneg _ (fun i => by
            by_cases h : i = i₀
            · subst h; simp; grind
            · simp [h]; have := rat_sq_nonneg (v i); grind)
        rw [sumFinRat_sub] at hdiff; grind
      rw [sumFinRat_single] at hsub; exact hsub
    have hpos : 0 < v i₀ * v i₀ := rat_sq_pos hi₀
    grind

theorem std_dot {n : Nat} (u v : RatVec n) :
    (SymBilin.std n).dot u v = sumFinRat (fun i => u i * v i) := by
  unfold dot dotRatGram std
  apply sumFinRat_congr; intro i
  rw [sumFinRat_congr (g := fun j => if i = j then u i * v j else 0) (fun j => by
    by_cases h : i = j <;> simp [h] <;> grind)]
  rw [sumFinRat_single_eq]

/-- Lift a positive definite symmetric integer Gram matrix to `SymBilin n`. -/
def ofIntGram {n : Nat} (G : Fin n → Fin n → Int)
    (hsymm : ∀ i j, G i j = G j i)
    (hpos : ∀ v : IntVec n, v ≠ zeroInt n → 0 < normIntGram G v) : SymBilin n where
  mat := fun i j => (G i j : Rat)
  symm := fun i j => congrArg (fun z : Int => (z : Rat)) (hsymm i j)
  posDef := fun v hv => by
    obtain ⟨d, u, hdpos, hdu⟩ := clear_denoms v
    have hu_ne : u ≠ zeroInt n := by
      intro hu0
      rw [hu0, ofInt_zero] at hdu
      apply hv; funext i
      have hi := congrFun hdu i
      simp only [smulRat, zeroRat] at hi
      have hdnz : (d : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
      have : (d : Rat)⁻¹ * ((d : Rat) * v i) = (d : Rat)⁻¹ * 0 := congrArg ((d : Rat)⁻¹ * ·) hi
      rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hdnz, Rat.one_mul, Rat.mul_zero] at this
      exact this
    have hu_pos : 0 < normIntGram G u := hpos u hu_ne
    have hcast : normRatGram (fun i j => (G i j : Rat)) (ofInt u) = (normIntGram G u : Rat) := by
      unfold normRatGram dotRatGram normIntGram dotIntGram ofInt
      rw [sumFinInt_cast_rat]
      apply sumFinRat_congr; intro i
      rw [sumFinInt_cast_rat]
      apply sumFinRat_congr; intro j
      simp [Rat.intCast_mul]
    have hsmul : normRatGram (fun i j => (G i j : Rat)) (smulRat (d : Rat) v) =
        (d : Rat) * (d : Rat) * normRatGram (fun i j => (G i j : Rat)) v := by
      unfold normRatGram dotRatGram smulRat
      rw [← sumFinRat_mul_left]
      apply sumFinRat_congr; intro i
      rw [← sumFinRat_mul_left]
      apply sumFinRat_congr; intro j; grind
    rw [hdu, hcast] at hsmul
    have hposQ : (0 : Rat) < (normIntGram G u : Rat) := by
      have : ((0 : Int) : Rat) < (normIntGram G u : Rat) := Rat.intCast_lt_intCast.mpr hu_pos
      simpa using this
    have hd2pos : (0 : Rat) < (d : Rat) * (d : Rat) :=
      Rat.mul_pos (rat_natCast_pos hdpos) (rat_natCast_pos hdpos)
    have hdiv := rat_div_pos hposQ hd2pos
    have hdnz : (d : Rat) * (d : Rat) ≠ 0 := by grind
    rw [hsmul, Rat.mul_comm ((d : Rat) * (d : Rat)), rat_mul_div_cancel hdnz] at hdiv
    exact hdiv

theorem ofIntGram_dot {n : Nat} (G : Fin n → Fin n → Int)
    (hsymm : ∀ i j, G i j = G j i)
    (hpos : ∀ v : IntVec n, v ≠ zeroInt n → 0 < normIntGram G v)
    (u v : IntVec n) :
    (SymBilin.ofIntGram G hsymm hpos).dot (ofInt u) (ofInt v) = (dotIntGram G u v : Rat) := by
  unfold dot dotRatGram ofIntGram dotIntGram ofInt
  rw [sumFinInt_cast_rat]
  apply sumFinRat_congr; intro i
  rw [sumFinInt_cast_rat]
  apply sumFinRat_congr; intro j
  simp [Rat.intCast_mul]

end SymBilin

/-! ### Linear dependence bound on `RatVec n` (at most `n` linearly independent vectors) -/

def linCombRat {n m : Nat} (c : Fin m → Rat) (vs : Fin m → RatVec n) : RatVec n :=
  fun i => sumFinRat fun k => c k * vs k i

/-- Any `n + 1` vectors in `RatVec n` are linearly dependent over `Rat`. -/
theorem linear_dep_succ :
    ∀ (n : Nat) (vs : Fin (n + 1) → RatVec n),
      ∃ c : Fin (n + 1) → Rat, c ≠ zeroRat (n + 1) ∧ linCombRat c vs = zeroRat n := by
  intro n
  induction n with
  | zero =>
    intro vs
    refine ⟨fun _ => 1, ?_, ?_⟩
    · intro h
      have := congrFun h 0
      simp [zeroRat] at this
    · funext i; exact Fin.elim0 i
  | succ n ih =>
    intro vs
    by_cases hzero : ∀ k : Fin (n + 2), vs k 0 = 0
    · let vs' : Fin (n + 1) → RatVec n := fun k i => vs k.castSucc i.succ
      obtain ⟨c', hc'ne, hc'zero⟩ := ih vs'
      let c : Fin (n + 2) → Rat := fun k =>
        if h : k.val < n + 1 then c' ⟨k.val, h⟩ else 0
      refine ⟨c, ?_, ?_⟩
      · intro hc0
        apply hc'ne; funext k
        have hk := congrFun hc0 k.castSucc
        simp only [c, Fin.val_castSucc, k.isLt, dite_true, zeroRat] at hk
        exact hk
      · funext i
        refine Fin.cases ?_ (fun i' => ?_) i
        · simp only [linCombRat, zeroRat]
          exact sumFinRat_zero _ (fun k => by rw [hzero k]; grind)
        · simp only [linCombRat, zeroRat]
          rw [sumFinRat_succ_last]
          have h1 : sumFinRat (fun k : Fin (n + 1) => c k.castSucc * vs k.castSucc i'.succ) =
              sumFinRat (fun k : Fin (n + 1) => c' k * vs' k i') := by
            apply sumFinRat_congr; intro k
            simp [c, vs', k.isLt]
          have h2 : c (Fin.last (n + 1)) = 0 := by
            simp [c, Fin.last]
          rw [h1, h2]
          have h0 := congrFun hc'zero i'
          simp only [linCombRat, zeroRat] at h0
          rw [h0]; grind
    · have hex : ∃ p : Fin (n + 2), vs p 0 ≠ 0 :=
        Classical.byContradiction fun h => hzero fun k =>
          Classical.byContradiction fun hne => h ⟨k, hne⟩
      obtain ⟨p, hp⟩ := hex
      let vs' : Fin (n + 1) → RatVec n := fun k i =>
        vs (finSuccAbove p k) i.succ - (vs (finSuccAbove p k) 0 / vs p 0) * vs p i.succ
      obtain ⟨c', hc'ne, hc'zero⟩ := ih vs'
      let cp : Rat := -sumFinRat (fun k : Fin (n + 1) => c' k * (vs (finSuccAbove p k) 0 / vs p 0))
      let c : Fin (n + 2) → Rat := fun q =>
        if hq : q = p then cp
        else if hlt : q.val < p.val then c' ⟨q.val, by omega⟩
        else c' ⟨q.val - 1, by omega⟩
      have hc_p : c p = cp := by simp [c]
      have hc_above : ∀ k : Fin (n + 1), c (finSuccAbove p k) = c' k := by
        intro k
        have hne : finSuccAbove p k ≠ p := finSuccAbove_ne p k
        simp only [c, hne, dite_false]
        by_cases hk : k.val < p.val
        · have hval : (finSuccAbove p k).val = k.val := by simp [finSuccAbove, hk]
          rw [dif_pos (by omega)]
          congr 1; exact Fin.ext hval
        · have hval : (finSuccAbove p k).val = k.val + 1 := by simp [finSuccAbove, hk]
          rw [dif_neg (by omega)]
          congr 1; exact Fin.ext (by simp [hval])
      have hsplit_p : ∀ f : Fin (n + 2) → Rat,
          sumFinRat f = f p + sumFinRat (fun k : Fin (n + 1) => f (finSuccAbove p k)) := by
        intro f
        have hperm : (List.finRange (n + 2)).Perm
            (p :: (List.finRange (n + 1)).map (finSuccAbove p)) := by
          apply (List.perm_ext_iff_of_nodup (List.nodup_finRange _) ?_).mpr
          · intro q
            simp only [List.mem_finRange, List.mem_cons, List.mem_map, true_iff]
            by_cases hqp : q = p
            · exact Or.inl hqp
            · right
              by_cases hlt : q.val < p.val
              · refine ⟨⟨q.val, by omega⟩, trivial, ?_⟩
                apply Fin.ext; simp [finSuccAbove, hlt]
              · refine ⟨⟨q.val - 1, by omega⟩, trivial, ?_⟩
                apply Fin.ext
                have hne_val : q.val ≠ p.val := fun heq => hqp (Fin.ext heq)
                have hnotlt : ¬(q.val - 1 < p.val) := by omega
                simp [finSuccAbove, hnotlt]
                omega
          · rw [List.nodup_cons]
            refine ⟨?_, nodup_map_on (List.nodup_finRange _)
              (fun _ _ _ _ heq => finSuccAbove_inj p heq)⟩
            intro hmem
            obtain ⟨k, _, hk⟩ := List.mem_map.mp hmem
            exact finSuccAbove_ne p k hk
        unfold sumFinRat
        rw [sumListRat_perm (hperm.map f), List.map_cons, sumListRat_cons, List.map_map]
        rfl
      refine ⟨c, ?_, ?_⟩
      · intro hc0
        apply hc'ne; funext k
        have := congrFun hc0 (finSuccAbove p k)
        rw [hc_above k] at this
        exact this
      · funext i
        simp only [linCombRat, zeroRat]
        rw [hsplit_p, hc_p]
        have hsum_above : sumFinRat (fun k => c (finSuccAbove p k) * vs (finSuccAbove p k) i) =
            sumFinRat (fun k => c' k * vs (finSuccAbove p k) i) :=
          sumFinRat_congr (fun k => by rw [hc_above k])
        rw [hsum_above]
        refine Fin.cases ?_ (fun i' => ?_) i
        · simp only [cp]
          have h1 : (-sumFinRat fun k => c' k * (vs (finSuccAbove p k) 0 / vs p 0)) * vs p 0 =
              -(sumFinRat (fun k => c' k * (vs (finSuccAbove p k) 0 / vs p 0) * vs p 0)) := by
            rw [sumFinRat_mul_right]; grind
          rw [h1]
          have h2 : sumFinRat (fun k => c' k * (vs (finSuccAbove p k) 0 / vs p 0) * vs p 0) =
              sumFinRat (fun k => c' k * vs (finSuccAbove p k) 0) :=
            sumFinRat_congr (fun k => by rw [Rat.mul_assoc, rat_div_mul_cancel hp])
          rw [h2]; grind
        · have h0 := congrFun hc'zero i'
          simp only [linCombRat, vs', zeroRat] at h0
          have hrearr : sumFinRat (fun k => c' k * (vs (finSuccAbove p k) i'.succ -
              (vs (finSuccAbove p k) 0 / vs p 0) * vs p i'.succ)) =
              cp * vs p i'.succ + sumFinRat (fun k => c' k * vs (finSuccAbove p k) i'.succ) := by
            have h1 : sumFinRat (fun k => c' k * (vs (finSuccAbove p k) i'.succ -
                (vs (finSuccAbove p k) 0 / vs p 0) * vs p i'.succ)) =
                sumFinRat (fun k => c' k * vs (finSuccAbove p k) i'.succ) -
                sumFinRat (fun k => c' k * (vs (finSuccAbove p k) 0 / vs p 0) * vs p i'.succ) := by
              rw [← sumFinRat_sub]
              apply sumFinRat_congr; intro k; grind
            rw [h1, sumFinRat_mul_right]
            simp only [cp]; grind
          rw [← hrearr, h0]

/-! ### Orthogonal projection and Gram-Schmidt over `Rat` -/

def RatSubspace (n : Nat) := RatVec n → Prop

structure IsRatSubspace {n : Nat} (U : RatSubspace n) : Prop where
  zero_mem : U (zeroRat n)
  add_mem : ∀ {u v}, U u → U v → U (addRat u v)
  smul_mem : ∀ (c : Rat) {u}, U u → U (smulRat c u)

theorem IsRatSubspace.sub_mem {n : Nat} {U : RatSubspace n} (hU : IsRatSubspace U)
    {u v : RatVec n} (hu : U u) (hv : U v) : U (subRat u v) := by
  have : subRat u v = addRat u (smulRat (-1) v) := by funext i; simp [subRat, addRat, smulRat]; grind
  rw [this]; exact hU.add_mem hu (hU.smul_mem (-1) hv)

theorem IsRatSubspace.list_sum_mem {n : Nat} {α : Type _} {U : RatSubspace n}
    (hU : IsRatSubspace U) (l : List α) (f : α → RatVec n) (hf : ∀ a ∈ l, U (f a)) :
    U (fun i => sumListRat (l.map fun a => f a i)) := by
  induction l with
  | nil => exact hU.zero_mem
  | cons a l ih =>
    simp only [List.map_cons, sumListRat_cons]
    exact hU.add_mem (hf a (by simp)) (ih (fun b hb => hf b (by simp [hb])))

theorem IsRatSubspace.fin_sum_mem {n m : Nat} {U : RatSubspace n}
    (hU : IsRatSubspace U) (f : Fin m → RatVec n) (hf : ∀ k, U (f k)) :
    U (fun i => sumFinRat fun k => f k i) :=
  hU.list_sum_mem (List.finRange m) f (fun k _ => hf k)

/-- Orthogonal projection onto the span of a pairwise `B`-orthogonal list of nonzero vectors. -/
def projOrthList {n : Nat} (B : SymBilin n) (basis : List (RatVec n)) (x : RatVec n) : RatVec n :=
  fun i => sumListRat (basis.map fun u => (B.dot x u / B.qform u) * u i)

structure IsOrthList {n : Nat} (B : SymBilin n) (basis : List (RatVec n)) : Prop where
  nonzero : ∀ u ∈ basis, u ≠ zeroRat n
  orth : ∀ (i j : Fin basis.length), i ≠ j → B.dot (basis.get i) (basis.get j) = 0

theorem IsOrthList.dot_proj {n : Nat} {B : SymBilin n} {basis : List (RatVec n)}
    (hb : IsOrthList B basis) (x : RatVec n) (k : Fin basis.length) :
    B.dot (projOrthList B basis x) (basis.get k) = B.dot x (basis.get k) := by
  have hlen : ∀ (l : List (RatVec n)) (f : RatVec n → Rat),
      sumListRat (l.map f) = sumFinRat (fun j : Fin l.length => f (l.get j)) := by
    intro l f
    unfold sumFinRat
    congr 1
    have : l = (List.finRange l.length).map l.get := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2; simp
    conv => lhs; rw [this]
    rw [List.map_map]; rfl
  unfold projOrthList
  change B.dot (fun i => sumListRat (basis.map fun u => smulRat (B.dot x u / B.qform u) u i)) (basis.get k) = _
  rw [B.dot_list_sum_left (f := fun u => smulRat (B.dot x u / B.qform u) u)]
  rw [hlen basis (fun u => B.dot (smulRat (B.dot x u / B.qform u) u) (basis.get k))]
  rw [sumFinRat_congr (g := fun j : Fin basis.length =>
    if j = k then B.dot x (basis.get k) else 0) (fun j => by
    rw [B.dot_smul_left]
    by_cases hjk : j = k
    · subst hjk
      simp only [ite_true]
      have hne : basis.get j ≠ zeroRat n := hb.nonzero _ (List.get_mem basis j)
      have hpos : 0 < B.qform (basis.get j) := B.posDef _ hne
      have hnz : B.qform (basis.get j) ≠ 0 := by grind
      exact rat_div_mul_cancel hnz
    · simp only [hjk, ite_false, hb.orth j k hjk]; grind)]
  exact sumFinRat_single k _

theorem IsOrthList.length_le {n : Nat} {B : SymBilin n} {basis : List (RatVec n)}
    (hb : IsOrthList B basis) : basis.length ≤ n := by
  apply Classical.byContradiction
  intro hgt
  have hge : n + 1 ≤ basis.length := by omega
  let vs : Fin (n + 1) → RatVec n := fun k => basis.get ⟨k.val, by omega⟩
  obtain ⟨c, hcne, hc0⟩ := linear_dep_succ n vs
  have hex : ∃ k : Fin (n + 1), c k ≠ 0 :=
    Classical.byContradiction fun h => hcne (funext fun k =>
      Classical.byContradiction fun hne => h ⟨k, hne⟩)
  obtain ⟨k₀, hk₀⟩ := hex
  have hdot : B.dot (linCombRat c vs) (vs k₀) = 0 := by rw [hc0]; exact B.dot_zero_left _
  unfold linCombRat at hdot
  change B.dot (fun i => sumFinRat fun k => smulRat (c k) (vs k) i) (vs k₀) = 0 at hdot
  rw [B.dot_fin_sum_left (f := fun k => smulRat (c k) (vs k))] at hdot
  rw [sumFinRat_congr (g := fun k => if k = k₀ then c k₀ * B.qform (vs k₀) else 0) (fun k => by
    rw [B.dot_smul_left]
    by_cases h : k = k₀
    · subst h; simp [SymBilin.qform, SymBilin.dot, normRatGram]
    · have hne : (⟨k.val, by omega⟩ : Fin basis.length) ≠ ⟨k₀.val, by omega⟩ := by
        intro heq; apply h; exact Fin.ext (Fin.mk.inj heq)
      have horth := hb.orth _ _ hne
      simp only [h, ite_false]
      change c k * B.dot (basis.get ⟨k.val, by omega⟩) (basis.get ⟨k₀.val, by omega⟩) = 0
      rw [horth]; grind)] at hdot
  rw [sumFinRat_single] at hdot
  have hpos : 0 < B.qform (vs k₀) := B.posDef _ (hb.nonzero _ (List.get_mem basis _))
  have hnz : B.qform (vs k₀) ≠ 0 := by grind
  have : c k₀ = 0 := by
    have := congrArg (· / B.qform (vs k₀)) hdot
    rw [rat_mul_div_cancel hnz] at this
    grind
  exact hk₀ this

/-- Every rational subspace `U` of `RatVec n` has a finite `B`-orthogonal basis. -/
theorem exists_orth_basis {n : Nat} (B : SymBilin n) {U : RatSubspace n} (hU : IsRatSubspace U) :
    ∃ basis : List (RatVec n),
      IsOrthList B basis ∧
      (∀ u ∈ basis, U u) ∧
      (∀ x, U x → projOrthList B basis x = x) := by
  have extend : ∀ (rem : Nat) (basis : List (RatVec n)),
      IsOrthList B basis →
      (∀ u ∈ basis, U u) →
      basis.length + rem = n →
      ∃ b : List (RatVec n),
        IsOrthList B b ∧ (∀ u ∈ b, U u) ∧ (∀ x, U x → projOrthList B b x = x) := by
    intro rem
    induction rem with
    | zero =>
      intro basis hb hmem hlen
      refine ⟨basis, hb, hmem, fun x hx => ?_⟩
      apply Classical.byContradiction
      intro hne
      let u := subRat x (projOrthList B basis x)
      have hu_ne : u ≠ zeroRat n := by
        intro hu0; apply hne; funext i
        have := congrFun hu0 i; simp [u, subRat, zeroRat] at this; grind
      have hu_orth : ∀ k : Fin basis.length, B.dot u (basis.get k) = 0 := by
        intro k
        simp only [u]
        rw [B.dot_sub_left, hb.dot_proj x k]; grind
      have hb' : IsOrthList B (u :: basis) := by
        refine ⟨?_, ?_⟩
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact hu_ne
          · exact hb.nonzero w hw'
        · intro i j
          refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
          · intro hij; exact (hij rfl).elim
          · intro _; exact hu_orth j'
          · intro _; rw [B.dot_comm]; exact hu_orth i'
          · intro hij; exact hb.orth i' j' (fun h => hij (congrArg Fin.succ h))
      have hle := hb'.length_le
      simp only [List.length_cons] at hle
      omega
    | succ rem ih =>
      intro basis hb hmem hlen
      by_cases hdone : ∀ x, U x → projOrthList B basis x = x
      · exact ⟨basis, hb, hmem, hdone⟩
      · have hex : ∃ x, U x ∧ projOrthList B basis x ≠ x :=
          Classical.byContradiction fun h => hdone fun x hx =>
            Classical.byContradiction fun hne => h ⟨x, hx, hne⟩
        obtain ⟨x, hx, hne⟩ := hex
        let u := subRat x (projOrthList B basis x)
        have hu_ne : u ≠ zeroRat n := by
          intro hu0; apply hne; funext i
          have := congrFun hu0 i; simp [u, subRat, zeroRat] at this; grind
        have hproj_mem : U (projOrthList B basis x) :=
          hU.list_sum_mem basis (fun w => smulRat (B.dot x w / B.qform w) w)
            (fun w hw => hU.smul_mem _ (hmem w hw))
        have hu_mem : U u := hU.sub_mem hx hproj_mem
        have hu_orth : ∀ k : Fin basis.length, B.dot u (basis.get k) = 0 := by
          intro k
          simp only [u]
          rw [B.dot_sub_left, hb.dot_proj x k]; grind
        have hb' : IsOrthList B (u :: basis) := by
          refine ⟨?_, ?_⟩
          · intro w hw
            rcases List.mem_cons.mp hw with rfl | hw'
            · exact hu_ne
            · exact hb.nonzero w hw'
          · intro i j
            refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
            · intro hij; exact (hij rfl).elim
            · intro _; exact hu_orth j'
            · intro _; rw [B.dot_comm]; exact hu_orth i'
            · intro hij; exact hb.orth i' j' (fun h => hij (congrArg Fin.succ h))
        exact ih (u :: basis) hb'
          (fun w hw => by rcases List.mem_cons.mp hw with rfl | hw'; exact hu_mem; exact hmem w hw')
          (by simp only [List.length_cons]; omega)
  exact extend n [] ⟨(fun _ h => by cases h), (fun i => Fin.elim0 i)⟩ (fun _ h => by cases h) (by simp)

/-- Orthogonal projection of `x` onto any rational subspace `U` with respect to `B`. -/
noncomputable def projSubspace {n : Nat} (B : SymBilin n) {U : RatSubspace n}
    (hU : IsRatSubspace U) (x : RatVec n) : RatVec n :=
  projOrthList B (Classical.choose (exists_orth_basis B hU)) x

theorem projSubspace_mem {n : Nat} (B : SymBilin n) {U : RatSubspace n}
    (hU : IsRatSubspace U) (x : RatVec n) : U (projSubspace B hU x) := by
  unfold projSubspace projOrthList
  have hspec := Classical.choose_spec (exists_orth_basis B hU)
  exact hU.list_sum_mem _ (fun w => smulRat (B.dot x w / B.qform w) w)
    (fun w hw => hU.smul_mem _ (hspec.2.1 w hw))

theorem projSubspace_orth {n : Nat} (B : SymBilin n) {U : RatSubspace n}
    (hU : IsRatSubspace U) (x y : RatVec n) (hy : U y) :
    B.dot (subRat x (projSubspace B hU x)) y = 0 := by
  have hspec := Classical.choose_spec (exists_orth_basis B hU)
  let basis := Classical.choose (exists_orth_basis B hU)
  have hy_eq : projOrthList B basis y = y := hspec.2.2 y hy
  rw [← hy_eq]
  unfold projSubspace
  change B.dot (subRat x (projOrthList B basis x))
    (fun i => sumListRat (basis.map fun u => smulRat (B.dot y u / B.qform u) u i)) = 0
  rw [B.dot_list_sum_right (f := fun u => smulRat (B.dot y u / B.qform u) u)]
  apply sumListRat_map_zero
  intro u hu
  rw [B.dot_smul_right, B.dot_sub_left]
  obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hu
  rw [hspec.1.dot_proj x k]; grind

theorem projSubspace_eq_self {n : Nat} (B : SymBilin n) {U : RatSubspace n}
    (hU : IsRatSubspace U) {x : RatVec n} (hx : U x) :
    projSubspace B hU x = x :=
  (Classical.choose_spec (exists_orth_basis B hU)).2.2 x hx

theorem projSubspace_unique {n : Nat} (B : SymBilin n) {U : RatSubspace n}
    (hU : IsRatSubspace U) (x p : RatVec n)
    (hp : U p) (horth : ∀ y, U y → B.dot (subRat x p) y = 0) :
    p = projSubspace B hU x := by
  let q := projSubspace B hU x
  have hq : U q := projSubspace_mem B hU x
  have hdiff : U (subRat p q) := hU.sub_mem hp hq
  have h1 : B.dot (subRat x p) (subRat p q) = 0 := horth _ hdiff
  have h2 : B.dot (subRat x q) (subRat p q) = 0 := projSubspace_orth B hU x _ hdiff
  have hsub : subRat (subRat x q) (subRat x p) = subRat p q := by
    funext i; simp [subRat]; grind
  have h0 : B.qform (subRat p q) = 0 := by
    change B.dot (subRat p q) (subRat p q) = 0
    have hstep : B.dot (subRat (subRat x q) (subRat x p)) (subRat p q) = 0 := by
      rw [B.dot_sub_left, h2, h1]; grind
    rwa [hsub] at hstep
  have hz := (B.qform_eq_zero_iff _).mp h0
  funext i
  have hi := congrFun hz i
  simp [subRat, zeroRat] at hi; grind

theorem projSubspace_add {n : Nat} (B : SymBilin n) {U : RatSubspace n}
    (hU : IsRatSubspace U) (x y : RatVec n) :
    projSubspace B hU (addRat x y) = addRat (projSubspace B hU x) (projSubspace B hU y) := by
  symm
  apply projSubspace_unique B hU (addRat x y)
  · exact hU.add_mem (projSubspace_mem B hU x) (projSubspace_mem B hU y)
  · intro z hz
    have hrearr : subRat (addRat x y) (addRat (projSubspace B hU x) (projSubspace B hU y)) =
        addRat (subRat x (projSubspace B hU x)) (subRat y (projSubspace B hU y)) := by
      funext i; simp [addRat, subRat]; grind
    rw [hrearr, B.dot_add_left, projSubspace_orth B hU x z hz, projSubspace_orth B hU y z hz]
    grind

theorem projSubspace_smul {n : Nat} (B : SymBilin n) {U : RatSubspace n}
    (hU : IsRatSubspace U) (c : Rat) (x : RatVec n) :
    projSubspace B hU (smulRat c x) = smulRat c (projSubspace B hU x) := by
  symm
  apply projSubspace_unique B hU (smulRat c x)
  · exact hU.smul_mem c (projSubspace_mem B hU x)
  · intro z hz
    have hrearr : subRat (smulRat c x) (smulRat c (projSubspace B hU x)) =
        smulRat c (subRat x (projSubspace B hU x)) := by
      funext i; simp [smulRat, subRat]; grind
    rw [hrearr, B.dot_smul_left, projSubspace_orth B hU x z hz]; grind

theorem projSubspace_dot_self_adjoint {n : Nat} (B : SymBilin n) {U : RatSubspace n}
    (hU : IsRatSubspace U) (x y : RatVec n) :
    B.dot (projSubspace B hU x) y = B.dot x (projSubspace B hU y) := by
  have h1 : B.dot (subRat x (projSubspace B hU x)) (projSubspace B hU y) = 0 :=
    projSubspace_orth B hU x _ (projSubspace_mem B hU y)
  have h2 : B.dot (subRat y (projSubspace B hU y)) (projSubspace B hU x) = 0 :=
    projSubspace_orth B hU y _ (projSubspace_mem B hU x)
  rw [B.dot_sub_left] at h1 h2
  have hcomm1 : B.dot (projSubspace B hU x) y = B.dot y (projSubspace B hU x) := B.dot_comm _ _
  have hcomm2 : B.dot (projSubspace B hU x) (projSubspace B hU y) =
      B.dot (projSubspace B hU y) (projSubspace B hU x) := B.dot_comm _ _
  grind

theorem projSubspace_pythagoras {n : Nat} (B : SymBilin n) {U : RatSubspace n}
    (hU : IsRatSubspace U) (x : RatVec n) :
    B.qform x = B.qform (projSubspace B hU x) + B.qform (subRat x (projSubspace B hU x)) := by
  have hx : x = addRat (projSubspace B hU x) (subRat x (projSubspace B hU x)) := by
    funext i; simp [addRat, subRat]; grind
  have hq := congrArg B.qform hx
  rw [B.qform_add, B.dot_comm (projSubspace B hU x),
      projSubspace_orth B hU x _ (projSubspace_mem B hU x)] at hq
  grind

/-- If `w ∉ U`, there exists `ν` orthogonal to `U` with `B.dot ν w > 0`. -/
theorem exists_orth_witness {n : Nat} (B : SymBilin n) {U : RatSubspace n}
    (hU : IsRatSubspace U) {w : RatVec n} (hw : ¬U w) :
    ∃ ν : RatVec n, (∀ u, U u → B.dot ν u = 0) ∧ 0 < B.dot ν w := by
  let ν := subRat w (projSubspace B hU w)
  have hne : ν ≠ zeroRat n := by
    intro h0
    have heq : w = projSubspace B hU w := by
      funext i; have := congrFun h0 i; simp [ν, subRat, zeroRat] at this; grind
    rw [heq] at hw
    exact hw (projSubspace_mem B hU w)
  refine ⟨ν, fun u hu => projSubspace_orth B hU w u hu, ?_⟩
  have hdot : B.dot ν w = B.qform ν := by
    have hw_split : w = addRat (projSubspace B hU w) ν := by
      funext i; simp [ν, addRat, subRat]; grind
    have hd := congrArg (B.dot ν) hw_split
    rw [B.dot_add_right, projSubspace_orth B hU w _ (projSubspace_mem B hU w)] at hd
    unfold SymBilin.qform normRatGram SymBilin.dot at *; grind
  rw [hdot]
  exact B.posDef ν hne

/-- Full `B`-orthogonal basis of `RatVec n` (length `n`). -/
theorem exists_full_orth_basis {n : Nat} (B : SymBilin n) :
    ∃ (e : Fin n → RatVec n),
      (∀ i, 0 < B.qform (e i)) ∧
      (∀ i j, i ≠ j → B.dot (e i) (e j) = 0) ∧
      (∀ x : RatVec n, x = fun k => sumFinRat fun i => (B.dot x (e i) / B.qform (e i)) * e i k) := by
  have hU : IsRatSubspace (fun _ : RatVec n => True) :=
    ⟨trivial, fun _ _ => trivial, fun _ _ _ => trivial⟩
  obtain ⟨basis, hb, _, hproj⟩ := exists_orth_basis B hU
  have hlen : basis.length = n := by
    apply Nat.le_antisymm hb.length_le
    apply Classical.byContradiction
    intro hlt
    have hlt' : basis.length < n := by omega
    let coeff : Fin n → RatVec basis.length :=
      fun j k => B.dot (unitRat j) (basis.get k) / B.qform (basis.get k)
    let vs : Fin (basis.length + 1) → RatVec basis.length :=
      fun j => coeff ⟨j.val, by omega⟩
    obtain ⟨c, hcne, hc0⟩ := linear_dep_succ basis.length vs
    let w : RatVec n := fun i => if h : i.val < basis.length + 1 then c ⟨i.val, h⟩ else 0
    have hw_ne : w ≠ zeroRat n := by
      intro hw0; apply hcne; funext j
      have := congrFun hw0 ⟨j.val, by omega⟩
      simp [w, j.isLt, zeroRat] at this; exact this
    have hw_orth : ∀ k : Fin basis.length, B.dot w (basis.get k) = 0 := by
      intro k
      have hw_sum : w = fun i => sumFinRat (fun j : Fin (basis.length + 1) =>
          c j * unitRat ⟨j.val, by omega⟩ i) := by
        funext i
        by_cases hi : i.val < basis.length + 1
        · simp only [w, hi, dite_true]
          rw [sumFinRat_congr (g := fun j : Fin (basis.length + 1) =>
            if j = ⟨i.val, hi⟩ then c j else 0) (fun j => by
            unfold unitRat
            by_cases hj : j = ⟨i.val, hi⟩
            · subst hj; simp
            · have hne : i ≠ ⟨j.val, by omega⟩ := fun heq => hj (Fin.ext (by
                have := congrArg Fin.val heq; simp at this; simp [this]))
              simp [hj, hne])]
          exact (sumFinRat_single ⟨i.val, hi⟩ c).symm
        · simp only [w, hi, dite_false]
          symm
          apply sumFinRat_zero; intro j
          have hne : i ≠ ⟨j.val, by omega⟩ := fun heq => hi (by
            have := congrArg Fin.val heq; simp at this; omega)
          simp [unitRat, hne]
      rw [hw_sum]
      change B.dot (fun i => sumFinRat fun j => smulRat (c j) (unitRat ⟨j.val, by omega⟩) i) _ = 0
      rw [B.dot_fin_sum_left (f := fun j => smulRat (c j) (unitRat ⟨j.val, by omega⟩))]
      have hck := congrFun hc0 k
      simp only [linCombRat, vs, coeff, zeroRat] at hck
      have hmul := congrArg (· * B.qform (basis.get k)) hck
      rw [← sumFinRat_mul_right] at hmul
      have hpos : 0 < B.qform (basis.get k) := B.posDef _ (hb.nonzero _ (List.get_mem basis k))
      have hnz : B.qform (basis.get k) ≠ 0 := by grind
      have hsimp : sumFinRat (fun j : Fin (basis.length + 1) =>
          c j * (B.dot (unitRat ⟨j.val, by omega⟩) (basis.get k) / B.qform (basis.get k)) *
          B.qform (basis.get k)) =
          sumFinRat (fun j : Fin (basis.length + 1) =>
            B.dot (smulRat (c j) (unitRat ⟨j.val, by omega⟩)) (basis.get k)) := by
        apply sumFinRat_congr; intro j
        rw [B.dot_smul_left, Rat.mul_assoc, rat_div_mul_cancel hnz]
      rw [hsimp] at hmul
      grind
    have hw_proj : projOrthList B basis w = zeroRat n := by
      funext i; unfold projOrthList zeroRat
      apply sumListRat_map_zero; intro u hu
      obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hu
      rw [hw_orth k]; grind
    have := hproj w trivial
    rw [hw_proj] at this
    exact hw_ne this.symm
  let e : Fin n → RatVec n := fun i => basis.get ⟨i.val, by omega⟩
  refine ⟨e, fun i => B.posDef _ (hb.nonzero _ (List.get_mem basis _)),
    fun i j hij => hb.orth _ _ (fun h => hij (Fin.ext (Fin.mk.inj h))), fun x => ?_⟩
  have hx := (hproj x trivial).symm
  funext k
  have hxk := congrFun hx k
  rw [hxk]
  unfold projOrthList sumFinRat
  have hbl : basis = (List.finRange n).map e := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2; simp [e]
  conv => lhs; rw [hbl]
  rw [List.map_map]; rfl

theorem bilinear_diag_expand {n : Nat} (B : SymBilin n) (e : Fin n → RatVec n)
    (hpos : ∀ i, 0 < B.qform (e i))
    (hexp : ∀ x : RatVec n, x = fun k => sumFinRat fun i => (B.dot x (e i) / B.qform (e i)) * e i k)
    (x y : RatVec n) :
    B.dot x y = sumFinRat fun i => B.qform (e i) * (B.dot x (e i) / B.qform (e i)) * (B.dot y (e i) / B.qform (e i)) := by
  have hd := congrArg (fun v => B.dot v y) (hexp x)
  change B.dot x y = B.dot (fun k => sumFinRat fun i => smulRat (B.dot x (e i) / B.qform (e i)) (e i) k) y at hd
  rw [B.dot_fin_sum_left (f := fun i => smulRat (B.dot x (e i) / B.qform (e i)) (e i))] at hd
  rw [hd]
  apply sumFinRat_congr; intro i
  rw [B.dot_smul_left, B.dot_comm (e i) y]
  have hnz : B.qform (e i) ≠ 0 := by have := hpos i; grind
  have : B.qform (e i) * (B.dot y (e i) / B.qform (e i)) = B.dot y (e i) := by
    rw [Rat.mul_comm, rat_div_mul_cancel hnz]
  calc
    B.dot x (e i) / B.qform (e i) * B.dot y (e i)
        = B.dot x (e i) / B.qform (e i) * (B.qform (e i) * (B.dot y (e i) / B.qform (e i))) := by
          rw [this]
    _ = B.qform (e i) * (B.dot x (e i) / B.qform (e i)) * (B.dot y (e i) / B.qform (e i)) := by grind

/-! ### Subgroups of `IntVec m`, `Z`-bases, and Smith Diagonalization -/

structure IsIntSubgroup {m : Nat} (S : IntVec m → Prop) : Prop where
  zero_mem : S (zeroInt m)
  add_mem : ∀ {u v}, S u → S v → S (addInt u v)
  neg_mem : ∀ {u}, S u → S (negInt u)

theorem IsIntSubgroup.sub_mem {m : Nat} {S : IntVec m → Prop} (hS : IsIntSubgroup S)
    {u v : IntVec m} (hu : S u) (hv : S v) : S (subInt u v) := by
  have : subInt u v = addInt u (negInt v) := by funext i; simp [subInt, addInt, negInt]; omega
  rw [this]; exact hS.add_mem hu (hS.neg_mem hv)

theorem IsIntSubgroup.smul_mem {m : Nat} {S : IntVec m → Prop} (hS : IsIntSubgroup S)
    (c : Int) {u : IntVec m} (hu : S u) : S (smulInt c u) := by
  have hnat : ∀ k : Nat, S (smulInt (k : Int) u) := by
    intro k; induction k with
    | zero =>
      have : smulInt ((0 : Nat) : Int) u = zeroInt m := by funext i; simp [smulInt, zeroInt]
      rw [this]; exact hS.zero_mem
    | succ k ih =>
      have : smulInt (((k + 1 : Nat) : Int)) u = addInt (smulInt (k : Int) u) u := by
        funext i; simp only [smulInt, addInt]
        have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := rfl
        rw [hcast, Int.add_mul, Int.one_mul]
      rw [this]; exact hS.add_mem ih hu
  by_cases hc : 0 ≤ c
  · have : c = (c.toNat : Int) := by omega
    rw [this]; exact hnat c.toNat
  · have : smulInt c u = negInt (smulInt ((-c).toNat : Int) u) := by
      funext i; simp only [smulInt, negInt]
      have h1 : ((-c).toNat : Int) = -c := by omega
      rw [h1, Int.neg_mul, Int.neg_neg]
    rw [this]; exact hS.neg_mem (hnat (-c).toNat)

def linCombInt {m r : Nat} (c : IntVec r) (b : Fin r → IntVec m) : IntVec m :=
  fun i => sumFinInt fun k => c k * b k i

theorem IsIntSubgroup.linComb_mem {m r : Nat} {S : IntVec m → Prop} (hS : IsIntSubgroup S)
    (c : IntVec r) (b : Fin r → IntVec m) (hb : ∀ k, S (b k)) : S (linCombInt c b) := by
  have go : ∀ l : List (Fin r), S (fun i => sumListInt (l.map fun k => c k * b k i)) := by
    intro l; induction l with
    | nil => exact hS.zero_mem
    | cons a l ih =>
      simp only [List.map_cons, sumListInt_cons]
      exact hS.add_mem (hS.smul_mem (c a) (hb a)) ih
  exact go (List.finRange r)

/-- Every subgroup `S` of `IntVec m` has a free `Z`-basis of rank `r ≤ m`. -/
theorem exists_int_basis :
    ∀ (m : Nat) (S : IntVec m → Prop), IsIntSubgroup S →
      ∃ (r : Nat) (b : Fin r → IntVec m),
        r ≤ m ∧
        (∀ k, S (b k)) ∧
        (∀ v, S v ↔ ∃ c : IntVec r, v = linCombInt c b) ∧
        (∀ c₁ c₂ : IntVec r, linCombInt c₁ b = linCombInt c₂ b → c₁ = c₂) := by
  intro m
  induction m with
  | zero =>
    intro S hS
    refine ⟨0, Fin.elim0, Nat.le_refl 0, fun k => Fin.elim0 k, fun v => ?_, fun c₁ c₂ _ => funext fun i => Fin.elim0 i⟩
    constructor
    · intro _; exact ⟨Fin.elim0, funext fun i => Fin.elim0 i⟩
    · intro _; have : v = zeroInt 0 := funext fun i => Fin.elim0 i; rw [this]; exact hS.zero_mem
  | succ m ih =>
    intro S hS
    let lift0 : IntVec m → IntVec (m + 1) := fun w => Fin.cases 0 w
    let S₀ : IntVec m → Prop := fun w => S (lift0 w)
    have hS₀ : IsIntSubgroup S₀ := by
      refine ⟨?_, ?_, ?_⟩
      · have : lift0 (zeroInt m) = zeroInt (m + 1) := by
          funext i; refine Fin.cases rfl (fun _ => rfl) i
        simp only [S₀, this]; exact hS.zero_mem
      · intro u v hu hv
        have : lift0 (addInt u v) = addInt (lift0 u) (lift0 v) := by
          funext i; refine Fin.cases (by simp [lift0, addInt]) (fun _ => rfl) i
        simp only [S₀, this]; exact hS.add_mem hu hv
      · intro u hu
        have : lift0 (negInt u) = negInt (lift0 u) := by
          funext i; refine Fin.cases (by simp [lift0, negInt]) (fun _ => rfl) i
        simp only [S₀, this]; exact hS.neg_mem hu
    obtain ⟨r, b₀, hrle, hb₀mem, hb₀span, hb₀inj⟩ := ih S₀ hS₀
    by_cases hall0 : ∀ v, S v → v 0 = 0
    · let b : Fin r → IntVec (m + 1) := fun k => lift0 (b₀ k)
      refine ⟨r, b, by omega, fun k => hb₀mem k, fun v => ?_, ?_⟩
      · constructor
        · intro hv
          have hv0 : v 0 = 0 := hall0 v hv
          let w : IntVec m := fun i => v i.succ
          have hlift : lift0 w = v := by
            funext i; refine Fin.cases hv0.symm (fun _ => rfl) i
          have hw : S₀ w := by simp only [S₀, hlift]; exact hv
          obtain ⟨c, hc⟩ := (hb₀span w).mp hw
          refine ⟨c, ?_⟩
          funext i
          refine Fin.cases ?_ (fun i' => ?_) i
          · rw [hv0]; simp only [linCombInt, b, lift0]
            symm; exact sumFinInt_zero _ (fun k => by simp)
          · have hi := congrFun hc i'
            simpa [w, linCombInt, b, lift0] using hi
        · rintro ⟨c, rfl⟩
          exact hS.linComb_mem c b (fun k => hb₀mem k)
      · intro c₁ c₂ heq
        apply hb₀inj
        funext i
        have := congrFun heq i.succ
        simpa [linCombInt, b, lift0] using this
    · have hex : ∃ n : Nat, 0 < n ∧ ∃ v, S v ∧ v 0 = (n : Int) := by
        have hne : ∃ v, S v ∧ v 0 ≠ 0 :=
          Classical.byContradiction fun h => hall0 fun v hv =>
            Classical.byContradiction fun h0 => h ⟨v, hv, h0⟩
        obtain ⟨v, hv, hv0⟩ := hne
        by_cases hp : 0 < v 0
        · exact ⟨(v 0).toNat, by omega, v, hv, by omega⟩
        · exact ⟨(-v 0).toNat, by omega, negInt v, hS.neg_mem hv, by simp [negInt]; omega⟩
      obtain ⟨d, ⟨hd_pos, v₀, hv₀S, hv₀0⟩, hd_min⟩ := exists_min_nat _ hex
      have hd_dvd : ∀ v, S v → (d : Int) ∣ v 0 := by
        intro v hv
        let q := v 0 / (d : Int)
        let rem := v 0 % (d : Int)
        have hrem_nn : 0 ≤ rem := Int.emod_nonneg _ (by omega)
        have hrem_lt : rem < (d : Int) := Int.emod_lt_of_pos _ (by omega)
        have hdiv : (d : Int) * q + rem = v 0 := by
          have := Int.emod_def (v 0) (d : Int); dsimp [q, rem]; omega
        by_cases hrem0 : rem = 0
        · exact ⟨q, by omega⟩
        · exfalso
          let w := subInt v (smulInt q v₀)
          have hwS : S w := hS.sub_mem hv (hS.smul_mem q hv₀S)
          have hw0 : w 0 = rem := by
            simp only [w, subInt, smulInt, hv₀0]
            have : q * (d : Int) = (d : Int) * q := Int.mul_comm _ _
            omega
          exact hd_min rem.toNat (by omega) ⟨by omega, w, hwS, by omega⟩
      let b : Fin (r + 1) → IntVec (m + 1) := Fin.cases v₀ (fun k => lift0 (b₀ k))
      refine ⟨r + 1, b, by omega, ?_, fun v => ?_, ?_⟩
      · intro k; refine Fin.cases hv₀S (fun k' => hb₀mem k') k
      · constructor
        · intro hv
          obtain ⟨q, hq⟩ := hd_dvd v hv
          let u := subInt v (smulInt q v₀)
          have huS : S u := hS.sub_mem hv (hS.smul_mem q hv₀S)
          have hu0 : u 0 = 0 := by
            simp only [u, subInt, smulInt, hv₀0, hq]
            have : q * (d : Int) = (d : Int) * q := Int.mul_comm _ _
            omega
          let w : IntVec m := fun i => u i.succ
          have hlift : lift0 w = u := by
            funext i; refine Fin.cases hu0.symm (fun _ => rfl) i
          have hw : S₀ w := by simp only [S₀, hlift]; exact huS
          obtain ⟨c₀, hc₀⟩ := (hb₀span w).mp hw
          let c : IntVec (r + 1) := Fin.cases q c₀
          refine ⟨c, ?_⟩
          funext i
          simp only [linCombInt, sumFinInt_succ]
          refine Fin.cases ?_ (fun i' => ?_) i
          · simp only [c, b, lift0, Fin.cases_zero, Fin.cases_succ, hv₀0]
            have hz : sumFinInt (fun k : Fin r => c₀ k * (0 : Int)) = 0 :=
              sumFinInt_zero _ (fun _ => by omega)
            rw [hz, hq, Int.mul_comm]; omega
          · simp only [c, b, lift0, Fin.cases_zero, Fin.cases_succ]
            have hi := congrFun hc₀ i'
            simp only [w, u, subInt, smulInt, linCombInt] at hi
            omega
        · rintro ⟨c, rfl⟩
          exact hS.linComb_mem c b (fun k => Fin.cases hv₀S (fun k' => hb₀mem k') k)
      · intro c₁ c₂ heq
        have h0 := congrFun heq 0
        simp only [linCombInt, sumFinInt_succ, b, lift0, Fin.cases_zero, Fin.cases_succ, hv₀0] at h0
        have hz1 : sumFinInt (fun k : Fin r => c₁ k.succ * (0 : Int)) = 0 :=
          sumFinInt_zero _ (fun _ => by omega)
        have hz2 : sumFinInt (fun k : Fin r => c₂ k.succ * (0 : Int)) = 0 :=
          sumFinInt_zero _ (fun _ => by omega)
        rw [hz1, hz2] at h0
        have hc0 : c₁ 0 = c₂ 0 := by
          have : (c₁ 0 - c₂ 0) * (d : Int) = 0 := by
            rw [Int.sub_mul]; omega
          rcases Int.mul_eq_zero.mp this with h | h <;> omega
        have hrest : linCombInt (fun k => c₁ k.succ) b₀ = linCombInt (fun k => c₂ k.succ) b₀ := by
          funext i
          have hi := congrFun heq i.succ
          simp only [linCombInt, sumFinInt_succ, b, lift0, Fin.cases_zero, Fin.cases_succ, hc0] at hi
          change sumFinInt (fun k => c₁ k.succ * b₀ k i) = sumFinInt (fun k => c₂ k.succ * b₀ k i)
          omega
        have hsucc := hb₀inj _ _ hrest
        funext k
        refine Fin.cases hc0 (fun k' => congrFun hsucc k') k

/-- Any `Z`-linearly independent `r` vectors in `IntVec m` that span a finite-index subgroup have `r = m`. -/
theorem int_basis_full_rank {m r : Nat} {b : Fin r → IntVec m}
    (hr : r ≤ m)
    (hfull : ∃ k : Nat, 0 < k ∧ ∀ v : IntVec m, ∃ c : IntVec r, smulInt (k : Int) v = linCombInt c b) :
    r = m := by
  apply Nat.le_antisymm hr
  apply Classical.byContradiction
  intro hlt
  have hle : r + 1 ≤ m := by omega
  obtain ⟨k, hkpos, hspan⟩ := hfull
  let cj : Fin (r + 1) → RatVec r := fun j =>
    ofInt (Classical.choose (hspan (unitInt ⟨j.val, by omega⟩)))
  obtain ⟨a, hane, ha0⟩ := linear_dep_succ r cj
  have hcomb : ∀ i : Fin m, sumFinRat (fun j : Fin (r + 1) =>
      a j * ((k : Rat) * unitRat ⟨j.val, by omega⟩ i)) = 0 := by
    intro i
    have hstep : ∀ j : Fin (r + 1),
        (k : Rat) * unitRat ⟨j.val, by omega⟩ i =
        sumFinRat (fun t : Fin r => cj j t * (b t i : Rat)) := by
      intro j
      have hspec := Classical.choose_spec (hspan (unitInt ⟨j.val, by omega⟩))
      have hi := congrFun hspec i
      simp only [smulInt, linCombInt, unitInt] at hi
      have hq := congrArg (fun z : Int => (z : Rat)) hi
      rw [Rat.intCast_mul, sumFinInt_cast_rat] at hq
      have hunit : @Int.cast Rat _ (if i = ⟨j.val, by omega⟩ then (1 : Int) else 0) =
          unitRat ⟨j.val, by omega⟩ i := by
        unfold unitRat
        by_cases h : i = ⟨j.val, by omega⟩
        · rw [if_pos h, if_pos h]; rfl
        · rw [if_neg h, if_neg h]; rfl
      rw [hunit] at hq
      have hkcast : ((k : Int) : Rat) = (k : Rat) := rfl
      rw [hkcast] at hq
      simpa [cj, ofInt, Rat.intCast_mul] using hq
    rw [sumFinRat_congr (fun j => by rw [hstep j, ← sumFinRat_mul_left])]
    rw [sumFinRat_swap]
    apply sumFinRat_zero; intro t
    have hmul : sumFinRat (fun j => a j * (cj j t * (b t i : Rat))) =
        sumFinRat (fun j => a j * cj j t) * (b t i : Rat) := by
      rw [← sumFinRat_mul_right]
      apply sumFinRat_congr; intro j; grind
    rw [hmul]
    have ht := congrFun ha0 t
    simp only [linCombRat, zeroRat] at ht
    rw [ht]; grind
  apply hane; funext j
  have hi := hcomb ⟨j.val, by omega⟩
  rw [sumFinRat_congr (g := fun l : Fin (r + 1) => if l = j then a j * (k : Rat) else 0) (fun l => by
    unfold unitRat
    by_cases h : l = j
    · subst h; simp
    · have hne : (⟨j.val, by omega⟩ : Fin m) ≠ ⟨l.val, by omega⟩ := fun heq =>
        h (Fin.ext (by have := congrArg Fin.val heq; simp at this; omega))
      simp [h, hne])] at hi
  rw [sumFinRat_single] at hi
  have hknz : (k : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
  have := congrArg (· / (k : Rat)) hi
  rw [rat_mul_div_cancel hknz] at this
  have h0 : (0 : Rat) / (k : Rat) = 0 := by grind
  rw [h0] at this
  exact this

/-- Diagonal (Smith normal form) basis for any subgroup `H` of `IntVec σ`. -/
theorem diag_subgroup :
    ∀ (σ : Nat) (H : IntVec σ → Prop), IsIntSubgroup H →
      ∃ (u : Fin σ → IntVec σ) (coords : IntVec σ → IntVec σ)
        (r : Nat) (hr : r ≤ σ) (m : Fin r → Nat),
        (∀ a, 0 < m a) ∧
        (∀ v, v = linCombInt (coords v) u) ∧
        (∀ c, coords (linCombInt c u) = c) ∧
        (∀ v w, coords (addInt v w) = addInt (coords v) (coords w)) ∧
        (∀ h, H h ↔
          (∀ a : Fin r, (m a : Int) ∣ coords h ⟨a.val, by omega⟩) ∧
          (∀ a : Fin σ, r ≤ a.val → coords h a = 0)) := by
  intro σ
  induction σ with
  | zero =>
    intro H hH
    refine ⟨Fin.elim0, fun _ => Fin.elim0, 0, Nat.le_refl 0, Fin.elim0, fun a => Fin.elim0 a,
      fun _ => funext fun i => Fin.elim0 i, fun _ => funext fun i => Fin.elim0 i,
      fun _ _ => funext fun i => Fin.elim0 i, fun h => ?_⟩
    constructor
    · intro _; exact ⟨fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩
    · intro _; have : h = zeroInt 0 := funext fun i => Fin.elim0 i; rw [this]; exact hH.zero_mem
  | succ σ ih =>
    intro H hH
    by_cases htriv : ∀ h, H h → h = zeroInt (σ + 1)
    · refine ⟨unitInt, id, 0, Nat.zero_le _, Fin.elim0, fun a => Fin.elim0 a, ?_, ?_, fun _ _ => rfl, fun h => ?_⟩
      · intro v; funext i; simp only [linCombInt, id, unitInt]
        rw [sumFinInt_congr (g := fun k => if k = i then v i else 0) (fun k => by
          by_cases hk : k = i
          · subst hk; simp
          · have hne : i ≠ k := fun heq => hk heq.symm
            simp [hk, hne])]
        rw [sumFinInt_single]
      · intro c; funext i; simp only [id, linCombInt, unitInt]
        rw [sumFinInt_congr (g := fun k => if k = i then c i else 0) (fun k => by
          by_cases hk : k = i
          · subst hk; simp
          · have hne : i ≠ k := fun heq => hk heq.symm
            simp [hk, hne])]
        rw [sumFinInt_single]
      · constructor
        · intro hh; rw [htriv h hh]; exact ⟨fun a => Fin.elim0 a, fun _ _ => rfl⟩
        · intro ⟨_, hz⟩
          have : h = zeroInt (σ + 1) := funext fun i => hz i (Nat.zero_le _)
          rw [this]; exact hH.zero_mem
    · let evalLin (a v : IntVec (σ + 1)) : Int := sumFinInt fun i => a i * v i
      have heval_add : ∀ a u v, evalLin a (addInt u v) = evalLin a u + evalLin a v := by
        intro a u v; unfold evalLin addInt
        rw [← sumFinInt_add]; apply sumFinInt_congr; intro i; exact Int.mul_add _ _ _
      have heval_sub : ∀ a u v, evalLin a (subInt u v) = evalLin a u - evalLin a v := by
        intro a u v; unfold evalLin subInt
        rw [← sumFinInt_sub]; apply sumFinInt_congr; intro i; exact Int.mul_sub _ _ _
      have heval_smul : ∀ a c v, evalLin a (smulInt c v) = c * evalLin a v := by
        intro a c v; unfold evalLin smulInt
        rw [← sumFinInt_mul_left]; apply sumFinInt_congr; intro i
        rw [← Int.mul_assoc, Int.mul_comm (a i) c, Int.mul_assoc]
      have heval_lin_sub : ∀ a b v, evalLin (subInt a b) v = evalLin a v - evalLin b v := by
        intro a b v; unfold evalLin subInt
        rw [← sumFinInt_sub]; apply sumFinInt_congr; intro i; exact Int.sub_mul _ _ _
      have heval_lin_smul : ∀ c a v, evalLin (smulInt c a) v = c * evalLin a v := by
        intro c a v; unfold evalLin smulInt
        rw [← sumFinInt_mul_left]; apply sumFinInt_congr; intro i; exact Int.mul_assoc _ _ _
      have hex : ∃ d : Nat, 0 < d ∧ ∃ (a h : IntVec (σ + 1)), H h ∧ evalLin a h = (d : Int) := by
        have hne : ∃ h, H h ∧ h ≠ zeroInt (σ + 1) :=
          Classical.byContradiction fun hk => htriv fun h hh =>
            Classical.byContradiction fun h0 => hk ⟨h, hh, h0⟩
        obtain ⟨h, hh, hne⟩ := hne
        have hi : ∃ i, h i ≠ 0 :=
          Classical.byContradiction fun hk => hne (funext fun i =>
            Classical.byContradiction fun h0 => hk ⟨i, h0⟩)
        obtain ⟨i, hi⟩ := hi
        by_cases hp : 0 < h i
        · refine ⟨(h i).toNat, by omega, unitInt i, h, hh, ?_⟩
          unfold evalLin unitInt
          rw [sumFinInt_congr (g := fun j => if j = i then h i else 0) (fun j => by
            by_cases hj : j = i <;> simp [hj])]
          rw [sumFinInt_single]; omega
        · refine ⟨(-h i).toNat, by omega, negInt (unitInt i), h, hh, ?_⟩
          unfold evalLin negInt unitInt
          rw [sumFinInt_congr (g := fun j => if j = i then -h i else 0) (fun j => by
            by_cases hj : j = i <;> simp [hj])]
          rw [sumFinInt_single]; omega
      obtain ⟨d, ⟨hd_pos, a₀, h₀, hh₀, ha₀h₀⟩, hd_min⟩ := exists_min_nat _ hex
      have hd_dvd_H : ∀ h, H h → (d : Int) ∣ evalLin a₀ h := by
        intro h hh
        let q := evalLin a₀ h / (d : Int)
        let rem := evalLin a₀ h % (d : Int)
        have hrem_nn : 0 ≤ rem := Int.emod_nonneg _ (by omega)
        have hrem_lt : rem < (d : Int) := Int.emod_lt_of_pos _ (by omega)
        have hdiv : (d : Int) * q + rem = evalLin a₀ h := by
          have := Int.emod_def (evalLin a₀ h) (d : Int); dsimp [q, rem]; omega
        by_cases hr0 : rem = 0
        · exact ⟨q, by omega⟩
        · exfalso
          let h' := subInt h (smulInt q h₀)
          have hh' : H h' := hH.sub_mem hh (hH.smul_mem q hh₀)
          have hev : evalLin a₀ h' = rem := by
            rw [heval_sub, heval_smul, ha₀h₀]
            have : q * (d : Int) = (d : Int) * q := Int.mul_comm _ _
            omega
          exact hd_min rem.toNat (by omega) ⟨by omega, a₀, h', hh', by omega⟩
      have hd_dvd_a : ∀ a : IntVec (σ + 1), (d : Int) ∣ evalLin a h₀ := by
        intro a
        let q := evalLin a h₀ / (d : Int)
        let rem := evalLin a h₀ % (d : Int)
        have hrem_nn : 0 ≤ rem := Int.emod_nonneg _ (by omega)
        have hrem_lt : rem < (d : Int) := Int.emod_lt_of_pos _ (by omega)
        have hdiv : (d : Int) * q + rem = evalLin a h₀ := by
          have := Int.emod_def (evalLin a h₀) (d : Int); dsimp [q, rem]; omega
        by_cases hr0 : rem = 0
        · exact ⟨q, by omega⟩
        · exfalso
          let a' := subInt a (smulInt q a₀)
          have hev : evalLin a' h₀ = rem := by
            rw [heval_lin_sub, heval_lin_smul, ha₀h₀]
            have : q * (d : Int) = (d : Int) * q := Int.mul_comm _ _
            omega
          exact hd_min rem.toNat (by omega) ⟨by omega, a', h₀, hh₀, by omega⟩
      let u₀ : IntVec (σ + 1) := fun i => h₀ i / (d : Int)
      have hu₀_mul : smulInt (d : Int) u₀ = h₀ := by
        funext i; simp only [smulInt, u₀]
        have hdvd : (d : Int) ∣ h₀ i := by
          have := hd_dvd_a (unitInt i)
          unfold evalLin unitInt at this
          rw [sumFinInt_congr (g := fun j => if j = i then h₀ i else 0) (fun j => by
            by_cases hj : j = i <;> simp [hj])] at this
          rw [sumFinInt_single] at this
          exact this
        exact Int.mul_ediv_cancel' hdvd
      have ha₀u₀ : evalLin a₀ u₀ = 1 := by
        have h1 : (d : Int) * evalLin a₀ u₀ = (d : Int) := by
          rw [← heval_smul, hu₀_mul, ha₀h₀]
        have : (d : Int) * (evalLin a₀ u₀ - 1) = 0 := by
          rw [Int.mul_sub, Int.mul_one]; omega
        rcases Int.mul_eq_zero.mp this with h | h <;> omega
      let K : IntVec (σ + 1) → Prop := fun v => evalLin a₀ v = 0
      have hK : IsIntSubgroup K := by
        refine ⟨?_, ?_, ?_⟩
        · unfold K evalLin zeroInt; exact sumFinInt_zero _ (fun _ => by omega)
        · intro u v hu hv; unfold K at *; rw [heval_add, hu, hv]; omega
        · intro u hu; unfold K at *
          have : negInt u = smulInt (-1) u := by funext i; simp [negInt, smulInt]
          rw [this, heval_smul, hu]; omega
      obtain ⟨rk, bk, hrkle, hbkmem, hbkspan, hbkinj⟩ := exists_int_basis (σ + 1) K hK
      let fullB : Fin (rk + 1) → IntVec (σ + 1) := Fin.cases u₀ bk
      have hfull_span : ∀ v : IntVec (σ + 1), ∃ c : IntVec (rk + 1), v = linCombInt c fullB := by
        intro v
        let q := evalLin a₀ v
        let w := subInt v (smulInt q u₀)
        have hwK : K w := by unfold K; rw [heval_sub, heval_smul, ha₀u₀]; omega
        obtain ⟨c', hc'⟩ := (hbkspan w).mp hwK
        refine ⟨Fin.cases q c', ?_⟩
        funext i
        simp only [linCombInt, sumFinInt_succ, fullB, Fin.cases_zero, Fin.cases_succ]
        have hi := congrFun hc' i
        simp only [w, subInt, smulInt, linCombInt] at hi
        omega
      have hfull_inj : ∀ c₁ c₂ : IntVec (rk + 1),
          linCombInt c₁ fullB = linCombInt c₂ fullB → c₁ = c₂ := by
        intro c₁ c₂ heq
        have heval_comb : ∀ c : IntVec (rk + 1), evalLin a₀ (linCombInt c fullB) = c 0 := by
          intro c
          have hsplit : linCombInt c fullB =
              addInt (smulInt (c 0) u₀) (linCombInt (fun k => c k.succ) bk) := by
            funext i; simp [linCombInt, sumFinInt_succ, fullB, addInt, smulInt]
          rw [hsplit, heval_add, heval_smul, ha₀u₀]
          have hmem : K (linCombInt (fun k => c k.succ) bk) := hK.linComb_mem _ bk hbkmem
          unfold K at hmem; omega
        have hc0 : c₁ 0 = c₂ 0 := by
          rw [← heval_comb c₁, ← heval_comb c₂, heq]
        have hrest : linCombInt (fun k => c₁ k.succ) bk = linCombInt (fun k => c₂ k.succ) bk := by
          funext i
          have hi := congrFun heq i
          simp only [linCombInt, sumFinInt_succ, fullB, Fin.cases_zero, Fin.cases_succ, hc0] at hi
          change sumFinInt (fun k => c₁ k.succ * bk k i) = sumFinInt (fun k => c₂ k.succ * bk k i)
          omega
        have hs := hbkinj _ _ hrest
        funext k; refine Fin.cases hc0 (fun k' => congrFun hs k') k
      have hrk_eq : rk = σ := by
        have hrk_le : rk + 1 ≤ σ + 1 := by
          apply Classical.byContradiction
          intro hgt
          let vs : Fin (σ + 2) → RatVec (σ + 1) := fun j => ofInt (fullB ⟨j.val, by omega⟩)
          obtain ⟨c, hcne, hc0⟩ := linear_dep_succ (σ + 1) vs
          obtain ⟨den, cZ, hdenpos, hcden⟩ := clear_denoms c
          have hcZ_ne : cZ ≠ zeroInt (σ + 2) := by
            intro h0; rw [h0, ofInt_zero] at hcden
            apply hcne; funext j
            have hj := congrFun hcden j; simp [smulRat, zeroRat] at hj
            have hdnz : (den : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
            have := congrArg ((den : Rat)⁻¹ * ·) hj
            rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hdnz, Rat.one_mul, Rat.mul_zero] at this
            exact this
          let cFull : IntVec (rk + 1) := fun j => if h : j.val < σ + 2 then cZ ⟨j.val, h⟩ else 0
          have hcFull_zero : linCombInt cFull fullB = linCombInt (zeroInt (rk + 1)) fullB := by
            funext i
            have hz : linCombInt (zeroInt (rk + 1)) fullB i = 0 :=
              sumFinInt_zero _ (fun _ => by simp [zeroInt])
            rw [hz]
            apply Rat.intCast_inj.mp
            simp only [linCombInt, sumFinInt_cast_rat, Rat.intCast_mul]
            have hcut : sumFinRat (fun j : Fin (rk + 1) => (cFull j : Rat) * (fullB j i : Rat)) =
                sumFinRat (fun j : Fin (σ + 2) => (cZ j : Rat) * (fullB ⟨j.val, by omega⟩ i : Rat)) := by
              have go : ∀ (A B : Nat) (hAB : A ≤ B) (f : Fin B → Rat),
                  (∀ j : Fin B, A ≤ j.val → f j = 0) →
                  sumFinRat f = sumFinRat (fun j : Fin A => f ⟨j.val, by omega⟩) := by
                intro A B
                induction B with
                | zero =>
                  intro hAB f _
                  have hA0 : A = 0 := by omega
                  subst hA0; rfl
                | succ B ihB =>
                  intro hAB f hf0
                  by_cases hEq : A = B + 1
                  · subst hEq; rfl
                  · have hle' : A ≤ B := by omega
                    rw [sumFinRat_succ_last, hf0 (Fin.last B) (by simp [Fin.last]; omega)]
                    have hrec := ihB hle' (fun j => f j.castSucc) (fun j hj => hf0 j.castSucc hj)
                    rw [hrec]; grind
              rw [go (σ + 2) (rk + 1) (by omega) _ (fun j hj => by
                have : ¬(j.val < σ + 2) := by omega
                simp [cFull, this])]
              apply sumFinRat_congr; intro j
              simp [cFull, j.isLt]
            rw [hcut]
            have hi0 := congrFun hc0 i
            simp only [linCombRat, vs, ofInt, zeroRat] at hi0
            have hmul := congrArg ((den : Rat) * ·) hi0
            rw [← sumFinRat_mul_left] at hmul
            have hcongr : sumFinRat (fun j : Fin (σ + 2) =>
                (den : Rat) * (c j * (fullB ⟨j.val, by omega⟩ i : Rat))) =
                sumFinRat (fun j : Fin (σ + 2) => (cZ j : Rat) * (fullB ⟨j.val, by omega⟩ i : Rat)) := by
              apply sumFinRat_congr; intro j
              have hj := congrFun hcden j
              simp only [smulRat, ofInt] at hj
              rw [← Rat.mul_assoc, hj]
            rw [hcongr] at hmul
            have hz0 : (den : Rat) * 0 = ((0 : Int) : Rat) := by grind
            rw [hz0] at hmul
            exact hmul
          have hc0' := hfull_inj _ _ hcFull_zero
          apply hcZ_ne; funext j
          have := congrFun hc0' ⟨j.val, by omega⟩
          simp [cFull, j.isLt, zeroInt] at this; exact this
        have hfull_eq := int_basis_full_rank hrk_le ⟨1, Nat.one_pos, fun v => by
          obtain ⟨c, hc⟩ := hfull_span v
          refine ⟨c, ?_⟩
          have : smulInt ((1 : Nat) : Int) v = v := by funext i; simp [smulInt]
          rw [this]; exact hc⟩
        omega
      subst rk
      let H' : IntVec σ → Prop := fun c => H (linCombInt c bk)
      have hH' : IsIntSubgroup H' := by
        refine ⟨?_, ?_, ?_⟩
        · unfold H'
          have : linCombInt (zeroInt σ) bk = zeroInt (σ + 1) := by
            funext i; exact sumFinInt_zero _ (fun _ => by simp [zeroInt])
          rw [this]; exact hH.zero_mem
        · intro c₁ c₂ h₁ h₂; unfold H' at *
          have : linCombInt (addInt c₁ c₂) bk = addInt (linCombInt c₁ bk) (linCombInt c₂ bk) := by
            funext i; unfold linCombInt addInt
            rw [← sumFinInt_add]; apply sumFinInt_congr; intro k; exact Int.add_mul _ _ _
          rw [this]; exact hH.add_mem h₁ h₂
        · intro c hc; unfold H' at *
          have : linCombInt (negInt c) bk = negInt (linCombInt c bk) := by
            funext i; unfold linCombInt negInt
            rw [← sumFinInt_neg]; apply sumFinInt_congr; intro k; exact Int.neg_mul _ _
          rw [this]; exact hH.neg_mem hc
      obtain ⟨u', coords', r', hr'le, m', hm'pos, hu'span, hu'coords, hu'add, hH'iff⟩ := ih H' hH'
      let u : Fin (σ + 1) → IntVec (σ + 1) := Fin.cases u₀ (fun k => linCombInt (u' k) bk)
      let getCK (v : IntVec (σ + 1)) : IntVec σ :=
        Classical.choose ((hbkspan (subInt v (smulInt (evalLin a₀ v) u₀))).mp (by
          unfold K; rw [heval_sub, heval_smul, ha₀u₀]; omega))
      have hgetCK : ∀ v, subInt v (smulInt (evalLin a₀ v) u₀) = linCombInt (getCK v) bk := fun v =>
        Classical.choose_spec ((hbkspan (subInt v (smulInt (evalLin a₀ v) u₀))).mp (by
          unfold K; rw [heval_sub, heval_smul, ha₀u₀]; omega))
      let coords : IntVec (σ + 1) → IntVec (σ + 1) := fun v =>
        Fin.cases (evalLin a₀ v) (coords' (getCK v))
      let m : Fin (r' + 1) → Nat := Fin.cases d m'
      have hlin_u : ∀ c : IntVec (σ + 1),
          linCombInt c u = addInt (smulInt (c 0) u₀) (linCombInt (linCombInt (fun k => c k.succ) u') bk) := by
        intro c; funext i
        simp only [linCombInt, sumFinInt_succ, u, Fin.cases_zero, Fin.cases_succ, addInt, smulInt]
        congr 1
        rw [sumFinInt_congr (fun k => by rw [← sumFinInt_mul_left])]
        rw [sumFinInt_swap]
        apply sumFinInt_congr; intro j
        rw [← sumFinInt_mul_right]
        apply sumFinInt_congr; intro k; exact (Int.mul_assoc _ _ _).symm
      refine ⟨u, coords, r' + 1, by omega, m, ?_, ?_, ?_, ?_, ?_⟩
      · intro a; refine Fin.cases hd_pos hm'pos a
      · intro v
        rw [hlin_u]
        simp only [coords, Fin.cases_zero, Fin.cases_succ]
        rw [← hu'span (getCK v), ← hgetCK v]
        funext i; simp [addInt, subInt, smulInt]; omega
      · intro c
        let v := linCombInt c u
        have hv0 : evalLin a₀ v = c 0 := by
          simp only [v, hlin_u]
          rw [heval_add, heval_smul, ha₀u₀]
          have hmem : K (linCombInt (linCombInt (fun k => c k.succ) u') bk) :=
            hK.linComb_mem _ bk hbkmem
          unfold K at hmem; omega
        have hck : getCK v = linCombInt (fun k => c k.succ) u' := by
          apply hbkinj
          rw [← hgetCK v, hv0]
          simp only [v, hlin_u]
          funext i; simp [addInt, subInt, smulInt]; omega
        funext k
        refine Fin.cases ?_ (fun k' => ?_) k
        · simp [coords, v, hv0]
        · simp [coords, v, hck, hu'coords]
      · intro v w
        have hck_add : getCK (addInt v w) = addInt (getCK v) (getCK w) := by
          apply hbkinj
          rw [← hgetCK (addInt v w)]
          have hcomb_add : linCombInt (addInt (getCK v) (getCK w)) bk =
              addInt (linCombInt (getCK v) bk) (linCombInt (getCK w) bk) := by
            funext i; unfold linCombInt addInt
            rw [← sumFinInt_add]; apply sumFinInt_congr; intro k; exact Int.add_mul _ _ _
          rw [hcomb_add, ← hgetCK v, ← hgetCK w, heval_add]
          funext i; simp only [addInt, subInt, smulInt]
          rw [Int.add_mul]; omega
        funext k
        refine Fin.cases ?_ (fun k' => ?_) k
        · simp [coords, addInt, heval_add]
        · simp [coords, addInt, hck_add, hu'add]
      · intro h
        constructor
        · intro hh
          have hd0 : (d : Int) ∣ evalLin a₀ h := hd_dvd_H h hh
          obtain ⟨q, hq⟩ := hd0
          have hwH : H (subInt h (smulInt (evalLin a₀ h) u₀)) := by
            have heq : smulInt (evalLin a₀ h) u₀ = smulInt q h₀ := by
              rw [← hu₀_mul]; funext i; simp only [smulInt, hq]
              rw [Int.mul_comm (d : Int) q, Int.mul_assoc]
            rw [heq]; exact hH.sub_mem hh (hH.smul_mem q hh₀)
          have hckH' : H' (getCK h) := by
            unfold H'; rw [← hgetCK h]; exact hwH
          obtain ⟨h1, h2⟩ := (hH'iff (getCK h)).mp hckH'
          refine ⟨fun a => ?_, fun a ha => ?_⟩
          · refine Fin.cases ?_ (fun a' => ?_) a
            · simpa [m, coords] using hd_dvd_H h hh
            · simpa [m, coords] using h1 a'
          · refine Fin.cases (fun ha0 => by simp at ha0) (fun a' ha' => ?_) a ha
            have hle : r' ≤ a'.val := by simp at ha'; omega
            simpa [coords] using h2 a' hle
        · rintro ⟨h1, h2⟩
          have hd0 : (d : Int) ∣ evalLin a₀ h := by
            simpa [m, coords] using h1 0
          obtain ⟨q, hq⟩ := hd0
          have hckH' : H' (getCK h) := by
            rw [hH'iff]
            refine ⟨fun a' => ?_, fun a' ha' => ?_⟩
            · simpa [m, coords] using h1 a'.succ
            · simpa [coords] using h2 a'.succ (by simp; omega)
          unfold H' at hckH'
          rw [← hgetCK h] at hckH'
          have heq : h = addInt (subInt h (smulInt (evalLin a₀ h) u₀)) (smulInt q h₀) := by
            rw [← hu₀_mul]; funext i; simp only [addInt, subInt, smulInt, hq]
            have : (d : Int) * q * u₀ i = q * ((d : Int) * u₀ i) := by
              rw [Int.mul_comm (d : Int) q, Int.mul_assoc]
            omega
          rw [heq]
          exact hH.add_mem hckH' (hH.smul_mem q hh₀)

end FJ.Lattices.LongShadows
