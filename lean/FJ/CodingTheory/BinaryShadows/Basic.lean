/-!
Binary words and finite counting. Only Lean's implicit import of Init is used.
-/
namespace FJ.BinaryShadows

open Classical
noncomputable section

abbrev Word (n : Nat) := Fin n → Bool
abbrev Code (n : Nat) := Word n → Prop

variable {n : Nat}

def plus (x y : Word n) : Word n := fun i => x i ^^ y i
infixl:65 " ⊞ " => plus

def zero (n : Nat) : Word n := fun _ => false
def one (n : Nat) : Word n := fun _ => true
def unit (i : Fin n) : Word n := fun j => decide (i = j)

def indices (p : Fin n → Prop) : List (Fin n) :=
  (List.finRange n).filter (fun i => decide (p i))

def size (p : Fin n → Prop) : Nat := (indices p).length

def weight (x : Word n) := size (fun i => x i = true)

@[simp] theorem mem_indices {p : Fin n → Prop} {i : Fin n} :
    i ∈ indices p ↔ p i := by
  simp [indices, List.mem_finRange]

theorem nodup_indices (p : Fin n → Prop) : (indices p).Nodup :=
  List.Pairwise.filter _ (List.nodup_finRange n)

theorem size_mono {p q : Fin n → Prop} (h : ∀ i, p i → q i) : size p ≤ size q := by
  exact (nodup_indices p).length_le_of_subset (by
    intro i hi
    exact mem_indices.mpr (h i (mem_indices.mp hi)))

theorem size_eq {p q : Fin n → Prop} (h : ∀ i, p i ↔ q i) : size p = size q := by
  rw [show p = q from funext fun i => propext (h i)]

theorem size_pos {p : Fin n → Prop} : 0 < size p ↔ ∃ i, p i := by
  simp [size, indices, ← List.countP_eq_length_filter, List.countP_pos_iff,
    List.mem_finRange]

theorem size_empty {p : Fin n → Prop} (h : ∀ i, ¬p i) : size p = 0 := by
  exact Nat.eq_zero_of_not_pos fun hp => (size_pos.mp hp).elim fun i hi => h i hi

theorem size_all : size (fun _ : Fin n => True) = n := by
  rw [size, indices, ← List.countP_eq_length_filter]
  exact (List.countP_eq_length.mpr (by simp)).trans List.length_finRange

theorem size_single (i : Fin n) : size (fun j => j = i) = 1 := by
  have h : (indices fun j => j = i) = [i] := by
    have nd := nodup_indices (fun j => j = i)
    have hm : ∀ j, j ∈ indices (fun j => j = i) ↔ j = i := fun _ => mem_indices
    generalize indices (fun j => j = i) = l at *
    cases l with
    | nil => simp at hm
    | cons j l =>
      have e := (hm j).mp (by simp)
      subst j
      cases l with
      | nil => rfl
      | cons a l =>
        have ha := (hm a).mp (by simp)
        subst a
        simp at nd
  exact congrArg List.length h

theorem size_split {p q r : Fin n → Prop}
    (hu : ∀ i, r i ↔ p i ∨ q i) (hd : ∀ i, p i → ¬q i) :
    size r = size p + size q := by
  simp only [size, indices, ← List.countP_eq_length_filter]
  induction List.finRange n with
  | nil => rfl
  | cons i l ih =>
    simp only [List.countP_cons, decide_eq_true_eq]
    rw [ih, hu i]
    by_cases h : p i
    · simp [h, hd i h]; omega
    · simp [h]; omega

theorem size_disjoint {p q r : Fin n → Prop}
    (hp : ∀ i, p i → r i) (hq : ∀ i, q i → r i) (hd : ∀ i, p i → ¬q i) :
    size p + size q ≤ size r := by
  rw [← size_split (r := fun i => p i ∨ q i) (fun _ => Iff.rfl) hd]
  exact size_mono fun i h => h.elim (hp i) (hq i)

theorem size_compl (p : Fin n → Prop) : size p + size (fun i => ¬p i) = n := by
  rw [← size_split (r := fun _ => True) (fun i => by simp [Classical.em (p i)])
    (fun _ h k => k h), size_all]

theorem size_of_list (s : List (Fin n)) (h : s.Nodup) :
    size (fun i => i ∈ s) = s.length := by
  apply Nat.le_antisymm
  · exact (nodup_indices _).length_le_of_subset fun _ hi => mem_indices.mp hi
  · exact h.length_le_of_subset fun _ hi => mem_indices.mpr hi

theorem size_inject {p q : Fin n → Prop} (f : Fin n → Fin n)
    (into : ∀ i, p i → q (f i))
    (inj : ∀ i j, p i → p j → f i = f j → i = j) : size p ≤ size q := by
  have h : ((indices p).map f).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem
      (fun hi hj hne he => hne (inj _ _ (mem_indices.mp hi) (mem_indices.mp hj) he))
      (nodup_indices p)
  unfold size
  rw [← List.length_map (f := f)]
  apply h.length_le_of_subset
  intro b hb
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
  exact mem_indices.mpr (into i (mem_indices.mp hi))

/-- Orthogonality in the standard binary pairing. -/
def dot (x y : Word n) : Bool :=
  decide (size (fun i => x i = true ∧ y i = true) % 2 = 1)

def SelfDual (C : Code n) : Prop := ∀ x, C x ↔ ∀ y, C y → dot x y = false

def Shadow (C : Code n) (x : Word n) : Prop :=
  ∀ c, C c → dot x c = decide (weight c / 2 % 2 = 1)

def reducedLength (C : Code n) : Nat :=
  size (fun i => ∀ c, C c → weight c = 2 → c i = false)

structure Linear (C : Code n) : Prop where
  zero_mem : C (zero n)
  add_mem : ∀ {x y}, C x → C y → C (x ⊞ y)

def cut (C : Code n) (s : List (Fin n)) : Code n :=
  fun x => C x ∧ ∀ i ∈ s, x i = false

theorem Linear.cut {C : Code n} (h : Linear C) (s : List (Fin n)) :
    Linear (BinaryShadows.cut C s) where
  zero_mem := ⟨h.zero_mem, fun _ _ => rfl⟩
  add_mem hx hy := ⟨h.add_mem hx.1 hy.1, fun i hi => by
    simp [plus, hx.2 i hi, hy.2 i hi]⟩

theorem cut_append (C : Code n) (s t : List (Fin n)) :
    cut C (s ++ t) = cut (cut C s) t := by
  funext x
  simp [cut, List.mem_append, or_imp, forall_and, and_assoc]

theorem cut_nil (C : Code n) : cut C [] = C := by
  funext x
  simp [cut]

@[simp] theorem plus_apply (x y : Word n) (i : Fin n) :
    (x ⊞ y) i = (x i ^^ y i) := rfl

theorem dot_add (x y z : Word n) :
    dot (x ⊞ y) z = (dot x z ^^ dot y z) := by
  simp only [dot, size, indices, ← List.countP_eq_length_filter]
  induction List.finRange n with
  | nil => rfl
  | cons i l ih =>
    simp only [plus_apply] at *
    simp only [List.countP_cons]
    split <;> split <;> split <;> simp only [decide_eq_true_eq] at * <;> grind

theorem dot_unit (i : Fin n) (x : Word n) : dot (unit i) x = x i := by
  unfold dot
  cases h : x i with
  | false =>
    rw [size_empty (by
      intro j
      simp only [unit, decide_eq_true_eq]
      rintro ⟨rfl, hj⟩
      simp [h] at hj)]
    rfl
  | true =>
    rw [size_eq (q := fun j => j = i) (by
      intro j
      simp only [unit, decide_eq_true_eq]
      exact ⟨fun a => a.1.symm, by rintro rfl; exact ⟨rfl, h⟩⟩), size_single]
    rfl

theorem SelfDual.linear {C : Code n} (h : SelfDual C) : Linear C where
  zero_mem := (h _).mpr fun _ _ => by
    unfold dot
    rw [size_empty (fun _ => by simp [zero])]
    rfl
  add_mem hx hy := (h _).mpr fun z hz => by
    simp [dot_add, (h _).mp hx z hz, (h _).mp hy z hz]

theorem SelfDual.even {C : Code n} (h : SelfDual C) {x : Word n} (hx : C x) :
    weight x % 2 = 0 := by
  have he := (h x).mp hx x hx
  simp [dot] at he
  unfold weight
  omega

theorem SelfDual.one {C : Code n} (h : SelfDual C) : C (BinaryShadows.one n) := by
  apply (h _).mpr
  intro x hx
  have he := h.even hx
  simp [dot, BinaryShadows.one, weight] at he ⊢
  omega

theorem Shadow.add {C : Code n} (h : SelfDual C) {x y : Word n}
    (hx : Shadow C x) (hy : C y) : Shadow C (x ⊞ y) := by
  intro c hc
  simp [dot_add, (h _).mp hy c hc, hx c hc]

end
end FJ.BinaryShadows
