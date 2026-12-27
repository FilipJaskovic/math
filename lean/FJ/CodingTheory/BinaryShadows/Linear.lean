import FJ.CodingTheory.BinaryShadows.Basic
import FJ.CodingTheory.BinaryShadows.Duality

/-!
Elementary linear algebra, finite counting, and integer sums on `Word n`.
-/
namespace FJ.BinaryShadows

open Classical
noncomputable section

variable {n : Nat}

@[simp] theorem plus_self (x : Word n) : x ⊞ x = zero n := by
  funext i; simp [plus, zero]

@[simp] theorem plus_zero (x : Word n) : x ⊞ zero n = x := by
  funext i; simp [plus, zero]

@[simp] theorem zero_plus (x : Word n) : zero n ⊞ x = x := by
  funext i; simp [plus, zero]

theorem plus_comm (x y : Word n) : x ⊞ y = y ⊞ x := by
  funext i; simp [plus, Bool.xor_comm]

theorem plus_assoc (x y z : Word n) : (x ⊞ y) ⊞ z = x ⊞ (y ⊞ z) := by
  funext i; simp [plus]

theorem plus_cancel_left (x y z : Word n) : x ⊞ y = x ⊞ z ↔ y = z := by
  constructor
  · intro h
    have := congrArg (plus x) h
    simpa [← plus_assoc] using this
  · intro h; rw [h]

theorem plus_cancel_right (x y z : Word n) : x ⊞ z = y ⊞ z ↔ x = y := by
  rw [plus_comm x z, plus_comm y z, plus_cancel_left]

theorem dot_comm (x y : Word n) : dot x y = dot y x := by
  simp [dot, and_comm]

theorem dot_add_right (x y z : Word n) : dot x (y ⊞ z) = (dot x y ^^ dot x z) := by
  rw [dot_comm, dot_add, dot_comm y, dot_comm z]

@[simp] theorem dot_zero_left (x : Word n) : dot (zero n) x = false := by
  unfold dot
  rw [size_empty (fun _ => by simp [zero])]
  rfl

@[simp] theorem dot_zero_right (x : Word n) : dot x (zero n) = false := by
  rw [dot_comm, dot_zero_left]

@[simp] theorem weight_zero : weight (zero n) = 0 := by
  unfold weight
  exact size_empty (fun _ => by simp [zero])

theorem weight_eq_zero_iff {x : Word n} : weight x = 0 ↔ x = zero n := by
  constructor
  · intro h
    funext i
    apply Bool.eq_false_iff.mpr
    intro hi
    have := size_pos (p := fun j => x j = true) |>.mpr ⟨i, hi⟩
    unfold weight at h
    omega
  · rintro rfl; exact weight_zero

theorem weight_pos_iff {x : Word n} : 0 < weight x ↔ x ≠ zero n := by
  constructor
  · intro h hz; rw [hz, weight_zero] at h; omega
  · intro h
    apply Nat.pos_of_ne_zero
    intro hw
    exact h (weight_eq_zero_iff.mp hw)

theorem exists_true_of_ne_zero {x : Word n} (h : x ≠ zero n) : ∃ i : Fin n, x i = true :=
  size_pos.mp (weight_pos_iff.mpr h)

theorem weight_unit (i : Fin n) : weight (unit i) = 1 := by
  unfold weight
  rw [size_eq (q := fun j => j = i) (fun j => by
    simp [unit, eq_comm])]
  exact size_single i

theorem weight_add_linear (x y : Word n) :
    weight (x ⊞ y) + 2 * size (fun i => x i = true ∧ y i = true) = weight x + weight y := by
  let a := fun i => x i = true ∧ y i = false
  let b := fun i => x i = false ∧ y i = true
  let c := fun i => x i = true ∧ y i = true
  have hx : weight x = size a + size c := by
    apply size_split <;> unfold a c <;> grind
  have hy : weight y = size b + size c := by
    apply size_split <;> unfold b c <;> grind
  have hz : weight (x ⊞ y) = size a + size b := by
    apply size_split <;> simp only [a, b, plus_apply] <;> grind
  rw [hx, hy, hz]
  change size a + size b + 2 * size c = _
  omega

theorem weight_add_mod4 (x y : Word n) :
    weight (x ⊞ y) % 4 = (weight x + weight y + if dot x y then 2 else 0) % 4 := by
  have h := weight_add_linear x y
  unfold dot
  cases hd : decide (size (fun i => x i = true ∧ y i = true) % 2 = 1)
  · simp only [decide_eq_false_iff_not] at hd
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega
  · simp only [decide_eq_true_eq] at hd
    simp only [↓reduceIte]
    omega

theorem weight_add_mod2 (x y : Word n) :
    weight (x ⊞ y) % 2 = (weight x + weight y) % 2 := by
  have h := weight_add_linear x y
  omega

/-! ### Complete enumeration of `Word n` -/

def allWords : (n : Nat) → List (Word n)
  | 0 => [zero 0]
  | n + 1 =>
    (allWords n).map (fun w i => Fin.cases false w i) ++
    (allWords n).map (fun w i => Fin.cases true w i)

theorem mem_allWords : ∀ {n : Nat} (x : Word n), x ∈ allWords n
  | 0, x => by
    simp only [allWords, List.mem_singleton]
    funext i; exact Fin.elim0 i
  | n + 1, x => by
    simp only [allWords, List.mem_append, List.mem_map]
    let tail : Word n := fun j => x j.succ
    have ht : tail ∈ allWords n := mem_allWords tail
    cases h0 : x 0
    · left
      refine ⟨tail, ht, ?_⟩
      funext i
      refine Fin.cases ?_ ?_ i
      · simp [h0]
      · intro j; rfl
    · right
      refine ⟨tail, ht, ?_⟩
      funext i
      refine Fin.cases ?_ ?_ i
      · simp [h0]
      · intro j; rfl

theorem nodup_allWords : ∀ (n : Nat), (allWords n).Nodup
  | 0 => by simp [allWords]
  | n + 1 => by
    simp only [allWords, List.nodup_append]
    have ih := nodup_allWords n
    refine ⟨?_, ?_, ?_⟩
    · apply List.Pairwise.map _ _ ih
      intro a b hne heq
      apply hne
      funext j
      have := congrFun heq j.succ
      simpa using this
    · apply List.Pairwise.map _ _ ih
      intro a b hne heq
      apply hne
      funext j
      have := congrFun heq j.succ
      simpa using this
    · intro x hx y hy heq
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
      have := congrFun heq 0
      simp at this

theorem length_allWords : ∀ (n : Nat), (allWords n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    simp [allWords, length_allWords n, Nat.pow_succ, Nat.mul_two]

/-! ### Cardinality of predicates on `Word n` -/

def wlist (P : Word n → Prop) : List (Word n) :=
  (allWords n).filter (fun x => decide (P x))

def card (P : Word n → Prop) : Nat := (wlist P).length

@[simp] theorem mem_wlist {P : Word n → Prop} {x : Word n} :
    x ∈ wlist P ↔ P x := by
  simp [wlist, mem_allWords]

theorem nodup_wlist (P : Word n → Prop) : (wlist P).Nodup :=
  List.Pairwise.filter _ (nodup_allWords n)

theorem card_mono {P Q : Word n → Prop} (h : ∀ x, P x → Q x) : card P ≤ card Q :=
  (nodup_wlist P).length_le_of_subset fun x hx => mem_wlist.mpr (h x (mem_wlist.mp hx))

theorem card_eq {P Q : Word n → Prop} (h : ∀ x, P x ↔ Q x) : card P = card Q := by
  rw [show P = Q from funext fun x => propext (h x)]

theorem card_pos {P : Word n → Prop} : 0 < card P ↔ ∃ x, P x := by
  simp [card, wlist, ← List.countP_eq_length_filter, List.countP_pos_iff, mem_allWords]

theorem card_empty {P : Word n → Prop} (h : ∀ x, ¬P x) : card P = 0 :=
  Nat.eq_zero_of_not_pos fun hp => (card_pos.mp hp).elim fun x hx => h x hx

theorem card_all : card (fun _ : Word n => True) = 2 ^ n := by
  rw [card, wlist, ← List.countP_eq_length_filter]
  exact (List.countP_eq_length.mpr (by simp)).trans (length_allWords n)

theorem card_single (x : Word n) : card (fun y => y = x) = 1 := by
  have h : wlist (fun y => y = x) = [x] := by
    have nd := nodup_wlist (fun y => y = x)
    have hm : ∀ y, y ∈ wlist (fun y => y = x) ↔ y = x := fun _ => mem_wlist
    generalize wlist (fun y => y = x) = l at *
    cases l with
    | nil => simp at hm
    | cons a l =>
      have ea := (hm a).mp (by simp)
      subst a
      cases l with
      | nil => rfl
      | cons b l =>
        have eb := (hm b).mp (by simp)
        subst b
        simp at nd
  exact congrArg List.length h

theorem card_split {P Q R : Word n → Prop}
    (hu : ∀ x, R x ↔ P x ∨ Q x) (hd : ∀ x, P x → ¬Q x) :
    card R = card P + card Q := by
  simp only [card, wlist, ← List.countP_eq_length_filter]
  induction allWords n with
  | nil => rfl
  | cons x l ih =>
    simp only [List.countP_cons, decide_eq_true_eq]
    rw [ih, hu x]
    by_cases h : P x
    · simp [h, hd x h]; omega
    · simp [h]; omega

theorem card_compl (P : Word n → Prop) : card P + card (fun x => ¬P x) = 2 ^ n := by
  rw [← card_split (R := fun _ => True) (fun x => by simp [Classical.em (P x)])
    (fun _ h k => k h), card_all]

theorem card_inject {m : Nat} {P : Word n → Prop} {Q : Word m → Prop} (f : Word n → Word m)
    (into : ∀ x, P x → Q (f x))
    (inj : ∀ x y, P x → P y → f x = f y → x = y) : card P ≤ card Q := by
  have h : ((wlist P).map f).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem
      (fun hx hy hne he => hne (inj _ _ (mem_wlist.mp hx) (mem_wlist.mp hy) he))
      (nodup_wlist P)
  unfold card
  rw [← List.length_map (f := f)]
  apply h.length_le_of_subset
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  exact mem_wlist.mpr (into x (mem_wlist.mp hx))

theorem card_biject {m : Nat} {P : Word n → Prop} {Q : Word m → Prop}
    (f : Word n → Word m) (g : Word m → Word n)
    (hf : ∀ x, P x → Q (f x)) (hg : ∀ y, Q y → P (g y))
    (hfg : ∀ x, P x → g (f x) = x) (hgf : ∀ y, Q y → f (g y) = y) :
    card P = card Q := by
  apply Nat.le_antisymm
  · exact card_inject f hf fun x y hx hy he => by
      have := congrArg g he
      rwa [hfg x hx, hfg y hy] at this
  · exact card_inject g hg fun x y hx hy he => by
      have := congrArg f he
      rwa [hgf x hx, hgf y hy] at this

theorem card_shift (P : Word n → Prop) (v : Word n) :
    card (fun x => P (x ⊞ v)) = card P :=
  card_biject (fun x => x ⊞ v) (fun x => x ⊞ v)
    (fun _ h => h) (fun x h => by simpa [plus_assoc] using h)
    (fun x _ => by simp [plus_assoc]) (fun x _ => by simp [plus_assoc])

theorem subset_eq_of_card_eq {P Q : Word n → Prop}
    (hsub : ∀ x, P x → Q x) (heq : card P = card Q) : ∀ x, Q x → P x := by
  intro x hx
  apply Classical.byContradiction
  intro hnx
  have hsplit : card Q = card P + card (fun y => Q y ∧ ¬P y) := by
    apply card_split
    · intro y; exact ⟨fun hy => (Classical.em (P y)).imp_right fun hny => ⟨hy, hny⟩,
        fun h => h.elim (hsub y) And.left⟩
    · exact fun _ hp hq => hq.2 hp
  have hpos : 0 < card (fun y => Q y ∧ ¬P y) := card_pos.mpr ⟨x, hx, hnx⟩
  omega

theorem list_mem_of_nodup_subset_length {α : Type} {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) (hlen : l₁.length = l₂.length) :
    ∀ x ∈ l₂, x ∈ l₁ := by
  intro x hx
  apply Classical.byContradiction
  intro hnx
  have hnd' : (x :: l₁).Nodup := List.nodup_cons.mpr ⟨hnx, hnd⟩
  have hsub' : ∀ y ∈ x :: l₁, y ∈ l₂ := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    · exact hsub y hy
  have hle := hnd'.length_le_of_subset hsub'
  simp [List.length_cons] at hle
  omega

/-! ### Finite integer sums over `Word n` -/

def listSumInt : List Int → Int
  | [] => 0
  | a :: l => a + listSumInt l

@[simp] theorem listSumInt_nil : listSumInt [] = 0 := rfl
@[simp] theorem listSumInt_cons (a : Int) (l : List Int) :
    listSumInt (a :: l) = a + listSumInt l := rfl

theorem listSumInt_append (l₁ l₂ : List Int) :
    listSumInt (l₁ ++ l₂) = listSumInt l₁ + listSumInt l₂ := by
  induction l₁ with
  | nil => simp
  | cons a l ih => simp [ih]; omega

theorem listSumInt_map_add {α : Type} (l : List α) (f g : α → Int) :
    listSumInt (l.map fun x => f x + g x) = listSumInt (l.map f) + listSumInt (l.map g) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; omega

theorem listSumInt_map_mul {α : Type} (l : List α) (c : Int) (f : α → Int) :
    listSumInt (l.map fun x => c * f x) = c * listSumInt (l.map f) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Int.mul_add]

theorem listSumInt_map_zero {α : Type} (l : List α) :
    listSumInt (l.map fun _ => (0 : Int)) = 0 := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem listSumInt_map_const {α : Type} (l : List α) (c : Int) :
    listSumInt (l.map fun _ => c) = (l.length : Int) * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, listSumInt_cons, ih, List.length_cons, Int.natCast_add,
      Int.add_mul, Int.natCast_one, Int.one_mul]
    omega

theorem listSumInt_perm {l₁ l₂ : List Int} (h : l₁.Perm l₂) :
    listSumInt l₁ = listSumInt l₂ := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap a b l => simp; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem listSumInt_filter_split {α : Type} (l : List α) (p : α → Bool) (f : α → Int) :
    listSumInt (l.map f) =
      listSumInt ((l.filter p).map f) + listSumInt ((l.filter fun x => !p x).map f) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases hp : p a <;> simp [hp, ih] <;> omega

def sumInt (f : Word n → Int) : Int := listSumInt ((allWords n).map f)

theorem sumInt_congr {f g : Word n → Int} (h : ∀ x, f x = g x) :
    sumInt f = sumInt g := by
  unfold sumInt
  rw [show f = g from funext h]

theorem sumInt_add (f g : Word n → Int) :
    sumInt (fun x => f x + g x) = sumInt f + sumInt g :=
  listSumInt_map_add _ f g

theorem sumInt_zero : sumInt (fun _ : Word n => (0 : Int)) = 0 :=
  listSumInt_map_zero _

theorem sumInt_mul (c : Int) (f : Word n → Int) :
    sumInt (fun x => c * f x) = c * sumInt f :=
  listSumInt_map_mul _ c f

theorem sumInt_split (P : Word n → Prop) (f : Word n → Int) :
    sumInt f = sumInt (fun x => if P x then f x else 0) +
      sumInt (fun x => if ¬P x then f x else 0) := by
  rw [← sumInt_add]
  apply sumInt_congr
  intro x
  by_cases h : P x <;> simp [h]

theorem sumInt_of_eq_zero {f : Word n → Int} (h : ∀ x, f x = 0) : sumInt f = 0 := by
  rw [sumInt_congr h, sumInt_zero]

theorem sumInt_single (x₀ : Word n) (c : Int) :
    sumInt (fun x => if x = x₀ then c else 0) = c := by
  unfold sumInt
  have h := listSumInt_filter_split (allWords n) (fun x => decide (x = x₀))
    (fun x => if x = x₀ then c else 0)
  rw [h]
  have h1 : (allWords n).filter (fun x => decide (x = x₀)) = [x₀] := by
    have hm : ∀ y, y ∈ (allWords n).filter (fun x => decide (x = x₀)) ↔ y = x₀ := by
      intro y; simp [mem_allWords]
    have nd := List.Pairwise.filter (fun x => decide (x = x₀)) (nodup_allWords n)
    generalize (allWords n).filter (fun x => decide (x = x₀)) = l at *
    cases l with
    | nil => simp at hm
    | cons a l =>
      have ea := (hm a).mp (by simp)
      subst a
      cases l with
      | nil => rfl
      | cons b l =>
        have eb := (hm b).mp (by simp)
        subst b
        simp at nd
  have h2 : listSumInt (((allWords n).filter (fun x => !decide (x = x₀))).map
      (fun x => if x = x₀ then c else 0)) = 0 := by
    rw [List.map_congr_left (g := fun _ => (0 : Int)) (by
      intro y hy
      have := (List.mem_filter.mp hy).2
      simp at this
      simp [this])]
    exact listSumInt_map_zero _
  rw [h1, h2]
  simp

theorem sumInt_biject {m : Nat} (f : Word n → Word m) (g : Word m → Word n)
    (hfg : ∀ x, g (f x) = x) (hgf : ∀ y, f (g y) = y) (h : Word m → Int) :
    sumInt (fun x => h (f x)) = sumInt h := by
  unfold sumInt
  have hnd : ((allWords n).map f).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem (fun _ _ hne he => hne (by
      have := congrArg g he; rwa [hfg, hfg] at this)) (nodup_allWords n)
  have hperm : ((allWords n).map f).Perm (allWords m) := by
    apply (List.perm_ext_iff_of_nodup hnd (nodup_allWords m)).mpr
    intro y
    constructor
    · intro _; exact mem_allWords y
    · intro _
      exact List.mem_map.mpr ⟨g y, mem_allWords (g y), hgf y⟩
  have hmap : ((allWords n).map (fun x => h (f x))) = ((allWords n).map f).map h := by
    rw [List.map_map]; rfl
  rw [hmap]
  exact listSumInt_perm (hperm.map h)

theorem sumInt_shift (v : Word n) (f : Word n → Int) :
    sumInt (fun x => f (x ⊞ v)) = sumInt f :=
  sumInt_biject (fun x => x ⊞ v) (fun x => x ⊞ v)
    (fun x => by simp [plus_assoc]) (fun x => by simp [plus_assoc]) f

theorem sumInt_indicator (P : Word n → Prop) :
    sumInt (fun x => if P x then (1 : Int) else 0) = (card P : Int) := by
  unfold sumInt card wlist
  have h := listSumInt_filter_split (allWords n) (fun x => decide (P x))
    (fun x => if P x then (1 : Int) else 0)
  rw [h]
  have h1 : listSumInt (((allWords n).filter (fun x => decide (P x))).map
      (fun x => if P x then (1 : Int) else 0)) =
      (((allWords n).filter (fun x => decide (P x))).length : Int) := by
    rw [List.map_congr_left (g := fun _ => (1 : Int)) (by
      intro x hx
      have := (List.mem_filter.mp hx).2
      simp at this
      simp [this])]
    simpa using listSumInt_map_const ((allWords n).filter (fun x => decide (P x))) 1
  have h2 : listSumInt (((allWords n).filter (fun x => !decide (P x))).map
      (fun x => if P x then (1 : Int) else 0)) = 0 := by
    rw [List.map_congr_left (g := fun _ => (0 : Int)) (by
      intro x hx
      have := (List.mem_filter.mp hx).2
      simp at this
      simp [this])]
    exact listSumInt_map_zero _
  rw [h1, h2]
  omega

/-! ### Subspace operations, dimension, and duality -/

def activeW (S : Code n) (i : Fin n) : Prop := ∃ x, S x ∧ x i = true

theorem card_cut_active {S : Code n} (hS : Linear S) {i : Fin n} {v : Word n}
    (hv : S v) (hvi : v i = true) :
    card S = 2 * card (cut S [i]) := by
  have hsplit : card S = card (cut S [i]) + card (fun x => S x ∧ x i = true) := by
    apply card_split
    · intro x
      cases hx : x i <;> simp [cut, hx]
    · intro x ha hb; simp [cut] at ha; rw [ha.2] at hb; exact Bool.noConfusion hb.2
  have hshift : card (fun x => S x ∧ x i = true) = card (cut S [i]) := by
    apply card_biject (fun x => x ⊞ v) (fun x => x ⊞ v)
    · rintro x ⟨hx, hxi⟩
      exact ⟨hS.add_mem hx hv, by simp [hxi, hvi]⟩
    · rintro x ⟨hx, hxi⟩
      have h0 : x i = false := hxi i (by simp)
      exact ⟨hS.add_mem hx hv, by simp [h0, hvi]⟩
    · intro x _; simp [plus_assoc]
    · intro x _; simp [plus_assoc]
  omega

private theorem card_pow2_aux (S : Code n) (hS : Linear S) :
    ∃ d : Nat, card S = 2 ^ d := by
  by_cases h : ∃ i : Fin n, activeW S i
  · obtain ⟨i, v, hv, hvi⟩ := h
    have hlt : size (activeW (cut S [i])) < size (activeW S) := by
      have hsub : ∀ j, activeW (cut S [i]) j → activeW S j := by
        rintro j ⟨x, hx, hxj⟩; exact ⟨x, hx.1, hxj⟩
      have hni : ¬activeW (cut S [i]) i := by
        rintro ⟨x, hx, hxi⟩; have := hx.2 i (by simp); simp [this] at hxi
      have hsplit : size (activeW S) =
          size (activeW (cut S [i])) + size (fun j => activeW S j ∧ ¬activeW (cut S [i]) j) := by
        apply size_split
        · intro j; exact ⟨fun a => (Classical.em (activeW (cut S [i]) j)).imp_right fun b => ⟨a, b⟩,
            fun a => a.elim (hsub j) And.left⟩
        · exact fun _ a b => b.2 a
      have hpos : 0 < size (fun j => activeW S j ∧ ¬activeW (cut S [i]) j) :=
        size_pos.mpr ⟨i, ⟨v, hv, hvi⟩, hni⟩
      omega
    obtain ⟨d, hd⟩ := card_pow2_aux (cut S [i]) (hS.cut [i])
    refine ⟨d + 1, ?_⟩
    rw [card_cut_active hS hv hvi, hd, Nat.pow_succ, Nat.mul_comm]
  · refine ⟨0, ?_⟩
    have hzero : ∀ x, S x ↔ x = zero n := by
      intro x
      constructor
      · intro hx
        funext i
        apply Bool.eq_false_iff.mpr
        intro hi
        exact h ⟨i, x, hx, hi⟩
      · rintro rfl; exact hS.zero_mem
    rw [card_eq hzero, card_single]
termination_by size (activeW S)

def dim (S : Code n) : Nat :=
  if h : Linear S then Classical.choose (card_pow2_aux S h) else 0

theorem card_eq_pow_dim {S : Code n} (hS : Linear S) : card S = 2 ^ dim S := by
  unfold dim
  rw [dif_pos hS]
  exact Classical.choose_spec (card_pow2_aux S hS)

theorem dim_unique {S : Code n} (hS : Linear S) {d : Nat} (h : card S = 2 ^ d) :
    dim S = d := by
  have hc := card_eq_pow_dim hS
  rw [hc] at h
  exact (Nat.pow_right_inj (by decide : 1 < 2)).mp h

theorem dim_mono {S T : Code n} (hS : Linear S) (hT : Linear T)
    (hsub : ∀ x, S x → T x) : dim S ≤ dim T := by
  have hc := card_mono hsub
  rw [card_eq_pow_dim hS, card_eq_pow_dim hT] at hc
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc

theorem eq_of_sub_dim_eq {S T : Code n} (hS : Linear S) (hT : Linear T)
    (hsub : ∀ x, S x → T x) (hdim : dim S = dim T) : ∀ x, S x ↔ T x := by
  have hc : card S = card T := by rw [card_eq_pow_dim hS, card_eq_pow_dim hT, hdim]
  intro x
  exact ⟨hsub x, subset_eq_of_card_eq hsub hc x⟩

theorem dim_zero_code : dim (fun x : Word n => x = zero n) = 0 := by
  have hL : Linear (fun x : Word n => x = zero n) := ⟨rfl, by rintro _ _ rfl rfl; exact plus_self _⟩
  exact dim_unique hL (by rw [card_single])

theorem dim_eq_zero_iff {S : Code n} (hS : Linear S) :
    dim S = 0 ↔ ∀ x, S x → x = zero n := by
  constructor
  · intro hd x hx
    have hc : card S = 1 := by rw [card_eq_pow_dim hS, hd]
    have heq := subset_eq_of_card_eq (P := fun y => y = zero n) (Q := S)
      (by rintro _ rfl; exact hS.zero_mem) (by rw [card_single, hc])
    exact heq x hx
  · intro h
    apply dim_unique hS
    rw [card_eq (Q := fun x => x = zero n) (fun x => ⟨h x, by rintro rfl; exact hS.zero_mem⟩),
      card_single]

theorem dim_top : dim (fun _ : Word n => True) = n := by
  have hL : Linear (fun _ : Word n => True) := ⟨trivial, fun _ _ => trivial⟩
  exact dim_unique hL card_all

theorem dim_cut_active {S : Code n} (hS : Linear S) {i : Fin n} {v : Word n}
    (hv : S v) (hvi : v i = true) :
    dim S = dim (cut S [i]) + 1 := by
  have hc := card_cut_active hS hv hvi
  rw [card_eq_pow_dim hS, card_eq_pow_dim (hS.cut [i])] at hc
  have : 2 ^ dim S = 2 ^ (dim (cut S [i]) + 1) := by
    rw [Nat.pow_succ, Nat.mul_comm]; exact hc
  exact (Nat.pow_right_inj (by decide : 1 < 2)).mp this

/-! ### Span, sum, intersection, adjoin, and orthogonal complement -/

inductive span (P : Word n → Prop) : Code n
  | zero : span P (zero n)
  | mem {x : Word n} : P x → span P x
  | add {x y : Word n} : span P x → span P y → span P (x ⊞ y)

theorem linear_span (P : Word n → Prop) : Linear (span P) :=
  ⟨span.zero, fun hx hy => span.add hx hy⟩

theorem span_le {P : Word n → Prop} {S : Code n} (hS : Linear S)
    (h : ∀ x, P x → S x) : ∀ x, span P x → S x := by
  intro x hx
  induction hx with
  | zero => exact hS.zero_mem
  | mem hp => exact h _ hp
  | add _ _ ih₁ ih₂ => exact hS.add_mem ih₁ ih₂

theorem span_mono {P Q : Word n → Prop} (h : ∀ x, P x → Q x) :
    ∀ x, span P x → span Q x :=
  span_le (linear_span Q) (fun x hx => span.mem (h x hx))

def addSub (S T : Code n) : Code n := fun z => ∃ x y, S x ∧ T y ∧ z = x ⊞ y
def interSub (S T : Code n) : Code n := fun z => S z ∧ T z
def adjoin (S : Code n) (v : Word n) : Code n := fun z => S z ∨ S (z ⊞ v)
def perp (S : Code n) : Code n := fun z => ∀ x, S x → dot z x = false

theorem Linear.addSub {S T : Code n} (hS : Linear S) (hT : Linear T) :
    Linear (BinaryShadows.addSub S T) where
  zero_mem := ⟨zero n, zero n, hS.zero_mem, hT.zero_mem, by simp⟩
  add_mem := by
    rintro _ _ ⟨x₁, y₁, hx₁, hy₁, rfl⟩ ⟨x₂, y₂, hx₂, hy₂, rfl⟩
    refine ⟨x₁ ⊞ x₂, y₁ ⊞ y₂, hS.add_mem hx₁ hx₂, hT.add_mem hy₁ hy₂, ?_⟩
    funext i; simp only [plus_apply]; cases x₁ i <;> cases y₁ i <;> cases x₂ i <;> cases y₂ i <;> rfl

theorem Linear.interSub {S T : Code n} (hS : Linear S) (hT : Linear T) :
    Linear (BinaryShadows.interSub S T) where
  zero_mem := ⟨hS.zero_mem, hT.zero_mem⟩
  add_mem hx hy := ⟨hS.add_mem hx.1 hy.1, hT.add_mem hx.2 hy.2⟩

theorem Linear.adjoin {S : Code n} (hS : Linear S) (v : Word n) :
    Linear (BinaryShadows.adjoin S v) where
  zero_mem := Or.inl hS.zero_mem
  add_mem := by
    intro x y hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Or.inl (hS.add_mem hx hy)
    · right
      have := hS.add_mem hx hy
      rwa [← plus_assoc] at this
    · right
      have := hS.add_mem hx hy
      rw [show (x ⊞ v) ⊞ y = (x ⊞ y) ⊞ v by
        funext i; simp only [plus_apply]; cases x i <;> cases y i <;> cases v i <;> rfl] at this
      exact this
    · left
      have := hS.add_mem hx hy
      rw [show (x ⊞ v) ⊞ (y ⊞ v) = x ⊞ y by
        funext i; simp only [plus_apply]; cases x i <;> cases y i <;> cases v i <;> rfl] at this
      exact this

theorem Linear.perp (S : Code n) : Linear (BinaryShadows.perp S) where
  zero_mem := fun _ _ => dot_zero_left _
  add_mem hx hy := fun z hz => by simp [dot_add, hx z hz, hy z hz]

theorem mem_adjoin_left {S : Code n} {v x : Word n} (hx : S x) : adjoin S v x :=
  Or.inl hx

theorem mem_adjoin_self {S : Code n} (hS : Linear S) (v : Word n) : adjoin S v v :=
  Or.inr (by simpa using hS.zero_mem)

theorem adjoin_eq_self {S : Code n} (hS : Linear S) {v : Word n} (hv : S v) :
    ∀ x, adjoin S v x ↔ S x := by
  intro x
  constructor
  · rintro (hx | hx)
    · exact hx
    · have := hS.add_mem hx hv
      simpa [plus_assoc] using this
  · exact Or.inl

theorem dim_adjoin_of_not_mem {S : Code n} (hS : Linear S) {v : Word n} (hnv : ¬S v) :
    dim (adjoin S v) = dim S + 1 := by
  have hsplit : card (adjoin S v) = card S + card (fun x => S (x ⊞ v)) := by
    apply card_split
    · intro x; rfl
    · intro x hx hxv
      have := hS.add_mem hx hxv
      rw [show x ⊞ (x ⊞ v) = v by rw [← plus_assoc, plus_self, zero_plus]] at this
      exact hnv this
  rw [card_shift, card_eq_pow_dim hS] at hsplit
  apply dim_unique (hS.adjoin v)
  rw [hsplit, Nat.pow_succ, Nat.mul_two]

theorem dim_adjoin_le {S : Code n} (hS : Linear S) (v : Word n) :
    dim (adjoin S v) ≤ dim S + 1 := by
  by_cases hv : S v
  · rw [show dim (adjoin S v) = dim S from dim_unique (hS.adjoin v) (by
      rw [card_eq (adjoin_eq_self hS hv), card_eq_pow_dim hS])]
    omega
  · rw [dim_adjoin_of_not_mem hS hv]
    exact Nat.le_refl _

theorem adjoin_eq_addSub_span {S : Code n} (v : Word n) :
    ∀ x, adjoin S v x ↔ addSub S (span fun u => u = v) x := by
  intro x
  constructor
  · rintro (hx | hx)
    · exact ⟨x, zero n, hx, span.zero, by simp⟩
    · exact ⟨x ⊞ v, v, hx, span.mem rfl, by simp [plus_assoc]⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    have hb' : b = zero n ∨ b = v := by
      induction hb with
      | zero => exact Or.inl rfl
      | mem h => exact Or.inr h
      | add _ _ ih₁ ih₂ =>
        rcases ih₁ with rfl | rfl <;> rcases ih₂ with rfl | rfl <;> simp
    rcases hb' with rfl | rfl
    · exact Or.inl (by simpa using ha)
    · exact Or.inr (by simpa [plus_assoc] using ha)

theorem card_addSub_mul_interSub {S T : Code n} (hS : Linear S) (hT : Linear T) :
    card (addSub S T) * card (interSub S T) = card S * card T := by
  -- Prove by induction on dim T
  induction hd : dim T generalizing T with
  | zero =>
    have hT0 := (dim_eq_zero_iff hT).mp hd
    have hadd : ∀ z, addSub S T z ↔ S z := by
      intro z
      constructor
      · rintro ⟨x, y, hx, hy, rfl⟩
        rw [hT0 y hy]; simpa using hx
      · intro hz; exact ⟨z, zero n, hz, hT.zero_mem, by simp⟩
    have hinter : ∀ z, interSub S T z ↔ z = zero n := by
      intro z
      constructor
      · intro hz; exact hT0 z hz.2
      · rintro rfl; exact ⟨hS.zero_mem, hT.zero_mem⟩
    rw [card_eq hadd, card_eq hinter, card_single, card_eq_pow_dim hT, hd, Nat.pow_zero,
      Nat.mul_one]
  | succ d ih =>
    have hne : ∃ v, T v ∧ v ≠ zero n := by
      apply Classical.byContradiction
      intro h
      have hz : ∀ x, T x → x = zero n := fun x hx =>
        Classical.byContradiction fun hne => h ⟨x, hx, hne⟩
      have := (dim_eq_zero_iff hT).mpr hz
      omega
    obtain ⟨v, hv, hv0⟩ := hne
    obtain ⟨i, hvi⟩ := exists_true_of_ne_zero hv0
    have hT' := hT.cut [i]
    have hd' : dim (cut T [i]) = d := by
      have := dim_cut_active hT hv hvi
      omega
    have hT_adj : ∀ x, T x ↔ adjoin (cut T [i]) v x := by
      intro x
      constructor
      · intro hx
        cases hxi : x i
        · exact Or.inl ⟨hx, by simp [hxi]⟩
        · exact Or.inr ⟨hT.add_mem hx hv, by simp [hxi, hvi]⟩
      · rintro (hx | hx)
        · exact hx.1
        · have := hT.add_mem hx.1 hv; simpa [plus_assoc] using this
    have hcardT : card T = 2 * card (cut T [i]) := card_cut_active hT hv hvi
    have hstep := ih hT' hd'
    by_cases hvST : addSub S (cut T [i]) v
    · have hadd_eq : ∀ z, addSub S T z ↔ addSub S (cut T [i]) z := by
        intro z
        constructor
        · rintro ⟨x, y, hx, hy, rfl⟩
          rcases (hT_adj y).mp hy with hy' | hy'
          · exact ⟨x, y, hx, hy', rfl⟩
          · obtain ⟨a, b, ha, hb, hab⟩ := hvST
            refine ⟨x ⊞ a, (y ⊞ v) ⊞ b, hS.add_mem hx ha, hT'.add_mem hy' hb, ?_⟩
            rw [hab]
            funext j
            simp only [plus_apply]
            cases x j <;> cases y j <;> cases a j <;> cases b j <;> rfl
        · rintro ⟨x, y, hx, hy, rfl⟩; exact ⟨x, y, hx, hy.1, rfl⟩
      obtain ⟨a, b, ha, hb, hab⟩ := hvST
      have hbi : b i = false := hb.2 i (by simp)
      have ha_inter : interSub S T a := ⟨ha, by
        rw [hT_adj a]; right
        have hba : a ⊞ v = b := by rw [hab, ← plus_assoc, plus_self, zero_plus]
        rw [hba]; exact hb⟩
      have hai : a i = true := by
        have := congrFun hab i
        simp only [plus_apply, hvi, hbi, Bool.xor_false] at this
        exact this.symm
      have hcut_inter : ∀ z, cut (interSub S T) [i] z ↔ interSub S (cut T [i]) z := by
        intro z
        exact ⟨fun ⟨⟨hs, ht⟩, h0⟩ => ⟨hs, ht, h0⟩, fun ⟨hs, ht, h0⟩ => ⟨⟨hs, ht⟩, h0⟩⟩
      have hinter_dbl : card (interSub S T) = 2 * card (interSub S (cut T [i])) := by
        rw [← card_eq hcut_inter]
        exact card_cut_active (hS.interSub hT) ha_inter hai
      rw [card_eq hadd_eq, hinter_dbl, hcardT]
      have : card (addSub S (cut T [i])) * (2 * card (interSub S (cut T [i]))) =
          2 * (card (addSub S (cut T [i])) * card (interSub S (cut T [i]))) := by
        rw [Nat.mul_left_comm]
      rw [this, hstep, Nat.mul_left_comm]
    · have hadd_adj : ∀ z, addSub S T z ↔ adjoin (addSub S (cut T [i])) v z := by
        intro z
        constructor
        · rintro ⟨x, y, hx, hy, rfl⟩
          rcases (hT_adj y).mp hy with hy' | hy'
          · exact Or.inl ⟨x, y, hx, hy', rfl⟩
          · exact Or.inr ⟨x, y ⊞ v, hx, hy', by simp [plus_assoc]⟩
        · rintro (⟨x, y, hx, hy, rfl⟩ | ⟨x, y, hx, hy, h⟩)
          · exact ⟨x, y, hx, hy.1, rfl⟩
          · refine ⟨x, y ⊞ v, hx, hT.add_mem hy.1 hv, ?_⟩
            have := congrArg (· ⊞ v) h
            simpa [plus_assoc] using this
      have hadd_dbl : card (addSub S T) = 2 * card (addSub S (cut T [i])) := by
        rw [card_eq hadd_adj, card_eq_pow_dim ((hS.addSub hT').adjoin v),
          dim_adjoin_of_not_mem (hS.addSub hT') hvST, card_eq_pow_dim (hS.addSub hT'),
          Nat.pow_succ, Nat.mul_comm]
      have hinter_eq : ∀ z, interSub S T z ↔ interSub S (cut T [i]) z := by
        intro z
        constructor
        · rintro ⟨hzS, hzT⟩
          rcases (hT_adj z).mp hzT with hzT' | hzT'
          · exact ⟨hzS, hzT'⟩
          · exfalso
            exact hvST ⟨z, z ⊞ v, hzS, hzT', by rw [← plus_assoc, plus_self, zero_plus]⟩
        · rintro ⟨hzS, hzT'⟩; exact ⟨hzS, hzT'.1⟩
      rw [hadd_dbl, card_eq hinter_eq, hcardT]
      calc 2 * card (addSub S (cut T [i])) * card (interSub S (cut T [i]))
          = 2 * (card (addSub S (cut T [i])) * card (interSub S (cut T [i]))) := Nat.mul_assoc _ _ _
        _ = 2 * (card S * card (cut T [i])) := by rw [hstep]
        _ = card S * (2 * card (cut T [i])) := by rw [Nat.mul_left_comm]

theorem dim_addSub_add_dim_interSub {S T : Code n} (hS : Linear S) (hT : Linear T) :
    dim (addSub S T) + dim (interSub S T) = dim S + dim T := by
  have h := card_addSub_mul_interSub hS hT
  rw [card_eq_pow_dim (hS.addSub hT), card_eq_pow_dim (hS.interSub hT),
    card_eq_pow_dim hS, card_eq_pow_dim hT, ← Nat.pow_add, ← Nat.pow_add] at h
  exact (Nat.pow_right_inj (by decide : 1 < 2)).mp h

theorem exists_complement {H V : Code n} (hH : Linear H) (hV : Linear V)
    (hsub : ∀ x, H x → V x) :
    ∃ T : Code n, Linear T ∧ (∀ x, T x → V x) ∧
      (∀ x, H x → T x → x = zero n) ∧ (∀ x, addSub H T x ↔ V x) := by
  suffices ∀ (T : Code n), Linear T → (∀ x, T x → V x) →
      (∀ x, H x → T x → x = zero n) →
      ∃ T' : Code n, Linear T' ∧ (∀ x, T' x → V x) ∧
        (∀ x, H x → T' x → x = zero n) ∧ (∀ x, addSub H T' x ↔ V x) by
    exact this (fun x => x = zero n) ⟨rfl, by rintro _ _ rfl rfl; simp⟩
      (by rintro _ rfl; exact hV.zero_mem) (fun _ _ h => h)
  intro T hT hTV hdisj
  have go : ∀ k, dim V - dim (addSub H T) = k →
      ∃ T' : Code n, Linear T' ∧ (∀ x, T' x → V x) ∧
        (∀ x, H x → T' x → x = zero n) ∧ (∀ x, addSub H T' x ↔ V x) := by
    intro k
    induction k generalizing T with
    | zero =>
      intro hk
      have hsubHT : ∀ x, addSub H T x → V x := by
        rintro _ ⟨a, b, ha, hb, rfl⟩; exact hV.add_mem (hsub a ha) (hTV b hb)
      have hle := dim_mono (hH.addSub hT) hV hsubHT
      have hdim : dim (addSub H T) = dim V := by omega
      exact ⟨T, hT, hTV, hdisj, eq_of_sub_dim_eq (hH.addSub hT) hV hsubHT hdim⟩
    | succ k ih =>
      intro hk
      have hsubHT : ∀ x, addSub H T x → V x := by
        rintro _ ⟨a, b, ha, hb, rfl⟩; exact hV.add_mem (hsub a ha) (hTV b hb)
      have hne : ∃ v, V v ∧ ¬addSub H T v := by
        apply Classical.byContradiction
        intro h
        have hall : ∀ x, V x → addSub H T x := fun x hx =>
          Classical.byContradiction fun hna => h ⟨x, hx, hna⟩
        have hdim : dim (addSub H T) = dim V :=
          Nat.le_antisymm (dim_mono (hH.addSub hT) hV hsubHT) (dim_mono hV (hH.addSub hT) hall)
        omega
      obtain ⟨v, hv, hnv⟩ := hne
      let T₁ := adjoin T v
      have hT₁ := hT.adjoin v
      have hT₁V : ∀ x, T₁ x → V x := by
        rintro x (hx | hx)
        · exact hTV x hx
        · have := hV.add_mem (hTV _ hx) hv; simpa [plus_assoc] using this
      have hdisj₁ : ∀ x, H x → T₁ x → x = zero n := by
        rintro x hx (hxt | hxt)
        · exact hdisj x hx hxt
        · exfalso
          exact hnv ⟨x, x ⊞ v, hx, hxt, by rw [← plus_assoc, plus_self, zero_plus]⟩
      have hadd₁ : ∀ x, addSub H T₁ x ↔ adjoin (addSub H T) v x := by
        intro x
        constructor
        · rintro ⟨a, b, ha, (hb | hb), rfl⟩
          · exact Or.inl ⟨a, b, ha, hb, rfl⟩
          · exact Or.inr ⟨a, b ⊞ v, ha, hb, by simp [plus_assoc]⟩
        · rintro (⟨a, b, ha, hb, rfl⟩ | ⟨a, b, ha, hb, h⟩)
          · exact ⟨a, b, ha, Or.inl hb, rfl⟩
          · refine ⟨a, b ⊞ v, ha, Or.inr (by simpa [plus_assoc] using hb), ?_⟩
            have := congrArg (· ⊞ v) h
            simpa [plus_assoc] using this
      have hdim₁ : dim (addSub H T₁) = dim (addSub H T) + 1 := by
        rw [dim_unique (hH.addSub hT₁) (by
          rw [card_eq hadd₁, card_eq_pow_dim ((hH.addSub hT).adjoin v)])]
        exact dim_adjoin_of_not_mem (hH.addSub hT) hnv
      exact ih T₁ hT₁ hT₁V hdisj₁ (by omega)
  exact go (dim V - dim (addSub H T)) rfl

/-! ### Extending linear functionals and orthogonality duality -/

private theorem lift_functional {S : Code n} (hS : Linear S)
    (f : Word n → Bool) (hf : ∀ x y, S x → S y → f (x ⊞ y) = (f x ^^ f y))
    (s : List (Fin n)) (a : Word n)
    (ha : ∀ x, cut S s x → dot a x = f x) :
    ∃ u : Word n, ∀ x, S x → dot u x = f x := by
  induction s generalizing a with
  | nil =>
    rw [cut_nil] at ha
    exact ⟨a, ha⟩
  | cons i s ih =>
    by_cases b : ∀ x, cut S s x → dot a x = f x
    · exact ih a b
    have bad : ∃ v, cut S s v ∧ dot a v ≠ f v :=
      Classical.byContradiction fun k => b fun x hx =>
        Classical.byContradiction fun d => k ⟨x, hx, d⟩
    obtain ⟨v, hv, hd⟩ := bad
    have van : ∀ x, cut S s x → x i = false → dot a x = f x := fun x hx xi =>
      ha x ⟨hx.1, by simp [xi]; exact hx.2⟩
    have vi : v i = true := by
      cases hi : v i
      · exact (hd (van v hv hi)).elim
      · rfl
    apply ih (a ⊞ unit i)
    intro x hx
    rw [dot_add, dot_unit]
    cases hi : x i
    · simp [van x hx hi]
    · have he := van (x ⊞ v) ((hS.cut s).add_mem hx hv) (by simp [hi, vi])
      rw [dot_add_right, hf x v hx.1 hv.1] at he
      cases h1 : dot a x <;> cases h2 : dot a v <;> cases h3 : f x <;> cases h4 : f v <;>
        simp [h1, h2, h3, h4] at hd he ⊢

theorem extend_functional {S : Code n} (hS : Linear S)
    (f : Word n → Bool) (hf : ∀ x y, S x → S y → f (x ⊞ y) = (f x ^^ f y)) :
    ∃ u : Word n, ∀ x, S x → dot u x = f x := by
  have hf0 : f (zero n) = false := by
    have := hf (zero n) (zero n) hS.zero_mem hS.zero_mem
    simp at this
    cases h0 : f (zero n) <;> simp [h0] at this ⊢
  exact lift_functional hS f hf (List.finRange n) (zero n) (by
    intro x hx
    have e : x = zero n := funext fun i => hx.2 i (List.mem_finRange i)
    rw [e, dot_zero_left, hf0])

theorem dim_add_dim_perp {S : Code n} (hS : Linear S) :
    dim S + dim (perp S) = n := by
  -- Induction on dim S? Better: count functionals on S.
  -- Every u ∈ Word n gives a functional x ↦ dot u x on S.
  -- Kernel is perp S. Surjective onto linear functionals on S, of which there are 2^(dim S).
  -- Even simpler: prove by induction on dim S.
  induction hd : dim S generalizing S with
  | zero =>
    have hS0 := (dim_eq_zero_iff hS).mp hd
    have hp : ∀ z, perp S z ↔ True := fun z => iff_true_intro fun x hx => by
      rw [hS0 x hx, dot_zero_right]
    rw [dim_unique (Linear.perp S) (by rw [card_eq hp, card_all])]
    omega
  | succ d ih =>
    have hne : ∃ v, S v ∧ v ≠ zero n := by
      apply Classical.byContradiction
      intro h
      have := (dim_eq_zero_iff hS).mpr fun x hx =>
        Classical.byContradiction fun hne => h ⟨x, hx, hne⟩
      omega
    obtain ⟨v, hv, hv0⟩ := hne
    obtain ⟨i, hvi⟩ := exists_true_of_ne_zero hv0
    have hS' := hS.cut [i]
    have hd' : dim (cut S [i]) = d := by
      have := dim_cut_active hS hv hvi
      omega
    have hstep := ih hS' hd'
    have hex : ∃ u : Word n, perp (cut S [i]) u ∧ dot u v = true := by
      have hf : ∀ x y, S x → S y → (x ⊞ y) i = (x i ^^ y i) := fun _ _ _ _ => rfl
      obtain ⟨u, hu⟩ := extend_functional hS (fun x => x i) hf
      refine ⟨u, ?_, by rw [hu v hv, hvi]⟩
      intro x hx
      rw [hu x hx.1]
      exact hx.2 i (by simp)
    obtain ⟨u, hu, huv⟩ := hex
    have hsub : ∀ z, perp S z ↔ perp (cut S [i]) z ∧ dot z v = false := by
      intro z
      constructor
      · intro hz
        exact ⟨fun x hx => hz x hx.1, hz v hv⟩
      · rintro ⟨hz, hzv⟩ x hx
        cases hxi : x i
        · exact hz x ⟨hx, by simp [hxi]⟩
        · have hx' : cut S [i] (x ⊞ v) := ⟨hS.add_mem hx hv, by simp [hxi, hvi]⟩
          have h0 := hz (x ⊞ v) hx'
          rw [dot_add_right, hzv] at h0
          simpa using h0
    have hsplit : card (perp (cut S [i])) =
        card (perp S) + card (fun z => perp (cut S [i]) z ∧ dot z v = true) := by
      apply card_split
      · intro z
        rw [hsub z]
        cases hzv : dot z v <;> simp
      · intro z ha hb
        rw [hsub z] at ha
        rw [ha.2] at hb
        cases hb.2
    have hshift : card (fun z => perp (cut S [i]) z ∧ dot z v = true) = card (perp S) := by
      apply card_biject (fun z => z ⊞ u) (fun z => z ⊞ u)
      · rintro z ⟨hz, hzv⟩
        rw [hsub]
        exact ⟨(Linear.perp (cut S [i])).add_mem hz hu, by simp [dot_add, hzv, huv]⟩
      · intro z hz
        rw [hsub] at hz
        exact ⟨(Linear.perp (cut S [i])).add_mem hz.1 hu, by simp [dot_add, hz.2, huv]⟩
      · intro z _; simp [plus_assoc]
      · intro z _; simp [plus_assoc]
    have hdp : dim (perp (cut S [i])) = dim (perp S) + 1 := by
      apply dim_unique (Linear.perp (cut S [i]))
      rw [hsplit, hshift, ← Nat.two_mul, card_eq_pow_dim (Linear.perp S),
        Nat.pow_succ, Nat.mul_comm]
    omega

theorem perp_perp {S : Code n} (hS : Linear S) : ∀ x, perp (perp S) x ↔ S x := by
  have hsub : ∀ x, S x → perp (perp S) x := fun x hx y hy => by
    rw [dot_comm]; exact hy x hx
  have h1 := dim_add_dim_perp hS
  have h2 := dim_add_dim_perp (Linear.perp S)
  have hdim : dim S = dim (perp (perp S)) := by omega
  intro x
  exact (eq_of_sub_dim_eq hS (Linear.perp (perp S)) hsub hdim x).symm

theorem SelfDual.perp_eq {C : Code n} (h : SelfDual C) : perp C = C := by
  funext x
  exact propext (h x).symm

theorem SelfDual.two_mul_dim {C : Code n} (h : SelfDual C) : 2 * dim C = n := by
  have h1 := dim_add_dim_perp h.linear
  rw [h.perp_eq] at h1
  omega

/-! ### Basis pivots and column representation of a linear code -/

theorem exists_pivot_basis {D : Code n} (hD : Linear D) :
    ∃ (p : List (Fin n)) (b : Fin p.length → Word n),
      p.Nodup ∧ p.length = dim D ∧
      (∀ v, cut D p v → v = zero n) ∧
      (∀ j, D (b j)) ∧
      (∀ j k : Fin p.length, b j (p[k]) = decide (j = k)) := by
  induction hd : dim D generalizing D with
  | zero =>
    refine ⟨[], fun j => Fin.elim0 j, List.nodup_nil, rfl, ?_, fun j => Fin.elim0 j,
      fun j => Fin.elim0 j⟩
    intro v hv
    exact (dim_eq_zero_iff hD).mp hd v hv.1
  | succ d ih =>
    have hne : ∃ v, D v ∧ v ≠ zero n := by
      apply Classical.byContradiction
      intro h
      have := (dim_eq_zero_iff hD).mpr fun x hx =>
        Classical.byContradiction fun hne => h ⟨x, hx, hne⟩
      omega
    obtain ⟨v, hv, hv0⟩ := hne
    obtain ⟨i, hvi⟩ := exists_true_of_ne_zero hv0
    have hD' := hD.cut [i]
    have hd' : dim (cut D [i]) = d := by
      have := dim_cut_active hD hv hvi
      omega
    obtain ⟨p, b, hpnd, hplen, hkill, hbD', hdiag⟩ := ih hD' hd'
    have hi_not_mem : i ∉ p := by
      intro him
      obtain ⟨k, hkl, hk⟩ := List.getElem_of_mem him
      have hb0 : b ⟨k, hkl⟩ i = false := (hbD' ⟨k, hkl⟩).2 i (by simp)
      have hb1 := hdiag ⟨k, hkl⟩ ⟨k, hkl⟩
      simp only [Fin.getElem_fin, hk, hb0, decide_true] at hb1
      exact Bool.noConfusion hb1
    -- Adjust v so it is 0 on p
    let v' : Word n :=
      (List.finRange p.length).foldl (fun acc j => if acc (p[j]) then acc ⊞ b j else acc) v
    have fold_spec : ∀ (l : List (Fin p.length)), l.Nodup →
        ∀ (w : Word n), D w → w i = true →
        let r := l.foldl (fun acc j => if acc (p[j]) then acc ⊞ b j else acc) w
        D r ∧ r i = true ∧
        (∀ j, j ∈ l → r (p[j]) = false) ∧
        (∀ j, j ∉ l → r (p[j]) = w (p[j])) := by
      intro l
      induction l with
      | nil =>
        intro _ w hw hwi
        exact ⟨hw, hwi, fun _ h => (List.not_mem_nil h).elim, fun _ _ => rfl⟩
      | cons a l ihl =>
        intro hnd w hw hwi
        obtain ⟨hanl, hlnd⟩ := List.nodup_cons.mp hnd
        let w1 := if w (p[a]) then w ⊞ b a else w
        have hw1D : D w1 := by
          unfold w1; split
          · exact hD.add_mem hw (hbD' a).1
          · exact hw
        have hw1i : w1 i = true := by
          have hbai : b a i = false := (hbD' a).2 i (by simp)
          unfold w1; split
          · simp [hwi, hbai]
          · exact hwi
        have hw1a : w1 (p[a]) = false := by
          have hbaa : b a (p[a]) = true := by simpa using hdiag a a
          dsimp only [w1]
          cases hwa : w (p[a])
          · exact hwa
          · simp only [↓reduceIte, plus_apply, hwa, hbaa, Bool.xor_self]
        have hw1other : ∀ j, j ≠ a → w1 (p[j]) = w (p[j]) := by
          intro j hja
          have hbaj : b a (p[j]) = false := by
            have := hdiag a j
            simpa [Ne.symm hja] using this
          dsimp only [w1]
          split
          · rw [plus_apply, hbaj, Bool.xor_false]
          · rfl
        have hr := ihl hlnd w1 hw1D hw1i
        simp only [List.foldl_cons]
        refine ⟨hr.1, hr.2.1, ?_, ?_⟩
        · intro j hj
          rcases List.mem_cons.mp hj with rfl | hjl
          · rw [hr.2.2.2 j hanl]; exact hw1a
          · exact hr.2.2.1 j hjl
        · intro j hj
          rw [List.mem_cons, not_or] at hj
          rw [hr.2.2.2 j hj.2]; exact hw1other j hj.1
    have hv' := fold_spec (List.finRange p.length) (List.nodup_finRange _) v hv hvi
    let b' : Fin (i :: p).length → Word n := fun j =>
      if h0 : j.val = 0 then v' else b ⟨j.val - 1, by simp at j ⊢; omega⟩
    refine ⟨i :: p, b', List.nodup_cons.mpr ⟨hi_not_mem, hpnd⟩,
      by simp [hplen], ?_, ?_, ?_⟩
    · intro w hw
      apply hkill w
      refine ⟨⟨hw.1, fun x hx => ?_⟩, fun x hx => hw.2 x (List.mem_cons_of_mem i hx)⟩
      simp at hx; subst hx
      exact hw.2 x (List.mem_cons_self)
    · intro j
      dsimp [b']
      split
      · exact hv'.1
      · exact (hbD' _).1
    · intro j k
      rcases j with ⟨j, hj⟩
      rcases k with ⟨k, hk⟩
      cases j with
      | zero =>
        dsimp only [b', ↓reduceDIte]
        cases k with
        | zero =>
          simp only [Fin.getElem_fin, List.getElem_cons_zero, decide_true]
          exact hv'.2.1
        | succ k' =>
          have hkl : k' < p.length := by simp only [List.length_cons] at hk; omega
          simp only [Fin.getElem_fin, List.getElem_cons_succ, Fin.mk.injEq, Nat.zero_ne_add_one,
            decide_false]
          exact hv'.2.2.1 ⟨k', hkl⟩ (List.mem_finRange _)
      | succ j' =>
        have hjl : j' < p.length := by simp only [List.length_cons] at hj; omega
        dsimp only [b']
        rw [dif_neg (Nat.succ_ne_zero j')]
        cases k with
        | zero =>
          simp only [Fin.getElem_fin, List.getElem_cons_zero, Fin.mk.injEq, Nat.add_one_ne_zero,
            decide_false]
          exact (hbD' ⟨j', hjl⟩).2 i (by simp)
        | succ k' =>
          have hkl : k' < p.length := by simp only [List.length_cons] at hk; omega
          simp only [Fin.getElem_fin, List.getElem_cons_succ, Nat.add_sub_cancel]
          have hd' := hdiag ⟨j', hjl⟩ ⟨k', hkl⟩
          have hiff : (⟨j', hjl⟩ : Fin p.length) = ⟨k', hkl⟩ ↔
              (⟨j' + 1, hj⟩ : Fin (i :: p).length) = ⟨k' + 1, hk⟩ := by
            simp only [Fin.mk.injEq]; omega
          simpa [hiff] using hd'

/-- Column representation of a linear code `D : Code n` of dimension `r = dim D`.
Each codeword corresponds to a `lam : Word r`, with entry `i` equal to `dot lam (col i)`. -/
theorem column_representation {D : Code n} (hD : Linear D) :
    ∃ (col : Fin n → Word (dim D)),
      (∀ lam : Word (dim D), D (fun i => dot lam (col i))) ∧
      (∀ v : Word n, D v → ∃ lam : Word (dim D), v = fun i => dot lam (col i)) ∧
      (∀ lam : Word (dim D), (∀ i : Fin n, dot lam (col i) = false) → lam = zero (dim D)) := by
  obtain ⟨p, b, _, hplen, hkill, hbD, hdiag⟩ := exists_pivot_basis hD
  let b' : Fin (dim D) → Word n := fun j => b ⟨j.val, by omega⟩
  let col : Fin n → Word (dim D) := fun i j => b' j i
  have hb'D : ∀ j : Fin (dim D), D (b' j) := fun j => hbD ⟨j.val, by omega⟩
  have hdiag' : ∀ j k : Fin (dim D), b' j (p[k.val]'(by omega)) = decide (j = k) := by
    intro j k
    have := hdiag ⟨j.val, by omega⟩ ⟨k.val, by omega⟩
    have hiff : (⟨j.val, by omega⟩ : Fin p.length) = ⟨k.val, by omega⟩ ↔ j = k := by
      constructor
      · intro h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro h; exact Fin.ext (by simpa using congrArg Fin.val h)
    simpa [b', hiff] using this
  let comb (lam : Word (dim D)) : Word n :=
    (List.finRange (dim D)).foldr (fun j acc => if lam j then b' j ⊞ acc else acc) (zero n)
  have comb_spec : ∀ (l : List (Fin (dim D))) (lam : Word (dim D)),
      let w := l.foldr (fun j acc => if lam j then b' j ⊞ acc else acc) (zero n)
      D w ∧ ∀ i : Fin n, w i = decide ((l.filter (fun j => lam j && b' j i)).length % 2 = 1) := by
    intro l lam
    induction l with
    | nil => exact ⟨hD.zero_mem, fun _ => rfl⟩
    | cons a l ih =>
      obtain ⟨ihD, ihval⟩ := ih
      simp only [List.foldr_cons, List.filter_cons]
      cases hlama : lam a with
      | false =>
        exact ⟨ihD, fun i => by simpa [hlama] using ihval i⟩
      | true =>
        refine ⟨hD.add_mem (hb'D a) ihD, fun i => ?_⟩
        simp only [Bool.true_and]
        cases hbi : b' a i with
        | false =>
          change (b' a ⊞ _) i = _
          rw [plus_apply, hbi, Bool.false_xor]
          exact ihval i
        | true =>
          change (b' a ⊞ _) i = _
          rw [plus_apply, hbi, Bool.true_xor, ihval i]
          simp only [↓reduceIte, List.length_cons]
          cases hmod : decide ((List.filter (fun j => lam j && b' j i) l).length % 2 = 1)
          · simp only [decide_eq_false_iff_not] at hmod
            simp only [Bool.not_false]
            exact (decide_eq_true (by omega)).symm
          · simp only [decide_eq_true_eq] at hmod
            simp only [Bool.not_true]
            exact (decide_eq_false (by omega)).symm
  have comb_eq : ∀ (lam : Word (dim D)), comb lam = fun i => dot lam (col i) := by
    intro lam
    funext i
    dsimp only [comb]
    rw [(comb_spec (List.finRange (dim D)) lam).2 i]
    unfold dot size indices col
    congr 3
    apply congrArg List.length
    apply List.filter_congr
    intro j _
    cases h1 : lam j <;> cases h2 : b' j i <;> simp [h1, h2]
  refine ⟨col, ?_, ?_, ?_⟩
  · intro lam
    rw [← comb_eq lam]
    exact (comb_spec (List.finRange (dim D)) lam).1
  · intro v hv
    let lam : Word (dim D) := fun j => v (p[j.val]'(by omega))
    refine ⟨lam, ?_⟩
    have hdiff : cut D p (v ⊞ comb lam) := by
      refine ⟨hD.add_mem hv (comb_spec (List.finRange (dim D)) lam).1, ?_⟩
      intro x hx
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      have hkp : k < dim D := by omega
      have hck : comb lam (p[k]) = lam ⟨k, hkp⟩ := by
        rw [comb_eq lam]
        dsimp only
        have hcol : col (p[k]) = unit ⟨k, hkp⟩ := by
          funext j
          simp only [col, unit]
          rw [hdiag' j ⟨k, hkp⟩]
          by_cases h : j = ⟨k, hkp⟩ <;> simp [h, Ne.symm]
        rw [hcol, dot_comm, dot_unit]
      simp [plus_apply, hck, lam]
    have h0 := hkill _ hdiff
    have heq : v = comb lam := by
      funext i
      have := congrFun h0 i
      simpa [zero, plus_apply] using this
    rw [heq, comb_eq lam]
  · intro lam h0
    funext k
    have := h0 (p[k.val]'(by omega))
    have hcol : col (p[k.val]'(by omega)) = unit k := by
      funext j
      simp only [col, unit]
      rw [hdiag' j k]
      by_cases h : j = k <;> simp [h, Ne.symm]
    rw [hcol, dot_comm, dot_unit] at this
    exact this

end
end FJ.BinaryShadows