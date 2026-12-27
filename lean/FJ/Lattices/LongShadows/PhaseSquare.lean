import FJ.Lattices.LongShadows.DescentCircle

/-!
# A signed sum of squares

For rows indexed by a list, a symmetric kernel with positive diagonal
is nonnegative in total whenever a negative entry identifies opposite
rows. Equality forces cancellation of every test function that also
changes sign on such pairs. The proof cancels pairs directly and needs
no choice of coset representatives.
-/
namespace FJ.Lattices.LongShadows.Phase

open Classical

variable {N : Nat} (F : RootField N) {α : Type}

def evalSum (s : List α) (v : α → F.Carrier) : F.Carrier :=
  s.foldr (fun a z => F.add (v a) z) F.zero

theorem evalSum_nil (v : α → F.Carrier) : evalSum F [] v = F.zero := rfl

theorem evalSum_cons (s : List α) (a : α) (v : α → F.Carrier) :
    evalSum F (a :: s) v = F.add (v a) (evalSum F s v) := rfl

theorem evalSum_perm {s t : List α} (e : s.Perm t) (v : α → F.Carrier) :
    evalSum F s v = evalSum F t v := by
  induction e with
  | nil => rfl
  | cons a _ ih => rw [evalSum_cons, evalSum_cons, ih]
  | swap a b l =>
    simp only [evalSum_cons]
    rw [← F.add_assoc, F.add_comm (v b), F.add_assoc]
  | trans _ _ ih ih' => exact ih.trans ih'

theorem evalSum_append (s t : List α) (v : α → F.Carrier) :
    evalSum F (s ++ t) v = F.add (evalSum F s v) (evalSum F t v) := by
  induction s with
  | nil => rw [List.nil_append, evalSum_nil, F.zero_add]
  | cons a l ih => rw [List.cons_append, evalSum_cons, ih, evalSum_cons, F.add_assoc]

theorem evalSum_map {β : Type} (s : List β) (f : β → α) (v : α → F.Carrier) :
    evalSum F (s.map f) v = evalSum F s (fun a => v (f a)) := by
  simp only [evalSum, List.foldr_map]

theorem evalSum_mul (s : List α) (a : F.Carrier) (v : α → F.Carrier) :
    evalSum F s (fun x => F.mul a (v x)) = F.mul a (evalSum F s v) := by
  induction s with
  | nil => rw [evalSum_nil, evalSum_nil, F.mul_zero]
  | cons x l ih => rw [evalSum_cons, ih, evalSum_cons, F.mul_add]

private def total (K : α → α → Int) (s : List α) : Int :=
  sumListInt (s.map fun x => sumListInt (s.map (K x)))

private theorem int_perm {s t : List α} (e : s.Perm t) (v : α → Int) :
    sumListInt (s.map v) = sumListInt (t.map v) := by
  induction e with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap a b l => simp; omega
  | trans _ _ ih ih' => exact ih.trans ih'

private theorem total_perm {s t : List α} (e : s.Perm t) (K : α → α → Int) :
    total K s = total K t := by
  unfold total
  rw [int_perm e]
  exact sumListInt_map_congr t (fun _ _ => int_perm e _)

private theorem add_row (K : α → α → Int) (sym : ∀ x y, K x y = K y x)
    (x : α) (s : List α) :
    total K (x :: s) = K x x + 2 * sumListInt (s.map (K x)) + total K s := by
  simp only [total, List.map_cons, sumListInt_cons, sumListInt_map_add]
  rw [sumListInt_map_congr s (f := fun y => K y x) (g := K x) (fun y _ => sym y x)]
  omega

private theorem remove_pair (K : α → α → Int) (sym : ∀ x y, K x y = K y x)
    (x y : α) (s : List α) (cancel : ∀ z, K x z = - K y z) :
    total K (x :: y :: s) = total K s := by
  have he : sumListInt (s.map (K x)) = -sumListInt (s.map (K y)) :=
    (sumListInt_map_congr s (g := fun z => -K y z) (fun z _ => cancel z)).trans
      (sumListInt_map_neg s (K y))
  rw [add_row K sym, add_row K sym, List.map_cons, sumListInt_cons, he]
  have := cancel x
  have := cancel y
  have := sym y x
  omega

private theorem sum_nonneg (s : List α) (v : α → Int) (h : ∀ x ∈ s, 0 ≤ v x) :
    0 ≤ sumListInt (s.map v) := by
  induction s with
  | nil => simp
  | cons x l ih =>
    exact Int.add_nonneg (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

/-- An opposite pair can be deleted without changing either sum. -/
theorem signed_square (K : α → α → Int) (v : α → F.Carrier)
    (sym : ∀ x y, K x y = K y x) (diag : ∀ x, 0 < K x x)
    (cancel : ∀ x y, K x y < 0 → (∀ z, K x z = -K y z) ∧ F.add (v x) (v y) = F.zero)
    (s : List α) :
    0 ≤ sumListInt (s.map fun x => sumListInt (s.map (K x))) ∧
    (sumListInt (s.map fun x => sumListInt (s.map (K x))) = 0 → evalSum F s v = F.zero) := by
  change 0 ≤ total K s ∧ (total K s = 0 → evalSum F s v = F.zero)
  suffices hh : ∀ k (l : List α), l.length = k →
      0 ≤ total K l ∧ (total K l = 0 → evalSum F l v = F.zero) from hh _ s rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro l hl
    cases l with
    | nil => exact ⟨Int.le_refl _, fun _ => rfl⟩
    | cons x l =>
      by_cases he : ∃ y ∈ l, K x y < 0
      · obtain ⟨y, hy, hx⟩ := he
        obtain ⟨hc, hv⟩ := cancel x y hx
        have hp := List.Perm.cons x (List.perm_cons_erase hy)
        rw [total_perm hp K, remove_pair K sym x y _ hc, evalSum_perm F hp, evalSum_cons,
          evalSum_cons, ← F.add_assoc, hv, F.zero_add]
        exact ih (l.erase y).length (by simp only [List.length_erase_of_mem hy]; simp at hl; omega)
          (l.erase y) rfl
      · have hb := sum_nonneg l (K x) (fun y hy => Int.le_of_not_gt (fun h => he ⟨y, hy, h⟩))
        have hn := (ih l.length (by simp at hl; omega) l rfl).1
        rw [add_row K sym]
        have := diag x
        exact ⟨by omega, fun h => False.elim (by omega)⟩

end FJ.Lattices.LongShadows.Phase
