import FJ.Combinatorics.MaximalDeterminants.NearSign

/-! Locating the exceptional rows within a single sign change of
their signed orthogonal completions. -/

namespace FJ.MaxDet.Band

variable {α β : Type} [DecidableEq α] [DecidableEq β] {I K T : List α} {J : List β}
  {H : Matrix α β} {n : Rat} {i : α} {x y : β → Rat}

def Near (J : List β) (x z : β → Rat) :=
  ∃ j ∈ J, ∃ s : Rat, Sign s ∧ ∀ l ∈ J, changeSign z j l = s*x l

omit [DecidableEq β] in
theorem Split.one_cost (t : Split I J H K T) (g : Shape I J H n) (h : High I J H n) (hi : i ∈ K) :
    total T (fun k => dot J (H k) (H i)*dot J (H k) (H i)) ≤ 9*n := by
  let A := dev J H n
  have q := term_le_total (l := K) (f := rowCost T A) (fun _ _ => dot_nonneg _ _) hi
  have v := g.q_bound h
  rw [t.energy g] at v
  have w : rowCost T A i = total T (fun k => dot J (H k) (H i)*dot J (H k) (H i)) := by
    apply total_congr
    intro k hk
    have d : i ≠ k := fun e => (t.nodup g).2.2 i hi (e.symm ▸ hk)
    have f : A i k = dot J (H k) (H i) := by
      unfold A dev subM diag
      rw [δ_zero d,gram_at,dot_comm]; grind
    rw [f]
  rw [← w]
  change rowCost T A i ≤ FJ.MaxDet.energy K T A at q
  have := energy_nonneg K K A
  have := energy_nonneg T T A
  unfold A at *
  grind

omit [DecidableEq α] in
theorem Split.near (t : Split I J H K T) (g : Shape I J H n) (hi : i ∈ K)
    (u : Perpendicular T J H x) (q : ∃ s : Rat, Sign s ∧ n-6 < s*dot J x (H i)) :
    Near J x (H i) := by
  obtain ⟨s,a,b⟩ := q
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil T (by
    have p : 0 < K.length := List.length_pos_of_mem hi
    have := t.order; intro w; rw [w,List.length_nil] at this; omega)
  have f : prod J (fun l => s*x l) = rowSign J H j := by
    have v := same_product g.four (g.signs _ (t.right hj)) u.1 (u.2 j hj)
    rw [prod_times J (fun _ => s) x,prod_const,a.even_pow (by have := g.four; omega),Rat.one_mul]
    exact v.symm
  have r := g.signs i (t.left hi)
  have p := close_exact (x := fun l => s*x l) (fun l hl => a.mul (u.1 l hl)) r
    (by rw [f]; exact Ne.symm (t.different _ hi _ hj)) (by rw [dot_smul,g.size]; exact b)
  obtain ⟨l,hl,e⟩ := one_difference (fun l hl => a.mul (u.1 l hl)) r p
  exact ⟨l,hl,s,a,e⟩

theorem Split.completion_one (t : Split I J H K T) (g : Shape I J H n) (h : High I J H n)
    (hi : i ∈ K) (k : K.length = 1) (r : Hadamard T J H) (u : Perpendicular T J H x) :
    Near J x (H i) := by
  have v := t.perm.length_eq
  rw [List.length_append,k,g.equal] at v
  have b := t.one_cost g h hi
  have e := r.parseval_one (t.nodup g).2.1 g.cols (by omega) (g.signs _ (t.left hi)) u
  rw [g.size] at e
  apply t.near g hi u
  obtain ⟨s,a,p⟩ := sign_orient (dot J x (H i))
  refine ⟨s,a,?_⟩
  have q := g.large
  apply Rat.not_le.mp
  intro f
  have m := mul_mono p p f f
  rw [a.square_mul] at m
  grind

theorem Split.completion_two (t : Split I J H K T) (g : Shape I J H n) (h : High I J H n)
    (hi : i ∈ K) (k : K.length = 2) (u : Perpendicular T J H x) (v : Perpendicular T J H y)
    (e : dot J x y = 0) : Near J x (H i) ∨ Near J y (H i) := by
  have r := t.two_orthogonal g h k
  have w := t.perm.length_eq
  rw [List.length_append,k,g.equal] at w
  have b := t.one_cost g h hi
  have a := r.parseval_two (t.nodup g).2.1 g.cols (by omega) (g.signs _ (t.left hi)) u v e
  rw [g.size] at a
  exact (pair_near_sign u.1 v.1 (g.signs i (t.left hi)) e g.size g.large (by grind)).imp
    (t.near g hi u) (t.near g hi v)

end FJ.MaxDet.Band
