import FJ.Combinatorics.MaximalDeterminants.RowGraph

/-! With a singleton class on each side, all rows of the ordinary
error block have a common one-dimensional restriction after multiplication by H. -/

namespace FJ.MaxDet.Band

variable {α β : Type} [DecidableEq α] [DecidableEq β] {I T : List α} {J U : List β}
  {H : Matrix α β} {n : Rat} {a i : α} {b j : β}

structure SingletonCase (I : List α) (J : List β) (H : Matrix α β) (n : Rat)
    (a : α) (b : β) (T : List α) (U : List β) : Prop extends Shape I J H n where
  high : High I J H n
  row : Split I J H [a] T
  col : Split J I (transpose H) [b] U

abbrev quietRows (T : List α) (J : List β) (H : Matrix α β) (n : Rat) :=
  quiet T (quarter J H n)
abbrev activeRows (T : List α) (J : List β) (H : Matrix α β) (n : Rat) :=
  noisy T (quarter J H n)

namespace SingletonCase

variable (g : SingletonCase I J H n a b T U)
include g

theorem transposed : SingletonCase J I (transpose H) n b a U T :=
  ⟨g.toShape.transposed,g.high.transposed g.toShape,g.col,g.row⟩

omit [DecidableEq β] in section
theorem row_mem : a ∈ I := g.row.left (by simp)

theorem row_nd : T.Nodup := (g.row.nodup g.toShape).2.1

theorem row_out : a ∉ T := (g.row.nodup g.toShape).2.2 a (by simp)

theorem cost_bound : energy T T (quarter J H n) ≤ 5*n/8+1/2 := by
  have t := g.row.bound g.toShape
  have f := g.row.sizes g.toShape
  have e : energy T T (dev J H n) = 16*energy T T (quarter J H n) := quarter_energy T J H n
  have u := g.q_bound g.high
  simp only [List.length_cons,List.length_nil] at t f
  grind

theorem active_bound : ((activeRows T J H n).length : Rat) ≤ 5*n/8+1/2 :=
  Rat.le_trans (noisy_le (g.row.int_ord g.toShape)) g.cost_bound

theorem partition_size : 1 + ((quietRows T J H n).length : Rat) + (activeRows T J H n).length = n := by
  rw [Rat.add_assoc,← Rat.natCast_add,← List.length_append,(quiet_perm T (quarter J H n)).length_eq]
  simpa using g.row.sizes g.toShape

theorem quiet_bound : 3*n/8-3/2 ≤ ((quietRows T J H n).length : Rat) := by
  have := g.active_bound
  have := g.partition_size
  grind

theorem quiet_mem : ∃ k, k ∈ quietRows T J H n := by
  apply List.exists_mem_of_ne_nil
  intro t
  have v := g.quiet_bound
  rw [t,List.length_nil,Rat.natCast_ofNat] at v
  have := g.large; grind

end
theorem isolated (hi : i ∈ T) (hj : j ∈ quietRows U I (transpose H) n) :
    let A := quarter J H n
    let B := quarter I (transpose H) n
    A i a*H a j + total T (fun k => A i k*H k j) = B j b*H i b := by
  have v := g.link (g.row.right hi) (g.col.right (mem_quiet.mp hj).1)
  unfold transport mm at v
  rw [← total_perm g.row.perm,← total_perm g.col.perm] at v
  simp only [List.singleton_append,total_cons] at v
  rw [total_congr (l := U) (g := fun _ => 0) (fun k hk => by rw [quiet_zero hj hk,Rat.zero_mul]),
    total_const,Rat.mul_zero,Rat.add_zero] at v
  exact v

theorem relation (hi : i ∈ T) :
    let A := quarter J H n
    ∃ c : Rat, ∀ j ∈ quietRows U I (transpose H) n,
      total (neighbors T A i) (fun k => A i k*H k j) = c*H a j := by
  obtain ⟨k,hk⟩ := g.quiet_mem
  have hp := (mem_quiet.mp hk).1
  let A := quarter J H n
  refine ⟨A k a * H k b * H i b - A i a,?_⟩
  intro j hj
  have v := g.isolated hi hj
  have w := g.isolated hp hj
  dsimp only at v w ⊢
  rw [total_congr (l := T) (g := fun _ => 0) (fun l hl => by rw [quiet_zero hk hl,Rat.zero_mul]),
    total_const,Rat.mul_zero,Rat.add_zero] at w
  have := (g.signs k (g.row.right hp) b g.transposed.row_mem).square
  rw [← restrict_neighbors T (quarter J H n) i (fun l => H l j)]
  unfold A
  grind

end SingletonCase
end FJ.MaxDet.Band
