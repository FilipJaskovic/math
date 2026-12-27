import FJ.Combinatorics.MaximalDeterminants.PairParity

/-! The exact simultaneous row and column deletion criterion. -/

namespace FJ.MaxDet.Design

variable {α : Type} [DecidableEq α] {I : List α} {B : Matrix α α} {n : Nat}
  {K : List (Column α)}

theorem positive_small (h : SkewCore I B) (d : I.Nodup) (o : I.length%4 = 3)
    (l : 12 ≤ I.length) (g : Cut (transpose (matrix B)) (columns I) (rows I) K n 1)
    (u : n ≤ 10) (e : n%2 = 0) : n%4 = 0 := by
  have a := from_cut g (.inl rfl)
  have f := strip_length g.1
  have b := g.2.2.1
  have c := a.pairs_mod_four h d o l (by omega) (by intro; contradiction)
  omega

theorem order_odd (q : Nat) : order q %2 = 1 := by
  rw [order,Nat.mul_assoc]; omega

theorem negative_odd (h : SkewCore I B) (d : I.Nodup) (o : I.length%2 = 1)
    (g : Cut (transpose (matrix B)) (columns I) (rows I) K n (-1)) : n%2 = 1 := by
  have v := full_products h d o
  have e := prod_comm K (rows I) (transpose (matrix B))
  have a (k : Column α) (hk : k ∈ K) : prod (rows I) (transpose (matrix B) k) = -1 :=
    v.2 k (g.2.1 hk)
  rw [prod_congr a,prod_const,g.2.2.1,prod_congr g.2.2.2,prod_const,row_count,neg_pow,neg_pow,
    order_odd] at e
  grind

/-- The obstructions only need a skew core. The two doublings
in the construction are needed for sufficiency. -/
theorem necessary (h : SkewCore I B) (d : I.Nodup) (o : I.length%4 = 3)
    (l : 12 ≤ I.length) (g : Cut (transpose (matrix B)) (columns I) (rows I) K n (-1)) :
    9 ≤ n ∧ n ≤ order I.length ∧ n%2 = 1 ∧ order I.length - n ∉ [2,6,10] := by
  classical
  have v := negative_odd h d (by omega) g
  have w := subset_length g.2.1 g.1
  rw [col_count,g.2.2.1] at w
  refine ⟨?_,w,v,?_⟩
  · apply Classical.byContradiction
    intro e
    have a := from_cut g (.inr rfl)
    have f := strip_length g.1
    have b := g.2.2.1
    have z := (a.empty_forces h d o l (by omega) (by intro; omega)).1
    contradiction
  intro u
  have r := g.remaining (col_unique d) (.inr rfl) (full_products h d (by omega)).1
  rw [col_count] at r
  simp at u
  have z := positive_small h d o l r (by omega) (by omega)
  omega

theorem deletion_iff (h : SkewCore I B) (d : I.Nodup) (p : 3 ≤ I.length) (n : Nat) :
    let V := domain I
    let W := matrix (twiceCore B)
    ((∃ K, Cut W (rows V) (columns V) K n (-1)) ∧
      ∃ L, Cut (transpose W) (columns V) (rows V) L n (-1)) ↔
      9 ≤ n ∧ n ≤ order V.length ∧ n%2 = 1 ∧ order V.length - n ∉ [2,6,10] := by
  have a : (domain I).length = 4*I.length+3 := by unfold domain; rw [double_size,double_size]; omega
  constructor
  · rintro ⟨_,K,g⟩
    exact necessary (twice_skew h d) (double_unique (double_unique d)) (by omega) (by omega) g
  rintro ⟨b,c,e,f⟩
  exact odd_deletions h d p n b c e fun _ hi x => f (x.symm ▸ hi)

end FJ.MaxDet.Design
