import FJ.Combinatorics.MaximalDeterminants.Leaves

/-! A support uncertainty bound for sign matrices measured by Gram error. -/

namespace FJ.MaxDet

variable {α β : Type} {I S : List α} {J L M : List β} {H : Matrix α β}
  {x : α → Rat} {n b : Rat}

theorem energy_subset (H : Matrix α β) (d : S.Nodup) (e : L.Nodup) (s : S ⊆ I) (t : L ⊆ J) :
    energy S L H ≤ energy I J H := by
  refine Rat.le_trans ?_ (total_subset (f := fun i => dot J (H i) (H i)) d s
    (fun _ _ => dot_nonneg _ _))
  apply total_mono
  intro i _
  exact total_subset e t (fun _ _ => sq_nonneg _)

theorem sparse_gain (g : Signs H S J) (p : (M++L).Perm J)
    (u : ∀ j ∈ M, mv S (transpose H) x j = 0) :
    gain S J H x ≤ (S.length : Rat)*L.length * dot S x x := by
  let y := mv S (transpose H) x
  have v (j : β) (hj : j ∈ L) : y j*y j ≤ S.length * dot S x x := by
    have e := cauchy_dot S (transpose H j) x
    rw [← gram_at,g.transposed.diag (p.subset (List.mem_append_right _ hj))] at e
    exact e
  have t := total_mono v
  have z : ∀ j ∈ M, y j*y j = 0 := fun j hj => by unfold y; rw [u j hj,Rat.mul_zero]
  rw [total_const] at t
  change total J (fun j => y j*y j) ≤ _
  rw [← total_perm p,total_append,total_congr z,total_const]
  grind

theorem support_product [DecidableEq α] (g : Signs H I J) (d : S.Nodup) (s : S ⊆ I)
    (v : 0 ≤ b) (h : energy I I (subM (gram J H) (diag fun _ => n)) ≤ b*b)
    (p : (M++L).Perm J) (q : 0 < dot S x x)
    (u : ∀ j ∈ M, mv S (transpose H) x j = 0) :
    n-b ≤ (S.length : Rat)*L.length := by
  have f := (form_control v (Rat.le_trans (energy_subset _ d d s s) h) x).1
  rw [form_sub,form_gram,form_diag d,mul_total] at f
  have r := sparse_gain (H := H) (fun _ hi => g _ (s hi)) p u
  apply Rat.le_of_mul_le_mul_right _ q
  unfold dot at f r ⊢
  grind

namespace Band.SingletonCase

variable [DecidableEq α] [DecidableEq β] {T : List α} {U : List β} {a i : α} {c : β}
  (g : SingletonCase I J H n a c T U)
include g

theorem uncertainty (hi : i ∈ activeRows T J H n) :
    13*n/15 ≤ ((degree T (quarter J H n) i : Rat)+1) *
      (((activeRows U I (transpose H) n).length : Rat)+1) := by
  let A := quarter J H n
  let N := neighbors T A i
  let D := quietRows U I (transpose H) n
  let R := activeRows U I (transpose H) n
  obtain ⟨b,w⟩ := g.relation (mem_noisy.mp hi).1
  let x (k : α) := if k = a then -b else A i k
  have p : (D++(R++[c])).Perm J := by
    have t : (D++R).Perm U := quiet_perm U _
    rw [← List.append_assoc]
    exact (t.append_right [c]).trans (List.perm_append_comm.trans g.col.perm)
  have f (k : α) (hk : k ∈ N) : x k = A i k :=
    if_neg (by have := (mem_neighbors.mp hk).1; have := g.row_out; grind)
  have q : ∀ j ∈ D, mv (a::N) (transpose H) x j = 0 := by
    intro j hj
    rw [mv,dot,total_cons,total_congr (l := N) (g := fun k => A i k*H k j)
      (fun k hk => by rw [f k hk]; exact Rat.mul_comm _ _)]
    have t : total N (fun k => A i k*H k j) = b*H a j := w j hj
    rw [t,show x a = -b by simp [x]]; unfold transpose; grind
  have z : 0 < dot (a::N) x x := by
    obtain ⟨k,hk⟩ := List.exists_mem_of_ne_nil N (by
      have u : 0 < N.length := degree_positive hi; intro t; simp [t] at u)
    exact dot_pos (List.mem_cons_of_mem _ hk) (by rw [f k hk]; exact (mem_neighbors.mp hk).2)
  have r : (a::N).Nodup := List.nodup_cons.mpr
    ⟨fun h => g.row_out (mem_neighbors.mp h).1,g.row_nd.filter _⟩
  have v := support_product g.signs r
    (List.cons_subset.mpr ⟨g.row_mem,fun _ h => g.row.right (mem_neighbors.mp h).1⟩)
    (by have := g.pos; grind) (g.small g.high) p z q
  simp only [List.length_cons,List.length_append,List.length_nil,Rat.natCast_add] at v
  unfold degree
  unfold N R A at v
  grind

end Band.SingletonCase
end FJ.MaxDet
