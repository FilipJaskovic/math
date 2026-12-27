import FJ.Combinatorics.MaximalDeterminants.BandSplit

/-! The three cases in the leading band. -/

namespace FJ.MaxDet.Band

variable {α β : Type} {I K T : List α} {J L U : List β} {H : Matrix α β} {n : Rat}

theorem Split.product (t : Split I J H K T) (g : Shape I J H n) :
    prod I (rowSign J H) = (-1)^K.length := by
  have v := g.four
  have p := t.perm.length_eq
  rw [List.length_append,g.equal] at p
  have w := t.order
  have r := g.width
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil T (by intro a; rw [a,List.length_nil] at p w; omega)
  have f : ∀ i ∈ K, rowSign J H i = (-1)*rowSign J H j := by
    intro i hi
    have e := t.different i hi j hj
    have u := g.signs.row (t.left hi)
    have z := g.signs.row (t.right hj)
    unfold Sign at u z; grind
  have z : ∀ i ∈ T, rowSign J H i = rowSign J H j := fun i hi => t.second i hi j hj
  rw [← prod_perm t.perm,prod_append,prod_congr f,prod_congr z,prod_times K (fun _ => -1)
    (fun _ => rowSign J H j),Rat.mul_assoc,← prod_append,prod_const,prod_const,
    List.length_append,p,(g.signs.row (t.right hj)).even_pow (by omega),Rat.mul_one]

theorem Split.parity (t : Split I J H K T) (u : Split J I (transpose H) L U)
    (g : Shape I J H n) : K.length%2 = L.length%2 := by
  have f : prod I (rowSign J H) = prod J (rowSign I (transpose H)) := prod_comm I J H
  rw [t.product g,u.product g.transposed,neg_pow,neg_pow] at f
  grind

theorem Split.uniform (t : Split I J H K T) (z : K.length = 0) : Uniform I J H := by
  have p : I ⊆ T := by
    have u := t.perm.symm.subset
    rwa [List.eq_nil_of_length_eq_zero z,List.nil_append] at u
  exact fun _ hi _ hj => t.second _ (p hi) _ (p hj)

theorem Split.exclusive (t : Split I J H K T) (u : Split J I (transpose H) L U)
    (g : Shape I J H n) [DecidableEq α] [DecidableEq β] (h : High I J H n) :
    (Uniform I J H ∧ Uniform J I (transpose H)) ∨ K.length = 2 ∨ L.length = 2 ∨
      (K.length = 1 ∧ L.length = 1) := by
  have a := t.le_two g h
  have b := u.le_two g.transposed (h.transposed g)
  have c := t.parity u g
  by_cases z : K.length = 0 ∧ L.length = 0
  · exact .inl ⟨t.uniform z.1,u.uniform z.2⟩
  right; omega

end FJ.MaxDet.Band
