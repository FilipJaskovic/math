import FJ.Combinatorics.PartialHadamards.OuterSubgroup

/-!
# Orthogonality in the outer coordinates

Within one block the mixed products involving the infinity coordinate
simplify by the zero-sum conditions. Across all blocks they cancel by
the mixed Gram identity. The resulting factor is exactly the ratio of
the global and local widths.
-/
namespace FJ.Combinatorics.PartialHadamards.OuterDesign

open FJ.Lattices.LongShadows

variable {p q u N : Nat} (D : OuterDesign q u N) {δ : IntVec (N*q)}

private theorem sum_const (c : Int) :
    sumFinInt (fun _ : Fin q => c) = (q : Int) * c := by
  rw [← sum_ones q, ← sumFinInt_mul_right]
  exact sumFinInt_congr (fun _ => (Int.one_mul _).symm)

private theorem inner_block (x y r s : Int) {f g : IntVec (q+1)}
    (hf : sumFinInt f = 0) (hg : sumFinInt g = 0) :
    sumFinInt (fun z : Fin q => (x * f 0 - y * f z.succ) * (r * g 0 - s * g z.succ)) =
    x*r * (q * f 0 * g 0) + y*s * sumFinInt (fun z : Fin q => f z.succ * g z.succ) +
      (x*s + y*r) * (f 0 * g 0) := by
  rw [sumFinInt_succ] at hf hg
  have hf' : sumFinInt (fun z : Fin q => f z.succ) = -f 0 := by omega
  have hg' : sumFinInt (fun z : Fin q => g z.succ) = -g 0 := by omega
  calc
    _ = sumFinInt (fun _ : Fin q => x*r * (f 0*g 0)) +
          sumFinInt (fun z : Fin q => y*s * (f z.succ*g z.succ)) -
          sumFinInt (fun z : Fin q => x*s*f 0 * g z.succ) -
          sumFinInt (fun z : Fin q => y*r*g 0 * f z.succ) := by
      rw [← sumFinInt_add, ← sumFinInt_sub, ← sumFinInt_sub]
      apply sumFinInt_congr; intro z; grind
    _ = _ := by
      rw [sum_const, sumFinInt_mul_left, sumFinInt_mul_left, sumFinInt_mul_left, hf', hg']
      grind

/-- Equation (isometric), before the column signs are applied. -/
theorem dot_phi (i j : Fin N) {f g : IntVec (q+1)} (hf : sumFinInt f = 0)
    (hg : sumFinInt g = 0) :
    dotI (D.phi i f) (D.phi j g) =
      if i = j then ((q*u : Nat) : Int) * dotI f g else 0 := by
  calc
    _ = dotI (D.X i) (D.X j) * (q * f 0 * g 0) +
        dotI (D.Y i) (D.Y j) * sumFinInt (fun z : Fin q => f z.succ * g z.succ) +
        (dotI (D.X i) (D.Y j) + dotI (D.Y i) (D.X j)) * (f 0 * g 0) := by
      unfold dotI
      rw [sumFinInt_prod, ← sumFinInt_mul_right, ← sumFinInt_mul_right,
        ← sumFinInt_add (fun k => D.X i k * D.Y j k), ← sumFinInt_mul_right,
        ← sumFinInt_add, ← sumFinInt_add]
      apply sumFinInt_congr
      intro k
      simp only [D.phi_coord]
      exact inner_block _ _ _ _ hf hg
    _ = _ := by
      rw [D.XX, D.YY, D.XY, dotI, sumFinInt_succ]
      by_cases h : i = j <;> simp only [h, ↓reduceIte, Int.natCast_mul] <;> grind

/-- Products within a position are scaled by `q*u`, with no cross terms. -/
theorem dot_embed (hs : IsSign δ) (i j : Fin N) {f g : IntVec (q+1)}
    (hf : sumFinInt f = 0) (hg : sumFinInt g = 0) :
    dotI (D.embed δ i f) (D.embed δ j g) =
      if i = j then ((q*u : Nat) : Int) * dotI f g else 0 :=
  (dotI_flipColumns hs _ _).trans (D.dot_phi i j hf hg)

theorem dot_embed_self (hs : IsSign δ) (i : Fin N) {f g : IntVec (q+1)}
    (hf : sumFinInt f = 0) (hg : sumFinInt g = 0) :
    dotI (D.embed δ i f) (D.embed δ i g) = ((q*u : Nat) : Int) * dotI f g := by
  rw [D.dot_embed hs i i hf hg, if_pos rfl]

theorem dot_combine_embed (hs : IsSign δ) (i : Fin N)
    {f : Fin N → IntVec (q+1)} {g : IntVec (q+1)}
    (hf : ∀ i, sumFinInt (f i) = 0) (hg : sumFinInt g = 0) :
    dotI (D.combine δ f) (D.embed δ i g) = ((q*u : Nat) : Int) * dotI (f i) g := by
  rw [D.combine_as_linComb, dotI_linComb_left]
  apply Eq.trans _ (sumFinInt_single i (fun j => ((q*u : Nat) : Int) * dotI (f j) g))
  apply sumFinInt_congr
  intro j
  rw [D.dot_embed hs j i (hf j) hg, ones, Int.one_mul]

theorem dot_combine (hs : IsSign δ) {f g : Fin N → IntVec (q+1)}
    (hf : ∀ i, sumFinInt (f i) = 0) (hg : ∀ i, sumFinInt (g i) = 0) :
    dotI (D.combine δ f) (D.combine δ g) =
      ((q*u : Nat) : Int) * sumFinInt (fun i => dotI (f i) (g i)) := by
  rw [D.combine_as_linComb δ g, dotI_linComb_right, ← sumFinInt_mul_left]
  apply sumFinInt_congr
  intro i
  rw [ones, Int.one_mul, D.dot_combine_embed hs i hf (hg i)]

private theorem eq_of_dot_sub (f g : IntVec (q+1))
    (he : dotI f (subInt f g) = dotI g (subInt f g)) : f = g := by
  have hz : dotI (subInt f g) (subInt f g) = 0 := by rw [dotI_sub_left, he, Int.sub_self]
  rw [dotI_std] at hz
  have hz' := ((IntLattice.stdLattice _).normI_eq_zero_iff _).mp hz
  funext k
  have : f k - g k = 0 := congrFun hz' k
  omega

theorem embed_inj (h : OuterParameters p q u N) (hs : IsSign δ) (i : Fin N)
    {f g : IntVec (q+1)} (hf : sumFinInt f = 0) (hg : sumFinInt g = 0)
    (he : D.embed δ i f = D.embed δ i g) : f = g := by
  have hz : sumFinInt (subInt f g) = 0 := by unfold subInt; rw [sumFinInt_sub, hf, hg]; rfl
  have hd := D.dot_embed_self hs i hf hz
  rw [he, D.dot_embed_self hs i hg hz] at hd
  exact eq_of_dot_sub f g (Int.eq_of_mul_eq_mul_left (by have := h.b_pos; omega) hd.symm)

/-- Uniqueness of the decomposition on the sum-zero subspaces. -/
theorem combine_inj (h : OuterParameters p q u N) (hs : IsSign δ)
    {f g : Fin N → IntVec (q+1)}
    (hf : ∀ i, sumFinInt (f i) = 0) (hg : ∀ i, sumFinInt (g i) = 0)
    (he : D.combine δ f = D.combine δ g) : f = g := by
  funext i
  have hz : sumFinInt (subInt (f i) (g i)) = 0 := by
    unfold subInt; rw [sumFinInt_sub, hf i, hg i]; rfl
  have hd := D.dot_combine_embed hs i hf hz
  rw [he, D.dot_combine_embed hs i hg hz] at hd
  exact eq_of_dot_sub _ _ (Int.eq_of_mul_eq_mul_left (by have := h.b_pos; omega) hd.symm)

/-- The only possible local tuple for a given sum determines membership. -/
theorem combine_mem_lattice (h : OuterParameters p q u N) (hs : IsSign δ)
    {P : Fin N → IntVec (q+1) → Prop} (hp : ∀ i x, P i x → sumFinInt x = 0)
    {f : Fin N → IntVec (q+1)} (hf : ∀ i, sumFinInt (f i) = 0) :
    D.lattice δ P (D.combine δ f) ↔ ∀ i, P i (f i) := by
  constructor
  · rintro ⟨g, hg, he⟩
    rw [← D.combine_inj h hs (fun i => hp _ _ (hg i)) hf he]
    exact hg
  · exact fun hg => ⟨f, hg, rfl⟩

end FJ.Combinatorics.PartialHadamards.OuterDesign
