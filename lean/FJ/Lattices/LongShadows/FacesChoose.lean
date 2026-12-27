import FJ.Lattices.LongShadows.FacesDefs
import FJ.Lattices.LongShadows.LayerMatch

/-!
# Choosing the factors of a leading moment

Expand a nonzero directional moment one factor at a time in the first
layer. At each step a nonzero sum has a nonzero summand. This avoids
enumerating all monomials or assuming the spanning forms are a basis.
-/
namespace FJ.Lattices.LongShadows.IntLattice

open Classical

/-- Extract a nonzero product moment from a power of a linear combination. -/
theorem exists_product_moment {α β : Type} (X : List α) (P : List β)
    (F : α → Rat) (G : β → α → Rat) (c : β → Rat)
    (hF : ∀ x ∈ X, F x = sumListRat (P.map fun p => c p * G p x))
    (d : Nat) (μ : α → Rat)
    (hne : sumListRat (X.map fun x => μ x * F x ^ d) ≠ 0) :
    ∃ p : Fin d → β, (∀ i, p i ∈ P) ∧
      sumListRat (X.map fun x => μ x * finProdRat (fun i => G (p i) x)) ≠ 0 := by
  induction d generalizing μ with
  | zero =>
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
    simpa [finProdRat, List.finRange] using hne
  | succ d ih =>
    have step : ∃ p ∈ P, sumListRat (X.map fun x => μ x * G p x * F x ^ d) ≠ 0 := by
      apply Classical.byContradiction
      intro h
      apply hne
      calc
        _ = sumListRat (X.map fun x => sumListRat (P.map fun p =>
            c p * (μ x * G p x * F x ^ d))) := by
          apply sumListRat_map_congr
          intro x hx
          rw [Rat.pow_succ, ← Rat.mul_assoc, hF x hx, ← sumListRat_map_mul_left]
          apply sumListRat_map_congr
          intro p _
          rw [← hF x hx]
          grind
        _ = sumListRat (P.map fun p => sumListRat (X.map fun x =>
            c p * (μ x * G p x * F x ^ d))) := sumListRat_map_swap _ _ _
        _ = 0 := by
          apply sumListRat_map_zero
          intro p hp
          have hz : sumListRat (X.map fun x => μ x * G p x * F x ^ d) = 0 :=
            Classical.byContradiction fun hn => h ⟨p, hp, hn⟩
          rw [sumListRat_map_mul_left, hz, Rat.mul_zero]
    obtain ⟨p, hp, hsum⟩ := step
    obtain ⟨q, hq, hn⟩ := ih (fun x => μ x * G p x) hsum
    refine ⟨Fin.cases p q, fun i => Fin.cases hp hq i, ?_⟩
    intro hz
    apply hn
    refine Eq.trans (sumListRat_map_congr _ ?_) hz
    intro x _
    rw [Rat.mul_assoc]
    simp only [finProdRat, List.finRange_succ, List.map_cons, List.foldr_cons, List.map_map,
      Function.comp_def, Fin.cases_zero, Fin.cases_succ]

variable {n : Nat} (L : IntLattice n) {a b w : IntVec n}

/-- The first layer alone supplies a detecting monomial of minimal degree. -/
theorem exists_leading_factors (ha : L.ExternalFor a w) :
    ∃ p : Fin (L.sigma w) → IntVec n, (∀ i, L.FirstLayer a w (p i)) ∧
      sumListRat ((L.shortestLifts w).map fun x => L.ordinarySign w x *
        finProdRat (fun i => L.dotQ (L.projU w (ofInt (p i))) (ofInt x))) ≠ 0 := by
  obtain ⟨z, _, hne⟩ := L.exists_layer_direction ha.right_shortest
  obtain ⟨t⟩ := L.exists_layerTest ha.left_shortest
  let G := fun (p x : IntVec n) => L.dotQ (L.projU w (ofInt p)) (ofInt x)
  let c := fun p => t.weight p * L.dotQ z (L.projU w (ofInt p))
  have hF : ∀ x ∈ L.shortestLifts w, L.dotQ (ofInt x) z =
      sumListRat ((L.firstLayer a w).map fun p => c p * G p x) :=
    fun x hx => (L.bilin.dot_comm _ _).trans (t.expand ha z (L.U_of_lift hx))
  obtain ⟨p, hp, hn⟩ := exists_product_moment _ _ (fun x => L.dotQ (ofInt x) z) G c hF
    (L.sigma w) (L.ordinarySign w) hne
  exact ⟨p, fun i => L.mem_firstLayer.mp (hp i), hn⟩

/-- Equation (choose), with a matched representative in the second family. -/
theorem exists_leadingList (ha : L.ExternalFor a w) (hb : L.ExternalFor b w)
    (hab : L.dotI a b = 0) (hshort : L.IsShortest (addInt (addInt a b) w)) :
    Nonempty (L.LeadingList a b w (L.sigma w)) := by
  obtain ⟨p, hp, hn⟩ := L.exists_leading_factors ha
  obtain ⟨q, hq⟩ := Classical.axiomOfChoice (fun i => (hp i).match_exists ha hb hab hshort)
  exact ⟨{
    ha := ha
    hb := hb
    hab := hab
    hshort := hshort
    length_eq := rfl
    p := p
    q := q
    f := fun i => L.projU w (ofInt (p i))
    p_first := hp
    q_first := fun i => (hq i).1
    matched := fun i => (hq i).2.1
    p_proj := fun _ => rfl
    q_proj := fun i => (hq i).2.2.symm
    moment := hn
  }⟩

end FJ.Lattices.LongShadows.IntLattice
