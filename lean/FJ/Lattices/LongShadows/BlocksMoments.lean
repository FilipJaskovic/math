import FJ.Lattices.LongShadows.BlocksBasic
import FJ.Lattices.LongShadows.LayerIsometry

/-!
# Choosing signs outside a prescribed set

Expand one linear factor by the first-layer isometry. A nonzero sum
requires a form whose coefficient is nonzero, so any prescribed axes
perpendicular to the original factor are automatically excluded. We use
this twice for the replacement and successively on the affine selector.
-/

namespace FJ.Lattices.LongShadows.IntLattice.Blocks

variable {n : Nat} {L : IntLattice n} {a w : IntVec n}
  {p q : RatVec n} {D s : List (RatVec n)}

private theorem expand_one (ha : L.ExternalFor a w) (μ : IntVec n → Rat)
    (hp : ∀ v ∈ D, L.dotQ v p = 0)
    (hne : sumListRat ((L.shortestLifts w).map fun x => μ x * L.dotQ p (ofInt x)) ≠ 0) :
    ∃ u, Form L a w u ∧ u ∉ D ∧
      sumListRat ((L.shortestLifts w).map fun x => μ x * L.dotQ u (ofInt x)) ≠ 0 := by
  obtain ⟨t⟩ := L.exists_layerTest ha.left_shortest
  apply Classical.byContradiction
  intro h
  apply hne
  rw [sumListRat_map_congr _ (fun x hx => by
    rw [t.expand ha p (L.U_of_lift hx), ← sumListRat_map_mul_left])]
  rw [sumListRat_map_swap]
  apply sumListRat_map_zero
  intro z hz
  let u := L.projU w (ofInt z)
  have hu : Form L a w u := ⟨z, L.mem_firstLayer.mp hz, rfl⟩
  have he : t.weight z * L.dotQ p u *
      sumListRat ((L.shortestLifts w).map fun x => μ x * L.dotQ u (ofInt x)) = 0 := by
    by_cases hm : u ∈ D
    · rw [L.dotQ_comm, hp u hm, Rat.mul_zero, Rat.zero_mul]
    · have hzero := Classical.byContradiction fun hzero => h ⟨u, hu, hm, hzero⟩
      rw [hzero, Rat.mul_zero]
  apply Eq.trans _ he
  rw [← sumListRat_map_mul_left]
  apply sumListRat_map_congr
  intro x _
  unfold u
  grind

/-- Two arbitrary linear factors can be replaced by two first-layer
forms without using any of the excluded axes. -/
theorem expand_pair (ha : L.ExternalFor a w)
    (horth : ∀ v ∈ D, L.dotQ v p = 0 ∧ L.dotQ v q = 0)
    (hne : sumListRat ((L.shortestLifts w).map fun x =>
      L.ordinarySign w x * L.dotQ p (ofInt x) * L.dotQ q (ofInt x) * product L s x) ≠ 0) :
    ∃ u v, Form L a w u ∧ Form L a w v ∧ u ∉ D ∧ v ∉ D ∧ moment L w (u :: v :: s) ≠ 0 := by
  let μ := fun x => L.ordinarySign w x * L.dotQ q (ofInt x) * product L s x
  have hμ : sumListRat ((L.shortestLifts w).map fun x => μ x * L.dotQ p (ofInt x)) ≠ 0 := by
    intro hz
    exact hne ((sumListRat_map_congr _ (fun x _ => by unfold μ; grind)).trans hz)
  obtain ⟨u, hu, htu, hnu⟩ := expand_one ha μ (fun v hv => (horth v hv).1) hμ
  let ν := fun x => L.ordinarySign w x * L.dotQ u (ofInt x) * product L s x
  have hν : sumListRat ((L.shortestLifts w).map fun x => ν x * L.dotQ q (ofInt x)) ≠ 0 := by
    intro hz
    exact hnu ((sumListRat_map_congr _ (fun x _ => by unfold μ ν; grind)).trans hz)
  obtain ⟨v, hv, htv, hnv⟩ := expand_one ha ν (fun v hv => (horth v hv).2) hν
  refine ⟨u, v, hu, hv, htu, htv, fun hz => ?_⟩
  apply hnv
  unfold moment at hz
  apply Eq.trans _ hz
  apply sumListRat_map_congr
  intro x _
  simp only [ν, product, List.map_cons, List.prod_cons]
  grind

/-- Product of translates of a fixed linear form. -/
def affine (L : IntLattice n) (p : RatVec n) (cs : List Rat) (x : RatVec n) : Rat :=
  cs.foldr (fun c acc => (L.dotQ p x + c) * acc) 1

private noncomputable def mixed (L : IntLattice n) (w : IntVec n) (p : RatVec n)
    (cs : List Rat) (s : List (RatVec n)) : Rat :=
  sumListRat ((L.shortestLifts w).map fun x =>
    L.ordinarySign w x * product L s x * affine L p cs (ofInt x))

private theorem linear_poly (L : IntLattice n) (u : RatVec n) :
    PolyFun n 1 (fun x => L.dotQ u x) := by
  rw [show (fun x => L.dotQ u x) = fun x => L.dotQ x u from funext fun _ => L.dotQ_comm _ _]
  exact PolyFun.dot_form _ _

private theorem mixed_vanishes (hw : L.IsShortest w) {cs : List Rat}
    (hd : s.length + cs.length < L.sigma w) : mixed L w p cs s = 0 := by
  have h₁ := PolyFun.listProd s (fun u x => L.dotQ u x) (fun u _ => linear_poly L u)
  have h₂ : PolyFun n cs.length (affine L p cs) :=
    PolyFun.listProd cs (fun c x => L.dotQ p x + c)
      (fun c _ => PolyFun.add (linear_poly L p) (PolyFun.const _ c))
  have hz := L.twistedOrder_vanishes hw (SignChar.trivial n) hd (PolyFun.mul h₁ h₂)
  simpa only [mixed, product, List.prod_eq_foldr, List.foldr_map, twistedSign,
    SignChar.trivial, Rat.intCast_one, Rat.mul_one, Rat.mul_assoc] using hz

private theorem affine_step (ha : L.ExternalFor a w) (hp : ∀ v ∈ D, L.dotQ v p = 0)
    {c : Rat} {cs : List Rat} (hd : s.length + cs.length < L.sigma w)
    (hne : mixed L w p (c :: cs) s ≠ 0) :
    ∃ u, Form L a w u ∧ u ∉ D ∧ mixed L w p cs (u :: s) ≠ 0 := by
  let μ := fun x => L.ordinarySign w x * product L s x * affine L p cs (ofInt x)
  have hμ : sumListRat ((L.shortestLifts w).map fun x => μ x * L.dotQ p (ofInt x)) ≠ 0 := by
    intro hz
    apply hne
    have hh : mixed L w p (c :: cs) s =
        sumListRat ((L.shortestLifts w).map fun x => μ x * L.dotQ p (ofInt x)) +
        c * mixed L w p cs s := by
      unfold mixed
      rw [← sumListRat_map_mul_left, ← sumListRat_map_add]
      apply sumListRat_map_congr
      intro x _
      simp only [μ, affine, List.foldr_cons]
      grind
    rw [hh, hz, mixed_vanishes ha.right_shortest hd, Rat.mul_zero, Rat.add_zero]
  obtain ⟨u, hu, hn, hnu⟩ := expand_one ha μ hp hμ
  refine ⟨u, hu, hn, fun hz => ?_⟩
  apply hnu
  apply Eq.trans _ hz
  apply sumListRat_map_congr
  intro x _
  simp only [μ, product, List.map_cons, List.prod_cons]
  grind

/-- If a product of translates is a nonzero moment of first possible
degree, its linear factors yield a leading list disjoint from `D`. -/
theorem expand_affine (ha : L.ExternalFor a w) (hp : ∀ v ∈ D, L.dotQ v p = 0)
    (cs : List Rat) (hd : cs.length = L.sigma w)
    (hne : sumListRat ((L.shortestLifts w).map fun x =>
      L.ordinarySign w x * affine L p cs (ofInt x)) ≠ 0) :
    ∃ t, Lead L a w t ∧ ∀ v ∈ t, v ∉ D := by
  have go : ∀ (cs : List Rat) (s : List (RatVec n)), s.length + cs.length = L.sigma w →
      (∀ v ∈ s, Form L a w v ∧ v ∉ D) → mixed L w p cs s ≠ 0 →
      ∃ t, Lead L a w t ∧ ∀ v ∈ t, v ∉ D := by
    intro cs
    induction cs with
    | nil =>
      intro s hs hv hn
      refine ⟨s, ⟨hs, fun v h => (hv v h).1, ?_⟩, fun v h => (hv v h).2⟩
      simpa only [mixed, affine, List.foldr_nil, Rat.mul_one, moment] using hn
    | cons c cs ih =>
      intro s hs hv hn
      rw [List.length_cons] at hs
      obtain ⟨u, hu, hd, he⟩ := affine_step ha hp (by omega) hn
      refine ih (u :: s) (by rw [List.length_cons]; omega) ?_ he
      intro v h
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨hu, hd⟩
      · exact hv _ h
  apply go cs [] (by simp [hd]) (by simp)
  simpa only [mixed, product, List.map_nil, List.prod_nil, Rat.mul_one] using hne

end FJ.Lattices.LongShadows.IntLattice.Blocks
