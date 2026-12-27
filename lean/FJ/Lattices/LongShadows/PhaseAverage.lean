import FJ.Lattices.LongShadows.PhaseExtension

/-!
# Strict support by averaging three translates

For each label choose a translation that makes three consecutive
values distinct, or use the identity if no compatible phase can vanish
there. The translations commute. This finite argument neither assumes
a finite quotient nor uses an invariant measure.
-/
namespace FJ.Lattices.LongShadows.Phase

open Classical

section Averaging

variable {ι α : Type} (u : ι → α → α)

private def triple (i : ι) (q : α → Int) (x : α) : Int :=
  q x + q (u i x) + q (u i (u i x))

private theorem triple_comm (hc : ∀ i j x, u i (u j x) = u j (u i x))
    (i j : ι) (q : α → Int) (x : α) :
    triple u i (triple u j q) x = triple u j (triple u i q) x := by
  unfold triple
  simp only [hc i j]
  omega

private theorem triple_sum (i : ι) (q : ι → α → Int) (I : List ι) (x : α) :
    sumListInt (I.map fun j => triple u i (q j) x) =
      triple u i (fun y => sumListInt (I.map fun j => q j y)) x := by
  simp only [triple, sumListInt_map_add]

/-- At the limiting average each three-term estimate is an identity,
even before averaging over the other translations. -/
private theorem average_eq (hc : ∀ i j x, u i (u j x) = u j (u i x))
    (q : ι → α → Int) (I : List ι) (hq : ∀ i x, triple u i (q i) x ≤ 0)
    (ht : ∀ x, 0 ≤ sumListInt (I.map fun j => q j x)) :
    (∀ x, sumListInt (I.map fun j => q j x) = 0) ∧
    ∀ i ∈ I, ∀ x, triple u i (q i) x = 0 := by
  induction I generalizing q with
  | nil => simp
  | cons i I ih =>
    let q' (j : ι) := triple u i (q j)
    have hq' : ∀ j x, triple u j (q' j) x ≤ 0 := by
      intro j x
      rw [show q' j = triple u i (q j) from rfl, triple_comm u hc j i]
      exact Int.add_nonpos (Int.add_nonpos (hq _ _) (hq _ _)) (hq _ _)
    have haux (x : α) :
        triple u i (q i) x + sumListInt (I.map fun j => q' j x) =
          triple u i (fun y => sumListInt ((i :: I).map fun j => q j y)) x := by
      unfold q'
      rw [triple_sum]
      simp only [triple, List.map_cons, sumListInt_cons]
      omega
    have ht' : ∀ x, 0 ≤ sumListInt (I.map fun j => q' j x) := by
      intro x
      have ha := haux x
      simp only [triple] at ha
      have hb := hq i x
      unfold triple at hb
      have := ht x
      have := ht (u i x)
      have := ht (u i (u i x))
      omega
    obtain ⟨hs, he⟩ := ih q' hq' ht'
    have hz (x : α) : sumListInt ((i :: I).map fun j => q j x) = 0 ∧
        triple u i (q i) x = 0 := by
      have ha := haux x
      rw [hs] at ha
      change triple u i (q i) x + 0 =
        sumListInt ((i :: I).map fun j => q j x) +
        sumListInt ((i :: I).map fun j => q j (u i x)) +
        sumListInt ((i :: I).map fun j => q j (u i (u i x))) at ha
      have := ht x
      have := ht (u i x)
      have := ht (u i (u i x))
      have := hq i x
      omega
    refine ⟨fun x => (hz x).1, ?_⟩
    intro j hj x
    rcases List.mem_cons.mp hj with rfl | hj
    · exact (hz x).2
    have ha := he j hj x
    rw [show q' j = triple u i (q j) from rfl, triple_comm u hc j i] at ha
    change triple u j (q j) x + triple u j (q j) (u i x) +
      triple u j (q j) (u i (u i x)) = 0 at ha
    have := hq j x
    have := hq j (u i x)
    have := hq j (u i (u i x))
    omega

end Averaging

private noncomputable def score (x : Circle) : Int := if x = 0 then 2 else -1

private theorem score_bound (x t : Circle) (ht : t+t ≠ 0) :
    score x + score (x+t) + score (x+t+t) ≤ 0 := by
  have hn : t ≠ 0 := by intro h; exact ht (by rw [h, Circle.zero_add])
  have hd (y : Circle) : y ≠ y+t := by
    intro he
    exact hn (Circle.add_left_cancel (z := y) (he.symm.trans (Circle.add_zero y).symm))
  have hd' : x ≠ x+t+t := by
    intro he
    rw [Circle.add_assoc] at he
    exact ht (Circle.add_left_cancel (z := x) (he.symm.trans (Circle.add_zero x).symm))
  have h1 := hd x
  have h2 := hd (x+t)
  unfold score
  split <;> split <;> split <;> first | omega | grind

private theorem three_zero (x t : Circle)
    (h : score x + score (x+t) + score (x+t+t) = 0)
    (h1 : score (x+t) + score (x+t+t) + score (x+t+t+t) = 0)
    (h2 : score (x+t+t) + score (x+t+t+t) + score (x+t+t+t+t) = 0)
    (h3 : score (x+t+t+t) + score (x+t+t+t+t) + score (x+t+t+t+t+t) = 0) :
    x + x + x = 0 := by
  have periodic (y : Circle) (hy : y = 0)
      (hp : score y = score (y+t+t+t)) : t+t+t = 0 := by
    rw [hy, Circle.zero_add] at hp
    by_cases hz : t + t + t = 0
    · exact hz
    · simp [score, hz] at hp
  have alt : x = 0 ∨ x+t = 0 ∨ x+t+t = 0 := by
    by_cases h0 : x = 0
    · exact .inl h0
    by_cases ha : x+t = 0
    · exact .inr (.inl ha)
    by_cases hb : x+t+t = 0
    · exact .inr (.inr hb)
    simp [score, h0, ha, hb] at h
  rcases alt with hx | hx | hx
  · rw [hx, Circle.zero_add, Circle.zero_add]
  · have hz := periodic _ hx (by omega)
    have he := congrArg (fun y : Circle => y+y+y) hx
    rw [show x+t+(x+t)+(x+t) = x+x+x+(t+t+t) by ac_rfl, hz, Circle.add_zero,
      Circle.zero_add, Circle.zero_add] at he
    exact he
  · have hz := periodic _ hx (by omega)
    have he := congrArg (fun y : Circle => y+y+y) hx
    rw [show x+t+t+(x+t+t)+(x+t+t) = x+x+x+(t+t+t)+(t+t+t) by ac_rfl,
      hz, Circle.add_zero, Circle.add_zero, Circle.zero_add, Circle.zero_add] at he
    exact he


variable {m : Nat} {H : IntVec m → Prop} {f : IntVec m → Circle}

private theorem score_eq (l : List (Fin m)) (p : IntVec m → Circle) :
    sumListInt (l.map fun i => score (p (unitInt i))) = 2 * (l.length : Int) -
      3 * ((l.filter fun i => decide (p (unitInt i) ≠ 0)).length : Int) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    by_cases h : p (unitInt i) = 0
    · simp [score, h] at *
      omega
    · simp [score, h] at *
      omega

private theorem all_zero (p : IntVec m → Circle) (hp : Additive p)
    (hz : ∀ i, p (unitInt i) = 0) : ∀ v, p v = 0 := by
  apply subgroup_total (H := fun v => p v = 0) _ hz
  exact ⟨hp.zero, fun {a b} ha hb => by rw [hp, ha, hb, Circle.zero_add],
    fun {a} ha => by
      have := hp a (negInt a)
      rw [show addInt a (negInt a) = zeroInt m by
        funext i; simp [zeroInt, addInt, negInt]; omega, hp.zero, ha, Circle.zero_add] at this
      exact this.symm⟩

private abbrev Compatible (H : IntVec m → Prop) (f : IntVec m → Circle) :=
  {p : IntVec m → Circle // Additive p ∧ ∀ x, H x → p x = f x}

private theorem shift_exists (hH : IsIntSubgroup H)
    (hno : ∀ i, H (smulInt 2 (unitInt i)) → f (smulInt 2 (unitInt i)) ≠ 0) (i : Fin m) :
    ∃ t, Additive t ∧ (∀ x, H x → t x = 0) ∧ ∀ p : Compatible H f,
      score (p.val (unitInt i)) + score (p.val (unitInt i) + t (unitInt i)) +
        score (p.val (unitInt i) + t (unitInt i) + t (unitInt i)) ≤ 0 := by
  by_cases hh : H (smulInt 2 (unitInt i))
  · refine ⟨fun _ => 0, fun _ _ => (Circle.zero_add _).symm, fun _ _ => rfl, fun p => ?_⟩
    have hne : p.val (unitInt i) ≠ 0 := by
      intro hz
      apply hno i hh
      rw [← p.property.2 _ hh, p.property.1.smul, hz, Circle.int_mul_zero]
    simp [score, hne]
  · obtain ⟨t, ht, he, hn⟩ := separate hH hh
    rw [ht.smul, Circle.two_mul] at hn
    exact ⟨t, ht, he, fun _ => score_bound _ _ hn⟩

/-- Absence of an eligible index gives strict support exceeding two thirds. -/
theorem strict_support (hH : IsIntSubgroup H) (hf : AddOn H f)
    (h2 : ∀ x, H x → f x + f x = 0)
    (hno : ∀ i, H (smulInt 2 (unitInt i)) → f (smulInt 2 (unitInt i)) ≠ 0)
    (hm : 0 < m) :
    ∃ p, Additive p ∧ (∀ x, H x → p x = f x) ∧
       2 * m < 3 * ((List.finRange m).filter fun i => decide (p (unitInt i) ≠ 0)).length := by
  let A := Compatible H f
  let q (i : Fin m) (p : A) := score (p.val (unitInt i))
  let t (i : Fin m) := choose (shift_exists hH hno i)
  have ht (i : Fin m) := choose_spec (shift_exists hH hno i)
  let u (i : Fin m) (p : A) : A := ⟨fun x => p.val x + t i x, by
    constructor
    · intro x y
      have ha : Additive (t i) := (ht i).1
      dsimp only
      rw [p.property.1, ha]
      ac_rfl
    · intro x hx
      have hz : t i x = 0 := (ht i).2.1 _ hx
      dsimp only
      rw [p.property.2 x hx, hz, Circle.add_zero]⟩
  have hc : ∀ i j p, u i (u j p) = u j (u i p) := by
    intro i j p
    apply Subtype.ext
    funext x
    change p.val x + t j x + t i x = p.val x + t i x + t j x
    ac_rfl
  have hq : ∀ i p, triple u i (q i) p ≤ 0 := fun i p => (ht i).2.2 p
  apply Classical.byContradiction
  intro hn
  have hlim (p : A) : 0 ≤ sumListInt ((List.finRange m).map fun i => q i p) := by
    have hle : 3 * ((List.finRange m).filter fun i => decide (p.val (unitInt i) ≠ 0)).length
        ≤ 2*m := Nat.le_of_not_lt (fun h => hn ⟨p.val, p.property.1, p.property.2, h⟩)
    unfold q
    rw [score_eq, List.length_finRange]
    omega
  obtain ⟨hs, he⟩ := average_eq u hc q (List.finRange m) hq hlim
  obtain ⟨p, hp, ep⟩ := extend hH hf
  let a : A := ⟨p, hp, ep⟩
  let r (x : IntVec m) := p x + p x + p x
  have hr : Additive r := by
    intro x y
    unfold r
    rw [hp]
    ac_rfl
  have hz : ∀ i, r (unitInt i) = 0 := by
    intro i
    have ha := he i (List.mem_finRange i)
    exact three_zero (p (unitInt i)) (t i (unitInt i)) (ha a) (ha (u i a))
      (ha (u i (u i a))) (ha (u i (u i (u i a))))
  have er : ∀ x, H x → r x = f x := by
    intro x hx
    unfold r
    rw [ep _ hx, h2 _ hx, Circle.zero_add]
  have hzero := hs ⟨r, hr, er⟩
  change sumListInt ((List.finRange m).map fun i => score (r (unitInt i))) = 0 at hzero
  rw [score_eq, List.length_finRange] at hzero
  rw [List.filter_eq_nil_iff.mpr (by intro i _; simp [hz]), List.length_nil] at hzero
  omega

end FJ.Lattices.LongShadows.Phase
