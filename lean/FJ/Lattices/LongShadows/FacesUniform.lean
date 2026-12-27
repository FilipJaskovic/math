import FJ.Lattices.LongShadows.FacesDefs

/-!
# Uniform signed mass on prescribed signs

Adding constants to the factors of a leading product changes only lower
degrees. Shifting by a prescribed sign doubles that factor where it agrees
and kills it elsewhere. This gives the full and partial pattern identities
without requiring independence or cardinality estimates for the fibers.
-/
namespace FJ.Lattices.LongShadows.IntLattice.LeadingList

open Classical

variable {n m : Nat} {L : IntLattice n} {a b w : IntVec n}
variable (T : L.LeadingList a b w m)

private theorem shift_degree (f : Fin m → RatVec n → Rat) (hf : ∀ i, PolyFun n 1 (f i))
    (c : Fin m → Rat) (I : List (Fin m)) (hne : I ≠ []) :
    PolyFun n (I.length - 1) (fun x =>
      I.foldr (fun i r => (f i x + c i) * r) 1 - I.foldr (fun i r => f i x * r) 1) := by
  induction I with
  | nil => exact False.elim (hne rfl)
  | cons i I ih =>
    cases I with
    | nil =>
      have he : (fun x => (f i x + c i) * 1 - f i x * 1) = fun _ => c i := by
        funext x; grind
      simp only [List.foldr_cons, List.foldr_nil, he]
      exact PolyFun.const _ _
    | cons j J =>
      let K := j :: J
      let g := fun x => K.foldr (fun k r => (f k x + c k) * r) 1
      let p := fun x => K.foldr (fun k r => f k x * r) 1
      have hg : PolyFun n K.length g :=
        PolyFun.listProd K (fun k x => f k x + c k)
          (fun k _ => PolyFun.add (hf k) (PolyFun.const _ _))
      have hd : PolyFun n K.length (fun x => f i x * (g x - p x)) := by
        have hmul := PolyFun.mul (hf i) (ih (by simp))
        exact PolyFun.mono (by simp [K]; omega) hmul
      have he : (fun x => (f i x + c i) * g x - f i x * p x) =
          fun x => c i * g x + f i x * (g x - p x) := by
        funext x; grind
      change PolyFun n K.length (fun x => (f i x + c i) * g x - f i x * p x)
      rw [he]
      exact PolyFun.add (PolyFun.smul (c i) hg) hd

/-- Adding an arbitrary constant to each factor preserves the signed moment. -/
theorem shift_moment (c : Fin m → Rat) :
    sumListRat ((L.shortestLifts w).map fun x =>
      L.ordinarySign w x * finProdRat (fun i => T.s x i + c i)) =
    sumListRat ((L.shortestLifts w).map T.eps) := by
  by_cases hm : m = 0
  · subst m
    rfl
  let f := fun i y => L.dotQ (T.f i) y
  have hf : ∀ i, PolyFun n 1 (f i) := by
    intro i
    have he : f i = fun y => L.dotQ y (T.f i) := funext fun _ => L.bilin.dot_comm _ _
    rw [he]
    exact PolyFun.dot_form _ _
  have hne : List.finRange m ≠ [] := by
    intro h
    exact hm (List.length_finRange.symm.trans (congrArg List.length h))
  have hd := shift_degree f hf c (List.finRange m) hne
  rw [List.length_finRange] at hd
  have hlt : m - 1 < L.sigma w := by have := T.length_eq; omega
  have hv := L.twistedOrder_vanishes T.hw (SignChar.trivial n) hlt hd
  have sub_mul (x y z : Rat) : x * (y - z) = x * y - x * z := by grind
  simp only [twistedSign, SignChar.trivial, Rat.intCast_one, Rat.mul_one, sub_mul,
    sumListRat_map_sub] at hv
  unfold eps
  simp only [finProdRat, List.foldr_map, s]
  exact (show ∀ x y : Rat, x - y = 0 → x = y from by intros; grind) _ _ hv

/-- Prescribe only the nonzero coordinates of a ternary vector. -/
def Matches (v : IntVec m) (x : IntVec n) : Prop :=
  ∀ i, v i ≠ 0 → T.s x i = (v i : Rat)

private theorem shifted_product (s : Fin m → Rat) (hs : ∀ i, s i = 1 ∨ s i = -1)
    {v : IntVec m} (ht : IsTernary v) (I : List (Fin m)) :
    I.foldr (fun i r => (s i + (v i : Rat)) * r) 1 =
      if ∀ i ∈ I, v i ≠ 0 → s i = (v i : Rat) then
        2 ^ (I.filter fun i => v i != 0).length * I.foldr (fun i r => s i * r) 1
      else 0 := by
  induction I with
  | nil => simp
  | cons i I ih =>
    have hsplit : (∀ j ∈ i :: I, v j ≠ 0 → s j = (v j : Rat)) ↔
        (v i ≠ 0 → s i = (v i : Rat)) ∧ (∀ j ∈ I, v j ≠ 0 → s j = (v j : Rat)) := by
      simp
    rw [List.foldr_cons, ih, ite_cond_congr (propext hsplit), List.foldr_cons, List.filter_cons]
    by_cases h : ∀ j ∈ I, v j ≠ 0 → s j = (v j : Rat)
    · rw [if_pos h]
      by_cases hi : v i = 0
      · simp [hi]; grind
      · have hb : (v i != 0) = true := by simp [hi]
        rw [if_pos hb, List.length_cons, Rat.pow_succ]
        by_cases he : s i = (v i : Rat)
        · rw [if_pos ⟨fun _ => he, h⟩]; grind
        · rw [if_neg (fun hc => he (hc.1 hi))]
          have hneg : s i + (v i : Rat) = 0 := by
            rcases ht.cases i with h0 | h1 | h2 <;> rcases hs i with hs1 | hs2 <;>
              simp_all <;> grind
          rw [hneg, Rat.zero_mul]
    · rw [if_neg h, if_neg (fun hc => h hc.2), Rat.mul_zero]

private theorem shifted_eps {v : IntVec m} (ht : IsTernary v) {x : IntVec n}
    (hx : x ∈ L.shortestLifts w) :
    L.ordinarySign w x * finProdRat (fun i => T.s x i + (v i : Rat)) =
    2 ^ ternarySupport v * (if T.Matches v x then T.eps x else 0) := by
  simp only [finProdRat, List.foldr_map, eps]
  rw [shifted_product (T.s x) (T.s_sign hx) ht]
  have hcond : (∀ i ∈ List.finRange m, v i ≠ 0 → T.s x i = (v i : Rat)) ↔ T.Matches v x := by
    simp [Matches]
  rw [ite_cond_congr (propext hcond)]
  unfold ternarySupport
  by_cases h : T.Matches v x <;> simp [h] <;> grind

/-- The modified signed mass doubles for each free coordinate. -/
theorem uniform_partial {v : IntVec m} (ht : IsTernary v) :
    sumListRat ((L.shortestLifts w).map fun x => if T.Matches v x then T.eps x else 0) =
      (2 : Rat) ^ (m - ternarySupport v) * T.A := by
  have hs := T.shift_moment (ofInt v)
  have he : (2 : Rat) ^ ternarySupport v *
      sumListRat ((L.shortestLifts w).map fun x => if T.Matches v x then T.eps x else 0) =
      (2 : Rat) ^ ternarySupport v * ((2 : Rat) ^ (m - ternarySupport v) * T.A) := by
    rw [← Rat.mul_assoc, ← rat_pow_add_exp, Nat.add_sub_of_le (ternarySupport_le v)]
    rw [Rat.mul_comm _ T.A, A, rat_div_mul_cancel (two_pow_ne_zero m), ← hs,
      ← sumListRat_map_mul_left]
    exact sumListRat_map_congr _ (fun x hx => (T.shifted_eps ht hx).symm)
  have hn := two_pow_ne_zero (ternarySupport v)
  grind

/-- Equation (uniform), including the empty system of signs. -/
theorem uniform (α : Fin m → Rat) (hα : ∀ i, α i = 1 ∨ α i = -1) :
    sumListRat ((L.shortestLifts w).map fun x => if T.s x = α then T.eps x else 0) = T.A := by
  let v : IntVec m := fun i => if α i = 1 then 1 else -1
  have ht : IsTernary v := by
    intro i
    simp only [v]
    split <;> decide
  have hn : ∀ i, v i ≠ 0 := by
    intro i
    simp only [v]
    split <;> decide
  have he : ∀ i, (v i : Rat) = α i := by
    intro i
    rcases hα i with h | h <;> simp [v, h] <;> decide
  have hfull : ternarySupport v = m := by
    unfold ternarySupport
    rw [List.filter_eq_self.mpr (fun i _ => by simp [hn]), List.length_finRange]
  have h := T.uniform_partial ht
  rw [hfull, Nat.sub_self, Rat.pow_zero, Rat.one_mul] at h
  apply Eq.trans _ h
  apply sumListRat_map_congr
  intro x _
  apply ite_cond_congr
  apply propext
  exact ⟨fun hs i _ => by rw [hs, he], fun hs => funext (fun i => (hs i (hn i)).trans (he i))⟩

theorem pattern_exists (α : Fin m → Rat) (hα : ∀ i, α i = 1 ∨ α i = -1) :
    ∃ x ∈ L.shortestLifts w, T.s x = α := by
  apply Classical.byContradiction
  intro h
  apply T.A_ne_zero
  rw [← T.uniform α hα]
  exact sumListRat_map_zero _ _ (fun x hx => if_neg (fun e => h ⟨x, hx, e⟩))

theorem f_inj {i j : Fin m} (he : T.f i = T.f j) : i = j := by
  by_cases hij : i = j
  · exact hij
  let α : Fin m → Rat := fun k => if k = j then -1 else 1
  obtain ⟨x, _, hs⟩ := T.pattern_exists α (by intro k; simp only [α]; split <;> simp)
  have h : T.s x i = T.s x j := by rw [s, s, he]
  rw [hs] at h
  simp [α, hij] at h
  grind

end FJ.Lattices.LongShadows.IntLattice.LeadingList
