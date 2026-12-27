import FJ.Lattices.LongShadows.SupportSigns

/-!
# The polynomial weights and their moments

The modified twist is a product over the complement of the chosen set `J`.
This costs one degree per remaining coordinate. Its product on a pair also has
a second expression in terms of just the half difference.
-/

namespace FJ.Lattices.LongShadows.IntLattice.LeadingList

variable {n m : Nat} {L : IntLattice n} {a b w : IntVec n}
    (T : L.LeadingList a b w m) (ξ : SignChar n) (J : Fin m → Bool)
    {x y : IntVec n}

def outside (J : Fin m → Bool) : List (Fin m) :=
  (List.finRange m).filter fun i => !(J i)

theorem outside_length :
    (outside J).length + ((List.finRange m).filter J).length = m := by
  have he : ∀ I : List (Fin m),
      (I.filter fun i => !(J i)).length + (I.filter J).length = I.length := by
    intro I
    induction I with
    | nil => rfl
    | cons i I ih => cases h : J i <;> simp [h] <;> omega
  exact (he _).trans List.length_finRange

def coordProd (I : List (Fin m)) (x : IntVec n) : Rat :=
  I.foldr (fun i r => T.s x i * r) 1

private theorem coordProd_compl (hx : x ∈ L.shortestLifts w) (I : List (Fin m)) :
    T.coordProd (I.filter fun i => !(J i)) x = T.coordProd I x * T.coordProd (I.filter J) x := by
  unfold coordProd
  induction I with
  | nil => simp
  | cons i I ih =>
    have := T.s_sign hx i
    cases h : J i <;> simp [h, ih] <;> grind

private theorem coordProd_neg (I : List (Fin m)) (x : IntVec n) :
    T.coordProd I (negInt x) = (-1 : Rat) ^ I.length * T.coordProd I x := by
  unfold coordProd
  induction I with
  | nil => simp
  | cons i I ih =>
    simp only [List.foldr_cons, ih, List.length_cons, Rat.pow_succ]
    rw [T.s_neg]
    grind

theorem eps_sq (hx : x ∈ L.shortestLifts w) : T.eps x * T.eps x = 1 := by
  have hp : T.coordProd (List.finRange m) x * T.coordProd (List.finRange m) x = 1 := by
    have h := T.coordProd_compl (fun _ => true) hx (List.finRange m)
    have ht : ((List.finRange m).filter fun _ => true) = List.finRange m :=
      List.filter_eq_self.mpr fun _ _ => rfl
    have hf : ((List.finRange m).filter fun _ => false) = [] :=
      List.filter_eq_nil_iff.mpr fun _ _ => by decide
    simp only [Bool.not_true, ht, hf] at h
    exact h.symm
  have hs : L.ordinarySign w x * L.ordinarySign w x = 1 := by
    have ho := (L.halfDiff_add_halfSum hx hx).2.2
    have hzero : subInt x x = zeroInt n := by funext i; simp [subInt, zeroInt]
    have hn : L.halfDiffNorm x x = 0 := by
      rw [halfDiffNorm, hzero, (L.normI_eq_zero_iff _).mpr rfl]
      rfl
    rw [hn, Rat.pow_zero] at ho
    exact ho.symm
  unfold eps finProdRat
  simp only [List.foldr_map]
  unfold coordProd at hp
  grind

/-- The modified twist uses exactly the coordinates outside `J`. -/
def pairMu (x : IntVec n) : Rat := L.twistedSign ξ w x * T.coordProd (outside J) x

theorem pairMu_eq (hx : x ∈ L.shortestLifts w) :
    T.pairMu ξ J x =
    T.eps x * (ξ.val (pairHalf w x) : Rat) * T.coordProd ((List.finRange m).filter J) x := by
  rw [pairMu, outside, T.coordProd_compl J hx, eps, twistedSign, finProdRat, List.foldr_map]
  unfold pairHalf coordProd
  grind

/-- Counterpart of the Laurent summand without the power of the indeterminate. -/
def pairWeight (x y : IntVec n) : Rat :=
  T.eps x * T.pairMu ξ J x * T.pairMu ξ J y

theorem pairWeight_parity (hx : x ∈ L.shortestLifts w) (hy : y ∈ L.shortestLifts w) :
    T.pairWeight ξ J x y * PairLaurent.parity (T.pairExp x y) = T.pairWeight ξ J y x := by
  rw [T.pairExp_parity hx hy]
  have := T.eps_sq hx
  unfold pairWeight
  grind

def flipFactor (w : IntVec n) (L : IntLattice n) (ξ : SignChar n) (J : Fin m → Bool) : Rat :=
  (-1 : Rat) ^ L.normNat w * (ξ.val w : Rat) * (-1 : Rat) ^ (outside J).length

theorem pairWeight_neg (x : IntVec n) (hy : y ∈ L.shortestLifts w) :
    T.pairWeight ξ J x (negInt y) = flipFactor w L ξ J * T.pairWeight ξ J x y := by
  unfold pairWeight pairMu flipFactor
  rw [L.twistedSign_neg_lift ξ hy, T.coordProd_neg]
  grind

private theorem twist_on_pair (hx : x ∈ L.shortestLifts w) (hy : y ∈ L.shortestLifts w) :
    (ξ.val (pairHalf w x) : Rat) * (ξ.val (pairHalf w y) : Rat) = (ξ.val (pairHalf x y) : Rat) := by
  have he : subInt (pairHalf w y) (pairHalf w x) = pairHalf x y := by
    funext i
    have hx' := congrFun (pairHalf_spec (L.self_mem_shortestLifts w) hx) i
    have hy' := congrFun (pairHalf_spec (L.self_mem_shortestLifts w) hy) i
    have hxy := congrFun (pairHalf_spec hx hy) i
    simp only [subInt, smulInt] at hx' hy' hxy ⊢
    omega
  rw [Rat.mul_comm, ← Rat.intCast_mul, ← ξ.val_sub, he]

/-- At fixed half difference this is the common factor multiplying the face mass. -/
def faceFactor (z : IntVec n) : Rat :=
  PairLaurent.parity (T.faceExp z) * (ξ.val z : Rat) *
    (-1 : Rat) ^ ((List.finRange m).filter fun i => J i && T.h z i != 0).length

theorem pairWeight_eq (hx : x ∈ L.shortestLifts w) (hy : y ∈ L.shortestLifts w) :
    T.pairWeight ξ J x y = T.eps x * T.faceFactor ξ J (pairHalf x y) := by
  have he := T.signs_prod hx hy ((List.finRange m).filter J)
  have he' :
      (((List.finRange m).filter J).filter fun i => T.h (pairHalf x y) i != 0) =
      ((List.finRange m).filter fun i => J i && T.h (pairHalf x y) i != 0) := by
    rw [List.filter_filter]
    congr 1
    funext i
    exact Bool.and_comm _ _
  rw [he'] at he
  rw [pairWeight, T.pairMu_eq ξ J hx, T.pairMu_eq ξ J hy, faceFactor, ← he,
      ← twist_on_pair ξ hx hy]
  have hs := T.pairExp_parity hx hy
  unfold pairExp at hs
  rw [hs]
  unfold coordProd
  grind

private theorem coordProd_poly (I : List (Fin m)) :
    ∃ f : RatVec n → Rat, PolyFun n I.length f ∧ ∀ x, f (ofInt x) = T.coordProd I x := by
  refine ⟨_, PolyFun.listProd I (fun i v => L.dotQ v (T.f i))
    (fun i _ => PolyFun.dot_form L.bilin _), ?_⟩
  intro x
  have he : ∀ i, L.dotQ (ofInt x) (T.f i) = T.s x i := fun i => L.bilin.dot_comm _ _
  simp only [he, coordProd]

/-- The `k`th Taylor binomial moment at one vanishes below the twisted order
minus the degree of the complementary sign product. -/
theorem pairMoment_zero (k : Nat) (hk : k < L.twistedOrder ξ w - (outside J).length) :
    PairLaurent.moment (L.shortestLifts w) T.pairExp (T.pairWeight ξ J)
      (fun j => binomRat (j : Rat) k) = 0 := by
  obtain ⟨g, hg, heg⟩ := T.coordProd_poly (outside J)
  apply sumListRat_map_zero
  intro x hx
  obtain ⟨f, hf, hef⟩ := T.pairExp_affine hx
  have ht : (outside J).length + k < L.twistedOrder ξ w := by omega
  have h := L.twistedOrder_vanishes T.hw ξ ht (PolyFun.mul hg (PolyFun.binom_comp hf k))
  rw [sumListRat_map_congr _ (g := fun y => (T.eps x * T.pairMu ξ J x) *
      (L.twistedSign ξ w y * (g (ofInt y) * binomRat (f (ofInt y)) k))) (by
        intro y hy
        rw [pairWeight, hef y hy, heg y]
        unfold pairMu
        grind)]
  rw [sumListRat_map_mul_left, h, Rat.mul_zero]

end FJ.Lattices.LongShadows.IntLattice.LeadingList
