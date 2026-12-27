import FJ.Lattices.LongShadows.FramesEight

/-!
# Exhausting the norm on one eight

The four half coordinates of a new axis, and the eight half coordinates
of a norm-three point after subtracting the other central axis, both
exhaust the norm. This argument works in the full ambient rational space.
-/

namespace FJ.Lattices.LongShadows.IntLattice.Frames

variable {n k : Nat} {L : IntLattice n} {W : IntVec n}
variable {F : Chart L W k} {i : Fin k} {x y : RatVec n}

theorem dot_subspace (L : IntLattice n) (y : RatVec n) :
    IsRatSubspace (fun x => L.dotQ x y = 0) where
  zero_mem := L.bilin.dot_zero_left y
  add_mem := fun {u v} hu hv => by
    change L.dotQ (addRat u v) y = 0
    rw [L.dotQ_add_left, hu, hv, Rat.add_zero]
  smul_mem := fun c {u} hu => by
    change L.dotQ (smulRat c u) y = 0
    rw [L.dotQ_smul_left, hu, Rat.mul_zero]

theorem of_sub_mem {U : RatSubspace n} (hU : IsRatSubspace U)
    (hx : U (subRat x y)) (hy : U y) : U x := by
  have he : addRat (subRat x y) y = x := by
    funext j
    simp only [addRat, subRat]
    grind
  exact he ▸ hU.add_mem hx hy

def SignedHalf (a : Rat) : Prop := a = 1/2 ∨ a = -(1/2 : Rat)

namespace Chart

/-- Span of one eight, specified by its universal property. -/
def InEight (F : Chart L W k) (i : Fin k) (x : RatVec n) : Prop :=
  ∀ U : RatSubspace n, IsRatSubspace U → U (F.center i) → (∀ g, U (F.d i g)) → U x

/-- Span of the two eights together. -/
def Exterior (F : Chart L W k) (i : Fin k) (x : RatVec n) : Prop :=
  ∀ U : RatSubspace n, IsRatSubspace U → U (F.center i) → (∀ g, U (F.d i g)) →
    U (F.swap.center i) → (∀ g, U (F.swap.d i g)) → U x

theorem InEight.orth (hx : F.InEight i x) (h0 : L.dotQ (F.center i) y = 0)
    (hd : ∀ g, L.dotQ (F.d i g) y = 0) : L.dotQ x y = 0 :=
  hx _ (dot_subspace L y) h0 hd

theorem InEight.sub (hx : F.InEight i x) (hy : F.InEight i y) : F.InEight i (subRat x y) :=
  fun U hU h0 hd => hU.sub_mem (hx U hU h0 hd) (hy U hU h0 hd)

theorem InEight.exterior (hx : F.InEight i x) : F.Exterior i x :=
  fun U hU h0 hd _ _ => hx U hU h0 hd

theorem Exterior.axis (hx : F.Exterior i x) (g : Fin 7) :
    L.dotQ x (F.H.v i g) = 0 :=
  hx _ (dot_subspace L _) (F.center_axis i i g) (fun h => F.d_axis i h i g)
    (F.swap.center_axis i i g) (fun h => F.swap.d_axis i h i g)

/-- Expand in the selected orthonormal directions. If the prescribed
coordinates already give the full norm, the residual vector is zero. -/
theorem inEight_of_half (F : Chart L W k) (i : Fin k) (t : Fin 7 → Bool) (x : RatVec n)
    (hn : L.dotQ x x = 1/4 + (wt t : Rat) * (1/4))
    (h0 : L.dotQ x (F.center i) = 1/2)
    (hd : ∀ g, t g = true → SignedHalf (L.dotQ x (F.d i g))) : F.InEight i x := by
  let c := fun g => if t g then L.dotQ x (F.d i g) else 0
  let f := fun g => smulRat (c g) (F.d i g)
  let y := addRat (smulRat (1/2) (F.center i)) (total f)
  have hy0 : L.dotQ y (F.center i) = 1/2 := by
    unfold y
    rw [L.dotQ_add_left, L.dotQ_smul_left, F.center_dot, if_pos rfl, total_dot]
    rw [sumFinRat_zero _ (fun g => by
      unfold f
      rw [L.dotQ_smul_left, F.d_center, Rat.mul_zero])]
    grind
  have hyd : ∀ g, L.dotQ y (F.d i g) = c g := by
    intro g
    unfold y
    rw [L.dotQ_add_left, L.dotQ_smul_left, L.dotQ_comm (F.center i), F.d_center,
      Rat.mul_zero, Rat.zero_add, total_dot]
    apply Eq.trans _ (sumFinRat_single g c)
    apply sumFinRat_congr
    intro h
    unfold f
    rw [L.dotQ_smul_left, F.d_dot]
    by_cases h' : h = g <;> simp [h']
  have hz : ∀ z, L.dotQ z (F.center i) = 1/2 →
      (∀ g, t g = true → L.dotQ z (F.d i g) = L.dotQ x (F.d i g)) →
      L.dotQ z y = 1/4 + (wt t : Rat) * (1/4) := by
    intro z hz0 hzd
    unfold y
    rw [L.dotQ_add_right, L.dotQ_smul_right, hz0, dot_total, wt, sumFinInt_cast_rat,
      ← sumFinRat_mul_right]
    congr 1
    · grind
    apply sumFinRat_congr
    intro g
    unfold f
    rw [L.dotQ_smul_right]
    unfold c
    cases ht : t g with
    | false => simp
    | true =>
      rw [if_pos rfl, if_pos rfl, Rat.intCast_one, hzd g ht]
      rcases hd g ht with he | he <;> rw [he] <;> grind
  have hxy := hz x h0 (fun _ _ => rfl)
  have hyy := hz y hy0 (fun g hg => by rw [hyd]; simp [c, hg])
  have he : x = y := eq_of_dot_self (L := L) (hn.trans hxy.symm) (hyy.trans hxy.symm)
  intro U hU hc he'
  rw [he]
  exact hU.add_mem (hU.smul_mem _ hc)
    (hU.fin_sum_mem f (fun g => hU.smul_mem (c g) (he' g)))

end Chart

end FJ.Lattices.LongShadows.IntLattice.Frames
