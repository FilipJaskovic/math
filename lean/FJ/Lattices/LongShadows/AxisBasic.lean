import FJ.Lattices.LongShadows.FacesDefs
import FJ.Lattices.LongShadows.LayerSpace
import FJ.Lattices.LongShadows.ProjectMap

/-!
# Deleting one factor of a leading moment

The order of the surviving factors is determined by `finSuccAbove`. This lets
us compare lists in different lattices without choosing an ordering anew.
-/
namespace FJ.Lattices.LongShadows.IntLattice

variable {m n : Nat}

theorem axis_skip_surj {i j : Fin (m+1)} (hne : j ≠ i) :
    ∃ k, finSuccAbove i k = j := by
  by_cases h : j.val < i.val
  · exact ⟨⟨j.val, by omega⟩, Fin.ext (by simp [finSuccAbove, h])⟩
  · have hh : ¬ j.val - 1 < i.val := by omega
    refine ⟨⟨j.val - 1, by omega⟩, Fin.ext ?_⟩
    simp [finSuccAbove, hh]
    omega

theorem axis_skip_perm (i : Fin (m+1)) :
    (List.finRange (m+1)).Perm (i :: (List.finRange m).map (finSuccAbove i)) := by
  apply (List.perm_ext_iff_of_nodup (List.nodup_finRange _) ?_).mpr
  · intro j
    simp only [List.mem_finRange, List.mem_cons, List.mem_map, true_iff, true_and]
    exact Classical.or_iff_not_imp_left.mpr axis_skip_surj
  · refine List.nodup_cons.mpr ⟨?_, nodup_map_on (List.nodup_finRange _)
      (fun _ _ _ _ he => finSuccAbove_inj i he)⟩
    intro hm
    obtain ⟨k, _, hk⟩ := List.mem_map.mp hm
    exact finSuccAbove_ne i k hk

private theorem product_perm {xs ys : List Rat} (h : xs.Perm ys) :
    xs.foldr (· * ·) 1 = ys.foldr (· * ·) 1 := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [List.foldr_cons, List.foldr_cons, ih]
  | swap x y l =>
    simp only [List.foldr_cons]
    rw [← Rat.mul_assoc, Rat.mul_comm y x, Rat.mul_assoc]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem axis_prod_skip (i : Fin (m+1)) (f : Fin (m+1) → Rat) :
    finProdRat f = f i * finProdRat (fun j => f (finSuccAbove i j)) := by
  unfold finProdRat
  rw [product_perm ((axis_skip_perm i).map f), List.map_cons, List.foldr_cons, List.map_map]
  rfl

variable (L : IntLattice n)

theorem sigma_le_of_axis_moment {w : IntVec n} (hw : L.IsShortest w)
    (f : Fin m → RatVec n)
    (h : sumListRat ((L.shortestLifts w).map fun x =>
      L.ordinarySign w x * finProdRat (fun i => L.dotQ (f i) (ofInt x))) ≠ 0) :
    L.sigma w ≤ m := by
  have hp := PolyFun.listProd (List.finRange m) (fun i x => L.dotQ (f i) x) (by
    intro i _
    rw [show (fun x => L.dotQ (f i) x) = (fun x => L.dotQ x (f i)) from
      funext (fun x => L.bilin.dot_comm _ _)]
    exact PolyFun.dot_form _ _)
  rw [List.length_finRange] at hp
  apply L.twistedOrder_le_of_nonzero hw (SignChar.trivial n) hp
  simpa only [twistedSign, SignChar.trivial, Rat.intCast_one, Rat.mul_one, finProdRat,
    List.foldr_map] using h

/-- Equality of all values on lifts determines a vector in their span. -/
theorem U_ext_lifts {w : IntVec n} {u v : RatVec n} (hu : L.U w u) (hv : L.U w v)
    (h : ∀ x ∈ L.shortestLifts w, L.dotQ u (ofInt x) = L.dotQ v (ofInt x)) :
    u = v := by
  apply L.U_ext hu hv
  intro y hy
  have hz : L.dotQ (subRat u v) y = 0 := by
    refine L.dotQ_zero_on_U ?_ hy
    intro x hx
    rw [L.dotQ_sub_left, h x hx]
    grind
  rw [L.dotQ_sub_left] at hz
  grind

end FJ.Lattices.LongShadows.IntLattice
