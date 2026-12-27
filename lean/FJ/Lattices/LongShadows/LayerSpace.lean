import FJ.Lattices.LongShadows.LayerDefs
import FJ.Lattices.LongShadows.DescentCounting

/-!
# Orthogonality, restriction, and signs on first layers

All statements about the span use rational vectors. In particular signs can
be evaluated before or after orthogonal projection to the span.
-/

namespace FJ.Lattices.LongShadows.IntLattice

variable {n : Nat} (L : IntLattice n)
variable {a b w z p q x : IntVec n}

/-- Orthogonality to all lifts extends to their span. -/
theorem dotQ_zero_on_U {u : RatVec n} (h : ∀ v ∈ L.shortestLifts w, L.dotQ u (ofInt v) = 0)
    {v : RatVec n} (hv : L.U w v) : L.dotQ u v = 0 := by
  refine hv (fun t => L.dotQ u t = 0) ?_ h
  constructor
  · exact L.bilin.dot_zero_right u
  · intro s t hs ht
    exact (L.bilin.dot_add_right u s t).trans (by rw [show L.bilin.dot u s = 0 from hs,
      show L.bilin.dot u t = 0 from ht, Rat.add_zero])
  · intro c s hs
    exact (L.bilin.dot_smul_right c u s).trans (by rw [show L.bilin.dot u s = 0 from hs, Rat.mul_zero])

/-- Orthogonal parts of a shortest representative give orthogonal rational spans. -/
theorem U_orth (hs : L.IsShortest (addInt a w)) (h : L.dotI a w = 0)
    {u v : RatVec n} (hu : L.U a u) (hv : L.U w v) : L.dotQ u v = 0 := by
  apply L.dotQ_zero_on_U _ hv
  intro y hy
  rw [show L.dotQ u (ofInt y) = L.dotQ (ofInt y) u from L.bilin.dot_comm _ _]
  apply L.dotQ_zero_on_U _ hu
  intro t ht
  rw [L.dotQ_ofInt, L.dotI_comm, (L.partition_sub_orth hs h ht hy).1]
  rfl

theorem parts_orth (hs : L.IsShortest (addInt a w)) (h : L.dotI a w = 0)
    (hp : L.IsPart a p) (hq : L.IsPart w q) : L.dotI p q = 0 := by
  have h0 := L.U_orth hs h (L.U_of_part hp) (L.U_of_part hq)
  rw [L.dotQ_ofInt] at h0
  exact Rat.intCast_inj.mp h0

theorem U_eq_of_lift (hx : x ∈ L.shortestLifts w) : L.U x = L.U w := by
  obtain ⟨h, hn⟩ := L.mem_shortestLifts.mp hx
  have hmem : ∀ y, y ∈ L.shortestLifts x ↔ y ∈ L.shortestLifts w := by
    intro y
    rw [L.mem_shortestLifts, L.mem_shortestLifts, hn]
    exact ⟨fun ⟨hs, he⟩ => ⟨h.trans hs, he⟩, fun ⟨hs, he⟩ => ⟨h.symm.trans hs, he⟩⟩
  funext y
  apply propext
  constructor
  · exact fun hV V h' hm => hV V h' (fun t ht => hm t ((hmem t).mp ht))
  · exact fun hV V h' hm => hV V h' (fun t ht => hm t ((hmem t).mpr ht))

theorem projU_eq_of_lift (hx : x ∈ L.shortestLifts w) : L.projU x = L.projU w := by
  have congr_proj : ∀ V W : RatSubspace n, V = W →
      ∀ (hV : IsRatSubspace V) (hW : IsRatSubspace W),
      projSubspace L.bilin hV = projSubspace L.bilin hW := by
    rintro V _ rfl _ _
    rfl
  exact congr_proj _ _ (L.U_eq_of_lift hx) (L.isSubspace_U x) (L.isSubspace_U w)

theorem U_ext {u v : RatVec n} (hu : L.U w u) (hv : L.U w v)
    (h : ∀ y, L.U w y → L.dotQ u y = L.dotQ v y) : u = v := by
  have hd := h _ ((L.isSubspace_U w).sub_mem hu hv)
  have he : subRat u v = zeroRat n := by
    apply (L.bilin.qform_eq_zero_iff _).mp
    change L.bilin.dot (subRat u v) (subRat u v) = 0
    rw [L.bilin.dot_sub_left]
    unfold dotQ at hd
    rw [hd]; grind
  funext i
  have hi : u i - v i = 0 := congrFun he i
  grind

theorem projU_eq_iff {u v : RatVec n} :
    L.projU w u = L.projU w v ↔ ∀ y, L.U w y → L.dotQ u y = L.dotQ v y := by
  constructor
  · intro h y hy
    rw [← L.projU_dot u hy, ← L.projU_dot v hy, h]
  · intro h
    apply L.U_ext (L.projU_mem w u) (L.projU_mem w v)
    intro y hy
    rw [L.projU_dot u hy, L.projU_dot v hy, h y hy]

variable {L}

theorem ExternalFor.left_shortest (ha : L.ExternalFor a w) : L.IsShortest a :=
  L.partition_sub_shortest_left ha.1 ha.2.1

theorem ExternalFor.right_shortest (ha : L.ExternalFor a w) : L.IsShortest w :=
  L.partition_sub_shortest_right ha.1 ha.2.1

theorem ExternalFor.of_lift (ha : L.ExternalFor a w) (hx : x ∈ L.shortestLifts w) :
    L.ExternalFor a x := by
  obtain ⟨h, hx'⟩ := L.partition_sub_orth ha.1 ha.2.1 (L.self_mem_shortestLifts a) hx
  obtain ⟨hs, hn⟩ := L.mem_shortestLifts.mp hx'
  exact ⟨IsShortest.of_sameMod2_eq_norm L ha.1 hs hn, h,
    (L.loss_eq_of_mem_shortestLifts ha.1 hx').trans ha.2.2⟩

theorem ExternalFor.sigma_add (ha : L.ExternalFor a w) :
    L.sigma (addInt a w) = L.sigma a + L.normNat w := by
  have h := (L.sigma_parity ha.1).2
  have h' := (L.sigma_parity ha.left_shortest).2
  have hn := L.normNat_cast (addInt a w)
  rw [L.normI_add, ha.2.1] at hn
  rw [ha.2.2] at h
  have := L.normNat_cast a
  have := L.normNat_cast w
  omega

theorem FirstLayer.norm (hp : L.FirstLayer a w p) : L.normI p = L.dotI a p + 1 := by
  have h := hp.1
  unfold IsPart at h
  rw [L.dotI_add_left, L.dotI_comm w p, hp.2] at h
  exact h.symm

/-- Each layer-one point is a sign on every shortest representative. -/
theorem FirstLayer.sign (hp : L.FirstLayer a w p) (ha : L.ExternalFor a w)
    (hx : x ∈ L.shortestLifts w) : L.dotI p x = 1 ∨ L.dotI p x = -1 := by
  have hneg : negInt x ∈ L.shortestLifts w := by
    obtain ⟨hs, hn⟩ := L.mem_shortestLifts.mp hx
    exact L.mem_shortestLifts.mpr ⟨hs.neg, (L.normI_neg _).trans hn⟩
  have h₁ := (L.isShortest_iff_parts _).mp (ha.of_lift hx).1 p
  have h₂ := (L.isShortest_iff_parts _).mp (ha.of_lift hneg).1 p
  rw [L.dotI_add_left, L.dotI_comm x p, hp.norm] at h₁
  rw [L.dotI_add_left, L.dotI_neg_left, L.dotI_comm x p, hp.norm] at h₂
  obtain ⟨q, hq⟩ := (L.mem_shortestLifts.mp hx).1
  have hmod : L.dotI p x = 1 - 2 * L.dotI p q := by
    rw [hq, L.dotI_sub_right, L.dotI_smul_right, hp.2]
  omega

end FJ.Lattices.LongShadows.IntLattice
