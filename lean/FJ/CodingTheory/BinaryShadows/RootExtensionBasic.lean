import FJ.CodingTheory.BinaryShadows.Lattices
import FJ.CodingTheory.BinaryShadows.OrthogonalBasic

/-!
# Integral lattices with a full frame of roots

In the coordinates of `Lattices`, a vector `u` represents `u / √2`. The
roots `√2 eᵢ` force integral coordinates for the lattice and its dual.
We derive Construction A, count the cosets of the lattice in its dual,
and identify the actual characteristic minimum with twice the minimum
weight in the shadow of a self-orthogonal code.
-/

namespace FJ.BinaryShadows

open Classical
noncomputable section

variable {n : Nat} {L : IntVec n → Prop} {C : Code n}

/-- An integral lattice containing the root frame, in scaled coordinates.
The frame spans the sublattice `2 ℤⁿ`. -/
structure IntegralRootFrame (L : IntVec n → Prop) : Prop where
  two_mem : ∀ u, L (scaleInt 2 u)
  sub_mem : ∀ {u v}, L u → L v → L (subInt u v)
  integral : ∀ {u v}, L u → L v → 2 ∣ dotInt u v

/-- Pairing integrally with the whole lattice. -/
def rootFrameDual (L : IntVec n → Prop) (u : IntVec n) : Prop :=
  ∀ v, L v → 2 ∣ dotInt u v

theorem mod2_sub (u v : IntVec n) : mod2 (subInt u v) = mod2 u ⊞ mod2 v := by
  have he := mod2_add (subInt u v) v
  rw [show addInt (subInt u v) v = u by funext i; exact Int.sub_add_cancel _ _] at he
  rw [he, plus_assoc, plus_self, plus_zero]

theorem codeOf_constructionA (C : Code n) : codeOf (ConstructionA C) = C := by
  funext x
  unfold codeOf ConstructionA
  rw [mod2_lift01]

theorem constructionA_integralRootFrame (hc : SelfOrthogonal C) :
    IntegralRootFrame (ConstructionA C) where
  two_mem u := by
    have e : mod2 (scaleInt 2 u) = zero n := by
      funext i
      unfold mod2 scaleInt zero
      exact decide_eq_false (by omega)
    exact show C (mod2 (scaleInt 2 u)) from e.symm ▸ hc.zero_mem
  sub_mem {u v} hu hv := by
    unfold ConstructionA
    rw [mod2_sub]
    exact hc.add_mem hu hv
  integral {u v} hu hv := (dotInt_mod2 u v).mpr (hc.sub hu _ hv)

theorem RootFrameLattice.integralRootFrame (hL : RootFrameLattice L) : IntegralRootFrame L := by
  obtain ⟨he, h⟩ := rootFrame_eq_constructionA hL
  have e : L = ConstructionA (codeOf L) := funext fun u => propext (he u)
  rw [e]
  exact constructionA_integralRootFrame h.selfOrthogonal

namespace IntegralRootFrame

theorem zero_mem (hL : IntegralRootFrame L) : L (zeroInt n) := by
  have he : scaleInt 2 (zeroInt n) = zeroInt n := by funext i; simp [zeroInt, scaleInt]
  exact he ▸ hL.two_mem (zeroInt n)

theorem add_mem (hL : IntegralRootFrame L) {u v : IntVec n} (hu : L u) (hv : L v) :
    L (addInt u v) := by
  have he : subInt u (subInt (zeroInt n) v) = addInt u v := by
    funext i
    unfold subInt zeroInt addInt
    omega
  exact he ▸ hL.sub_mem hu (hL.sub_mem hL.zero_mem hv)

/-- Two integral lifts of the same word differ by a vector in the root lattice. -/
theorem mem_iff (hL : IntegralRootFrame L) (u : IntVec n) : L u ↔ codeOf L (mod2 u) := by
  let w : IntVec n := fun i => (u i - lift01 (mod2 u) i) / 2
  have e : u = addInt (lift01 (mod2 u)) (scaleInt 2 w) := by
    funext i
    dsimp only [addInt, scaleInt, w, lift01, mod2]
    by_cases h : u i % 2 = 0 <;> simp [h] <;> omega
  constructor
  · intro hu
    have es : subInt u (scaleInt 2 w) = lift01 (mod2 u) := by
      funext i
      have := congrFun e i
      unfold subInt
      unfold addInt at this
      omega
    unfold codeOf
    exact es ▸ hL.sub_mem hu (hL.two_mem w)
  · intro hc
    exact e.symm ▸ hL.add_mem hc (hL.two_mem w)

theorem constructionA_eq (hL : IntegralRootFrame L) : L = ConstructionA (codeOf L) :=
  funext fun u => propext (hL.mem_iff u)

theorem selfOrthogonal (hL : IntegralRootFrame L) : SelfOrthogonal (codeOf L) where
  zero_mem := by
    have e : lift01 (zero n) = zeroInt n := by funext i; simp [lift01, zero, zeroInt]
    exact show L (lift01 (zero n)) from e.symm ▸ hL.zero_mem
  add_mem {x y} hx hy := by
    have h := (hL.mem_iff _).mp (hL.add_mem hx hy)
    rwa [mod2_add, mod2_lift01, mod2_lift01] at h
  sub {x} hx y hy := by
    have h := (dotInt_mod2 _ _).mp (hL.integral hx hy)
    rwa [mod2_lift01, mod2_lift01] at h

theorem dual_iff (hL : IntegralRootFrame L) (u : IntVec n) :
    rootFrameDual L u ↔ perp (codeOf L) (mod2 u) := by
  constructor
  · intro hu c hc
    have h := (dotInt_mod2 u (lift01 c)).mp (hu _ hc)
    rwa [mod2_lift01] at h
  · intro hu v hv
    exact (dotInt_mod2 _ _).mpr (hu _ ((hL.mem_iff v).mp hv))

theorem dual_eq (hL : IntegralRootFrame L) :
    rootFrameDual L = ConstructionA (perp (codeOf L)) :=
  funext fun u => propext (hL.dual_iff u)

theorem unimodular_iff (hL : IntegralRootFrame L) :
    RootFrameLattice L ↔ SelfDual (codeOf L) := by
  refine ⟨fun h => (rootFrame_eq_constructionA h).2, ?_⟩
  intro hc
  rw [hL.constructionA_eq]
  exact constructionA_rootFrame hc

end IntegralRootFrame

/-! ### The determinant as the index of the lattice in its dual -/

/-- A list with exactly one representative of every coset of `L` in `L*`. -/
structure RootFrameRepresentatives (L : IntVec n → Prop) (r : List (IntVec n)) : Prop where
  nodup : r.Nodup
  dual : ∀ u ∈ r, rootFrameDual L u
  cover : ∀ u, rootFrameDual L u → ∃ v, v ∈ r ∧ L (subInt u v)
  separate : ∀ u ∈ r, ∀ v ∈ r, L (subInt u v) → u = v

namespace RootFrameRepresentatives

variable {r t : List (IntVec n)}

private theorem length_le (hr : RootFrameRepresentatives L r) (ht : RootFrameRepresentatives L t)
    (hL : IntegralRootFrame L) : r.length ≤ t.length := by
  let f (u : IntVec n) := if h : u ∈ r then
      Classical.choose (ht.cover u (hr.dual u h))
    else zeroInt n
  have hf (u : IntVec n) (hu : u ∈ r) : f u ∈ t ∧ L (subInt u (f u)) := by
    rw [show f u = _ from dif_pos hu]
    exact Classical.choose_spec (ht.cover u (hr.dual u hu))
  have hnd : (r.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ hr.nodup
    intro u v hu hv hne he
    have hd := hL.sub_mem (hf u hu).2 (hf v hv).2
    rw [he, show subInt (subInt u (f v)) (subInt v (f v)) = subInt u v by
      funext i; unfold subInt; omega] at hd
    exact hne (hr.separate u hu v hv hd)
  rw [← List.length_map (f := f)]
  apply hnd.length_le_of_subset
  intro v hv
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
  exact (hf u hu).1

theorem length_eq (hr : RootFrameRepresentatives L r) (ht : RootFrameRepresentatives L t)
    (hL : IntegralRootFrame L) : r.length = t.length :=
  Nat.le_antisymm (hr.length_le ht hL) (ht.length_le hr hL)

end RootFrameRepresentatives

/-- The order of the discriminant group, defined by counting actual lattice cosets. -/
def rootFrameDet (L : IntVec n → Prop) : Nat :=
  if h : ∃ r, RootFrameRepresentatives L r then (Classical.choose h).length else 0

def rootFrameLogDet (L : IntVec n → Prop) : Nat := Nat.log2 (rootFrameDet L)

namespace IntegralRootFrame

/-- Lift a linear complement of `C` in `Cᗮ` to a full list of dual coset representatives. -/
theorem representatives (hL : IntegralRootFrame L) :
    ∃ r, RootFrameRepresentatives L r ∧ r.length = 2 ^ defect (codeOf L) := by
  have hc := hL.selfOrthogonal
  obtain ⟨T, ht, hsub, hdis, hsum⟩ :=
    exists_complement hc.linear (Linear.perp _) (fun _ hx => hc.sub hx)
  have htDim : dim T = defect (codeOf L) := by
    have he := dim_addSub_add_dim_interSub hc.linear ht
    have hs : addSub (codeOf L) T = perp (codeOf L) := funext fun x => propext (hsum x)
    have hi : dim (interSub (codeOf L) T) = 0 :=
      (dim_eq_zero_iff (hc.linear.interSub ht)).mpr fun x hx => hdis x hx.1 hx.2
    rw [hs, hi] at he
    have := dim_add_dim_perp hc.linear
    unfold defect
    omega
  refine ⟨(wlist T).map lift01, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (nodup_wlist T)
    intro a b _ _ hne he
    have h := congrArg mod2 he
    rw [mod2_lift01, mod2_lift01] at h
    exact hne h
  · intro u hu
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
    rw [hL.dual_iff, mod2_lift01]
    exact hsub a (mem_wlist.mp ha)
  · intro u hu
    obtain ⟨c, a, hc', ha, he⟩ := (hsum _).mpr ((hL.dual_iff u).mp hu)
    refine ⟨lift01 a, List.mem_map.mpr ⟨a, mem_wlist.mpr ha, rfl⟩, ?_⟩
    rw [hL.mem_iff, mod2_sub, mod2_lift01, he, plus_assoc, plus_self, plus_zero]
    exact hc'
  · intro u hu v hv hd
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hv
    rw [hL.mem_iff, mod2_sub, mod2_lift01, mod2_lift01] at hd
    have h := hdis _ hd (ht.add_mem (mem_wlist.mp ha) (mem_wlist.mp hb))
    have he : a = b := by simpa [plus_assoc] using congrArg (fun w => w ⊞ b) h
    exact congrArg lift01 he
  · rw [List.length_map, ← htDim, ← card_eq_pow_dim ht]
    rfl

theorem det_eq (hL : IntegralRootFrame L) : rootFrameDet L = 2 ^ defect (codeOf L) := by
  obtain ⟨r, hr, hlen⟩ := hL.representatives
  have hex : ∃ t, RootFrameRepresentatives L t := ⟨r, hr⟩
  rw [rootFrameDet, dif_pos hex]
  exact ((Classical.choose_spec hex).length_eq hr hL).trans hlen

theorem logDet_eq (hL : IntegralRootFrame L) :
    rootFrameLogDet L = n - 2 * dim (codeOf L) := by
  rw [rootFrameLogDet, hL.det_eq, Nat.log2_two_pow, defect]

theorem det_mul_card_sq (hL : IntegralRootFrame L) :
    rootFrameDet L * card (codeOf L) ^ 2 = 2 ^ n := by
  rw [hL.det_eq, card_eq_pow_dim hL.selfOrthogonal.linear, ← Nat.pow_mul, ← Nat.pow_add]
  have := hL.selfOrthogonal.two_mul_dim_add_defect
  congr 1
  omega

theorem unimodular_iff_det_one (hL : IntegralRootFrame L) :
    RootFrameLattice L ↔ rootFrameDet L = 1 := by
  rw [hL.unimodular_iff, ← hL.selfOrthogonal.defect_zero_iff, hL.det_eq]
  exact (Nat.pow_right_inj (a := 2) (m := defect (codeOf L)) (n := 0) (by decide)).symm

end IntegralRootFrame

/-! ### Characteristic covectors -/

/-- The dual definition of a characteristic covector. For a full root frame
the parity condition will itself force membership in the root lattice. -/
def RootCharacteristic (L : IntVec n → Prop) (y : IntVec n) : Prop :=
  rootFrameDual L y ∧ ∀ v, L v → 4 ∣ dotInt y v - dotInt v v

/-- The characteristic minimum is measured in the original metric, in which
the inner product is `dotInt / 2`. -/
structure RootFrameMinimumAt (L : IntVec n → Prop) (s : Nat) : Prop where
  attained : ∃ y, RootCharacteristic L y ∧ dotInt y y = 2 * (s : Int)
  lower : ∀ y, RootCharacteristic L y → 2 * (s : Int) ≤ dotInt y y

def rootFrameMinimum (L : IntVec n → Prop) : Nat :=
  if h : ∃ s, RootFrameMinimumAt L s then Classical.choose h else 0

theorem exists_half_of_root_pairings {y : IntVec n}
    (hy : ∀ i, 4 ∣ dotInt y (scaleInt 2 (unitInt i))) : ∃ w, y = scaleInt 2 w := by
  refine ⟨fun i => y i / 2, ?_⟩
  funext i
  have he := hy i
  rw [dotInt_comm, dotInt_scale_left, dotInt_unit_left] at he
  dsimp only [scaleInt]
  omega

private theorem shadow_pairing_iff {w v : IntVec n} (he : weight (mod2 v) % 2 = 0) :
    4 ∣ dotInt (scaleInt 2 w) v - dotInt v v ↔
      dot (mod2 w) (mod2 v) = decide (weight (mod2 v) / 2 % 2 = 1) := by
  have hm := dotInt_self_mod4 v
  have hp := dotInt_mod2 w v
  rw [dotInt_scale_left]
  cases hd : dot (mod2 w) (mod2 v)
  · have := hp.mpr hd
    rw [eq_comm, decide_eq_false_iff_not]
    omega
  · have hodd : ¬ 2 ∣ dotInt w v := fun h => Bool.noConfusion (hd.symm.trans (hp.mp h))
    rw [eq_comm, decide_eq_true_eq]
    omega

private theorem double_norm (w : IntVec n) :
    dotInt (scaleInt 2 w) (scaleInt 2 w) = 4 * dotInt w w := by
  rw [dotInt_scale_left, dotInt_comm w, dotInt_scale_left]
  omega

namespace IntegralRootFrame

theorem characteristic_iff (hL : IntegralRootFrame L) (y : IntVec n) :
    RootCharacteristic L y ↔ ∃ w, y = scaleInt 2 w ∧ Shadow (codeOf L) (mod2 w) := by
  constructor
  · intro hy
    have he (i : Fin n) : 4 ∣ dotInt y (scaleInt 2 (unitInt i)) := by
      have h := hy.2 _ (hL.two_mem (unitInt i))
      rw [double_norm] at h
      omega
    obtain ⟨w, rfl⟩ := exists_half_of_root_pairings he
    refine ⟨w, rfl, ?_⟩
    intro c hc
    have h := (shadow_pairing_iff (w := w) (v := lift01 c)
      (by rw [mod2_lift01]; exact hL.selfOrthogonal.even hc)).mp (hy.2 _ hc)
    rwa [mod2_lift01] at h
  · rintro ⟨w, rfl, hs⟩
    refine ⟨fun v hv => hL.integral (hL.two_mem w) hv, ?_⟩
    intro v hv
    have hc := (hL.mem_iff v).mp hv
    exact (shadow_pairing_iff (hL.selfOrthogonal.even hc)).mpr (hs _ hc)

/-- The earlier lattice-membership formulation of characteristic vectors
agrees with the dual formulation for every integral full root frame. -/
theorem characteristic_mem_iff (hL : IntegralRootFrame L) (y : IntVec n) :
    RootCharacteristic L y ↔ Characteristic L y := by
  constructor
  · intro hy
    obtain ⟨w, he, _⟩ := (hL.characteristic_iff y).mp hy
    exact ⟨he.symm ▸ hL.two_mem w, hy.2⟩
  · intro hy
    exact ⟨fun _ hv => hL.integral hy.1 hv, hy.2⟩

/-- A fixed shadow word identifies all possible half-vectors by a coset of the dual code. -/
theorem characteristic_coset (hL : IntegralRootFrame L) {x : Word n}
    (hx : Shadow (codeOf L) x) (y : IntVec n) :
    RootCharacteristic L y ↔
      ∃ w, y = scaleInt 2 w ∧ perp (codeOf L) (x ⊞ mod2 w) := by
  rw [hL.characteristic_iff]
  constructor
  · rintro ⟨w, he, hw⟩
    exact ⟨w, he, hx.diff hw⟩
  · rintro ⟨w, he, hw⟩
    exact ⟨w, he, by simpa [← plus_assoc] using hx.add_perp hw⟩

private theorem minimum_at (hL : IntegralRootFrame L) {x : Word n}
    (hx : Shadow (codeOf L) x) (least : ∀ z, Shadow (codeOf L) z → weight x ≤ weight z) :
    RootFrameMinimumAt L (2 * weight x) := by
  constructor
  · refine ⟨scaleInt 2 (lift01 x), (hL.characteristic_iff _).mpr
      ⟨lift01 x, rfl, by rwa [mod2_lift01]⟩, ?_⟩
    rw [double_norm, dotInt_lift01_self]
    omega
  · intro y hy
    obtain ⟨w, rfl, hw⟩ := (hL.characteristic_iff y).mp hy
    rw [double_norm]
    have := least _ hw
    have := dotInt_self_ge_weight w
    omega

theorem minimum_spec (hL : IntegralRootFrame L) :
    RootFrameMinimumAt L (rootFrameMinimum L) := by
  obtain ⟨x, hx, least⟩ := hL.selfOrthogonal.minimum
  have h : ∃ s, RootFrameMinimumAt L s := ⟨_, hL.minimum_at hx least⟩
  rw [rootFrameMinimum, dif_pos h]
  exact Classical.choose_spec h

theorem minimum_eq (hL : IntegralRootFrame L) {x : Word n} (hx : Shadow (codeOf L) x)
    (least : ∀ z, Shadow (codeOf L) z → weight x ≤ weight z) :
    rootFrameMinimum L = 2 * weight x := by
  have hw := hL.minimum_at hx least
  obtain ⟨y, hy, ey⟩ := hL.minimum_spec.attained
  obtain ⟨z, hz, ez⟩ := hw.attained
  have := hw.lower y hy
  have := hL.minimum_spec.lower z hz
  omega

theorem long_iff (hL : IntegralRootFrame L) {k : Nat} :
    (∀ y, RootCharacteristic L y → (2 * n : Int) ≤ dotInt y y + 16 * k) ↔
      n ≤ rootFrameMinimum L + 8 * k := by
  constructor
  · intro h
    obtain ⟨y, hy, ey⟩ := hL.minimum_spec.attained
    have := h y hy
    omega
  · intro h y hy
    have := hL.minimum_spec.lower y hy
    omega

end IntegralRootFrame

end
end FJ.BinaryShadows
