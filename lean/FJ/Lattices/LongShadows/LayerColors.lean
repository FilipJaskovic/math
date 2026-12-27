import FJ.Lattices.LongShadows.LayerMatch

/-!
# Three-family coloring lemma

The three finite families may have different underlying types. A color is
a set of neighbors in the second family. The hypotheses permit signed
weights, including zero weights, at individual points.
-/

namespace FJ.Lattices.LongShadows.IntLattice

open Classical

variable {α β γ : Type}

/-- Each point of `Y` has neighbors of total weight one in `X`. -/
def NeighborMass (X : List α) (Y : List β) (f : α → Rat) (R : α → β → Prop) : Prop :=
  ∀ y ∈ Y, sumListRat (X.map fun x => if R x y then f x else 0) = 1

theorem NeighborMass.exists_neighbor {X : List α} {Y : List β} {f : α → Rat} {R : α → β → Prop}
    (h : NeighborMass X Y f R) {y : β} (hy : y ∈ Y) : ∃ x ∈ X, R x y := by
  apply Classical.byContradiction
  intro hn
  have h₀ : sumListRat (X.map fun x => if R x y then f x else 0) = 0 := by
    apply sumListRat_map_zero
    intro x hx
    exact if_neg (fun hxy => hn ⟨x, hx, hxy⟩)
  rw [h y hy] at h₀
  grind

/-- Symmetric matching between three sets, given once for each unordered pair.
For any triple, two matches force the third. -/
structure MatchTriangle (α β γ : Type) where
  X : List α
  Y : List β
  Z : List γ
  f : α → Rat
  g : β → Rat
  h : γ → Rat
  xy : α → β → Prop
  xz : α → γ → Prop
  yz : β → γ → Prop
  mxy : NeighborMass X Y f xy
  myx : NeighborMass Y X g (fun y x => xy x y)
  mxz : NeighborMass X Z f xz
  mzx : NeighborMass Z X h (fun z x => xz x z)
  myz : NeighborMass Y Z g yz
  mzy : NeighborMass Z Y h (fun z y => yz y z)
  agreeXY : ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, xy x y → (xz x z ↔ yz y z)
  agreeXZ : ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, xz x z → (xy x y ↔ yz y z)

namespace MatchTriangle

variable (T : MatchTriangle α β γ)

def colorX (x : α) : β → Prop := fun y => y ∈ T.Y ∧ T.xy x y
def colorZ (z : γ) : β → Prop := fun y => y ∈ T.Y ∧ T.yz y z

noncomputable def colorY (y : β) : β → Prop :=
  if hy : y ∈ T.Y then T.colorX (Classical.choose (T.mxy.exists_neighbor hy)) else fun _ => False

theorem xz_iff {x : α} {z : γ} (hx : x ∈ T.X) (hz : z ∈ T.Z) :
    T.xz x z ↔ T.colorX x = T.colorZ z := by
  constructor
  · intro hm
    funext y
    apply propext
    exact ⟨fun ⟨hy, hxy⟩ => ⟨hy, (T.agreeXZ x hx y hy z hz hm).mp hxy⟩,
      fun ⟨hy, hyz⟩ => ⟨hy, (T.agreeXZ x hx y hy z hz hm).mpr hyz⟩⟩
  · intro h
    obtain ⟨y, hy, hxy⟩ := T.myx.exists_neighbor hx
    have hc : T.colorX x y := ⟨hy, hxy⟩
    rw [h] at hc
    exact (T.agreeXY x hx y hy z hz hxy).mpr hc.2

theorem xy_iff {x : α} {y : β} (hx : x ∈ T.X) (hy : y ∈ T.Y) :
    T.xy x y ↔ T.colorX x = T.colorY y := by
  let u := Classical.choose (T.mxy.exists_neighbor hy)
  have hu : u ∈ T.X ∧ T.xy u y := Classical.choose_spec (T.mxy.exists_neighbor hy)
  rw [colorY, dif_pos hy]
  constructor
  · intro hxy
    obtain ⟨z, hz, hyz⟩ := T.mzy.exists_neighbor hy
    have hxz := (T.agreeXY x hx y hy z hz hxy).mpr hyz
    have huz := (T.agreeXY u hu.1 y hy z hz hu.2).mpr hyz
    exact ((T.xz_iff hx hz).mp hxz).trans ((T.xz_iff hu.1 hz).mp huz).symm
  · intro h
    have hc : T.colorX u y := ⟨hy, hu.2⟩
    change T.colorX x = T.colorX u at h
    rw [← h] at hc
    exact hc.2

theorem yz_iff {y : β} {z : γ} (hy : y ∈ T.Y) (hz : z ∈ T.Z) :
    T.yz y z ↔ T.colorY y = T.colorZ z := by
  obtain ⟨x, hx, hxy⟩ := T.mxy.exists_neighbor hy
  rw [← (T.xy_iff hx hy).mp hxy, ← T.xz_iff hx hz]
  exact (T.agreeXY x hx y hy z hz hxy).symm

theorem common_match {x x' : α} (hx : x ∈ T.X) (hx' : x' ∈ T.X)
    (he : T.colorX x = T.colorX x') : ∃ y ∈ T.Y, T.xy x y ∧ T.xy x' y := by
  obtain ⟨y, hy, hxy⟩ := T.myx.exists_neighbor hx
  exact ⟨y, hy, hxy, (T.xy_iff hx' hy).mpr (he.symm.trans ((T.xy_iff hx hy).mp hxy))⟩

private theorem distinct_values {ι : Type} (l : List ι) :
    ∃ C : List ι, C.Nodup ∧ ∀ c, c ∈ C ↔ c ∈ l := by
  induction l with
  | nil => exact ⟨[], by simp⟩
  | cons a l ih =>
    obtain ⟨C, hnd, hC⟩ := ih
    by_cases h : a ∈ C
    · refine ⟨C, hnd, ?_⟩
      intro c
      rw [List.mem_cons, ← hC]
      exact ⟨Or.inr, fun h' => h'.elim (fun he => he.symm ▸ h) id⟩
    · refine ⟨a :: C, List.nodup_cons.mpr ⟨h, hnd⟩, ?_⟩
      intro c; simp only [List.mem_cons, hC]

/-- Every color appears in all three families. -/
noncomputable def colors : List (β → Prop) := Classical.choose (distinct_values (T.X.map T.colorX))

theorem colors_nodup : T.colors.Nodup :=
  (Classical.choose_spec (distinct_values (T.X.map T.colorX))).1

theorem mem_colors {c : β → Prop} : c ∈ T.colors ↔ ∃ x ∈ T.X, T.colorX x = c :=
  ((Classical.choose_spec (distinct_values (T.X.map T.colorX))).2 c).trans List.mem_map

theorem colorX_mem {x : α} (hx : x ∈ T.X) : T.colorX x ∈ T.colors :=
  T.mem_colors.mpr ⟨x, hx, rfl⟩

theorem colorY_mem {y : β} (hy : y ∈ T.Y) : T.colorY y ∈ T.colors := by
  obtain ⟨x, hx, hxy⟩ := T.mxy.exists_neighbor hy
  exact T.mem_colors.mpr ⟨x, hx, (T.xy_iff hx hy).mp hxy⟩

theorem colorZ_mem {z : γ} (hz : z ∈ T.Z) : T.colorZ z ∈ T.colors := by
  obtain ⟨x, hx, hxz⟩ := T.mxz.exists_neighbor hz
  exact T.mem_colors.mpr ⟨x, hx, (T.xz_iff hx hz).mp hxz⟩

theorem massX {c : β → Prop} (hc : c ∈ T.colors) :
    sumListRat (T.X.map fun x => if T.colorX x = c then T.f x else 0) = 1 := by
  obtain ⟨x, hx, rfl⟩ := T.mem_colors.mp hc
  obtain ⟨y, hy, hxy⟩ := T.myx.exists_neighbor hx
  rw [(T.xy_iff hx hy).mp hxy]
  refine Eq.trans (sumListRat_map_congr _ ?_) (T.mxy y hy)
  intro x' hx'
  simp only [T.xy_iff hx' hy]

theorem massY {c : β → Prop} (hc : c ∈ T.colors) :
    sumListRat (T.Y.map fun y => if T.colorY y = c then T.g y else 0) = 1 := by
  obtain ⟨x, hx, rfl⟩ := T.mem_colors.mp hc
  refine Eq.trans (sumListRat_map_congr _ ?_) (T.myx x hx)
  intro y hy
  simp only [T.xy_iff hx hy, eq_comm (a := T.colorX x)]

theorem massZ {c : β → Prop} (hc : c ∈ T.colors) :
    sumListRat (T.Z.map fun z => if T.colorZ z = c then T.h z else 0) = 1 := by
  obtain ⟨x, hx, rfl⟩ := T.mem_colors.mp hc
  refine Eq.trans (sumListRat_map_congr _ ?_) (T.mzx x hx)
  intro z hz
  simp only [T.xz_iff hx hz, eq_comm (a := T.colorX x)]

private theorem sum_by_colors (C : List (β → Prop)) (hC : C.Nodup)
    (hcov : ∀ x ∈ T.X, T.colorX x ∈ C) (F : α → Rat) :
    sumListRat (C.map fun c =>
      sumListRat (T.X.map fun x => if T.colorX x = c then F x else 0)) =
    sumListRat (T.X.map F) := by
  rw [sumListRat_map_swap]
  apply sumListRat_map_congr
  intro x hx
  rw [sumListRat_map_single_eq C hC (T.colorX x) (fun _ => F x), if_pos (hcov x hx)]

theorem colors_length : (T.colors.length : Rat) = sumListRat (T.X.map T.f) := by
  rw [← T.sum_by_colors T.colors T.colors_nodup (fun _ hx => T.colorX_mem hx) T.f]
  calc
    _ = sumListRat (T.colors.map fun _ => 1) := by rw [sumListRat_map_const, Rat.mul_one]
    _ = _ := sumListRat_map_congr _ (fun _ hc => (T.massX hc).symm)

/-- One representative of each color suffices to sum a color-constant function. -/
theorem sum_representatives {ι : Type} (I : List ι) (hnd : I.Nodup) (hs : I.length = T.colors.length)
    (p : ι → α) (hp : ∀ i ∈ I, p i ∈ T.X)
    (hinj : ∀ i ∈ I, ∀ j ∈ I, T.colorX (p i) = T.colorX (p j) → i = j)
    (F : α → Rat) (hF : ∀ x ∈ T.X, ∀ x' ∈ T.X, T.colorX x = T.colorX x' → F x = F x') :
    sumListRat (I.map fun i => F (p i)) = sumListRat (T.X.map fun x => T.f x * F x) := by
  let C := I.map fun i => T.colorX (p i)
  have hC : C.Nodup := nodup_map_on hnd hinj
  have hsub : C ⊆ T.colors := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
    exact T.colorX_mem (hp i hi)
  have hcov : ∀ x ∈ T.X, T.colorX x ∈ C := by
    intro x hx
    apply Classical.byContradiction
    intro hn
    have h' : (T.colorX x :: C).Nodup := List.nodup_cons.mpr ⟨hn, hC⟩
    have hsub' : T.colorX x :: C ⊆ T.colors := by
      intro c hc
      exact (List.mem_cons.mp hc).elim (fun he => he.symm ▸ T.colorX_mem hx) (fun h => hsub h)
    have hlt := h'.length_le_of_subset hsub'
    rw [List.length_cons, show C.length = I.length from List.length_map _] at hlt
    omega
  rw [← T.sum_by_colors C hC hcov (fun x => T.f x * F x)]
  unfold C
  rw [List.map_map]
  apply sumListRat_map_congr
  intro i hi
  have hmi := T.massX (T.colorX_mem (hp i hi))
  calc
    _ = sumListRat (T.X.map fun x => if T.colorX x = T.colorX (p i) then T.f x else 0) * F (p i) :=
      by rw [hmi, Rat.one_mul]
    _ = _ := by
      rw [← sumListRat_map_mul_right]
      apply sumListRat_map_congr
      intro x hx
      by_cases h : T.colorX x = T.colorX (p i)
      · rw [if_pos h, if_pos h, hF x hx (p i) (hp i hi) h]
      · rw [if_neg h, if_neg h, Rat.zero_mul]

end MatchTriangle
end FJ.Lattices.LongShadows.IntLattice
