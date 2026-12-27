import FJ.CodingTheory.BinaryShadows.Columns

/-!
## Binary linear anticodes

The effective length counts active coordinates, including repetitions.
The Gram rank is the codimension of the hull. At equality every nonzero
column occurs exactly once and the column space splits into punctured
subspaces of dimensions two, three and four.
-/
namespace FJ.BinaryShadows

open Classical
noncomputable section

variable {n r B : Nat} {D : Code n} {col : Fin n → Word r}

private theorem columns_top : Linear (fun _ : Word r => True) :=
  ⟨trivial, fun _ _ => trivial⟩

/-- The balanced envelope for every linear code, with zero columns ignored. -/
theorem anticode_envelope (hD : Linear D) (hmax : ∀ v, D v → weight v ≤ B) :
    size (active D) ≤ 2 * B ∧
    simplexCost (dim D) (2 * B - size (active D)) ≤ size (active D) := by
  obtain ⟨col, h⟩ := column_model hD
  obtain ⟨hle, hE⟩ := h.spectrum hmax
  have hc := excess_cost columns_top _ (columnWeights_zero col) h.spans hE
  rw [dim_top] at hc
  exact ⟨hle, Nat.le_trans hc h.support_le.1⟩

/-- Each supporting line of the balanced envelope. The line `q=3`
recovers `8r + 16ℓ ≤ 34B`. -/
theorem anticode_line (hD : Linear D) (hmax : ∀ v, D v → weight v ≤ B) (q : Nat) :
    2 ^ q * dim D + simplexPenalty q * size (active D) ≤
      size (active D) + simplexPenalty q * (2 * B) := by
  obtain ⟨col, h⟩ := column_model hD
  obtain ⟨hle, hE⟩ := h.spectrum hmax
  have hc := excess_line columns_top _ (columnWeights_zero col) (fun _ _ => trivial)
    h.spans hE q
  rw [dim_top] at hc
  have ht := Nat.mul_le_mul_left (simplexPenalty q) hle
  have := h.support_le.1
  rw [Nat.mul_sub] at hc
  omega

private theorem ColumnModel.gram_bound (h : ColumnModel D col) (hD : Linear D)
    (hmax : ∀ v, D v → weight v ≤ B) :
    8 * dim D + 2 * (dim D - dim (interSub D (perp D))) ≤
      card (fun u => columnWeights col u ≠ 0) + 17 * (2 * B - size (active D)) := by
  have hc := excess_gram columns_top _ (columnWeights_zero col) h.spans (h.spectrum hmax).2
  rw [dim_top, h.gram hD] at hc
  have := h.dimension hD; omega

/-- The Gram refinement of the anticode bound. -/
theorem anticode_gram (hD : Linear D) (hmax : ∀ v, D v → weight v ≤ B) :
    8 * dim D + 16 * size (active D) + 2 * (dim D - dim (interSub D (perp D))) ≤ 34 * B := by
  obtain ⟨col, h⟩ := column_model hD
  have := h.gram_bound hD hmax
  have := h.support_le.1
  have := (h.spectrum hmax).1
  omega

/-- Equality in the Gram refinement. The count of two-dimensional blocks
is determined by the hull, even for an arbitrary choice of generator. -/
theorem ColumnModel.gram_eq (h : ColumnModel D col) (hD : Linear D)
    (hmax : ∀ v, D v → weight v ≤ B)
    (heq : 8 * dim D + 16 * size (active D) + 2 * (dim D - dim (interSub D (perp D))) = 34 * B) :
    ∃ Us : List (Code r),
      (∀ i j, active D i → col i = col j → i = j) ∧
      (∀ u, (∃ i, active D i ∧ col i = u) ↔ simplexSupport Us u) ∧
      (∀ U ∈ Us, Linear U ∧ 2 ≤ dim U ∧ dim U ≤ 4) ∧
      (∀ u, sumSubList Us u) ∧
      (Us.map dim).sum = dim D ∧
      Us.length + size (active D) = 2 * B ∧
      2 * ((Us.map dim).count 2) = dim D - dim (interSub D (perp D)) := by
  obtain ⟨hle, hE⟩ := h.spectrum hmax
  have hcard : card (fun u => columnWeights col u ≠ 0) = size (active D) := by
    have := h.gram_bound hD hmax
    have := h.support_le.1
    omega
  obtain ⟨Us, mu, hlen, hL, hsum, hd, hs⟩ :=
    (excess_gram_eq_iff columns_top _ (columnWeights_zero col) h.spans).mp
      ⟨hE, by rw [dim_top, h.gram hD, hcard]; have := h.dimension hD; omega⟩
  have hlin : ∀ U ∈ Us, Linear U := fun U hu => (hL U hu).1
  have hdir : dim (sumSubList Us) = (Us.map dim).sum := by rw [hsum, hd]
  refine ⟨Us, h.distinct hcard, fun u =>
    (h.support_iff u).symm.trans ((simplexSigns_iff.mp hs).1 u), hL,
    by rw [hsum]; simp, by rw [hd, dim_top, h.dimension hD], by omega, ?_⟩
  rw [← h.gram hD, hs, gramRank_simplexSigns hlin hdir (fun U hu => (hL U hu).2.1)]

private theorem no_three (ds : List Nat) (hd : ∀ d ∈ ds, 2 ≤ d ∧ d ≤ 4) :
    4 * ds.count 2 + (ds.map fun d => 2 ^ d - 1).sum + ds.length ≤ 4 * ds.sum ∧
    (4 * ds.count 2 + (ds.map fun d => 2 ^ d - 1).sum + ds.length = 4 * ds.sum →
      ∀ d ∈ ds, d = 2 ∨ d = 4) := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    obtain ⟨h, ht⟩ := List.forall_mem_cons.mp hd
    obtain ⟨h₁, h₂⟩ := ih ht
    simp only [List.sum_cons, List.map_cons, List.length_cons, List.forall_mem_cons]
    rcases (show d = 2 ∨ d = 3 ∨ d = 4 by omega) with rfl | rfl | rfl
    · simp; exact ⟨by omega, fun he => h₂ (by omega)⟩
    · simp; omega
    · simp; exact ⟨by omega, fun he => h₂ (by omega)⟩

/-- At the equality parameters of a shortening of a self-orthogonal code,
the only possible blocks have dimensions two and four. -/
theorem anticode_gram_eq (hD : Linear D) (hmax : ∀ v, D v → weight v ≤ B)
    (heq : 8 * dim D + 16 * size (active D) + 2 * (dim D - dim (interSub D (perp D))) = 34 * B)
    (hrel : B + (dim D - dim (interSub D (perp D))) = 2 * dim D) :
    ∃ (col : Fin n → Word (dim D)) (Us : List (Code (dim D))),
      (∀ lam, D (fun i => dot lam (col i))) ∧
      (∀ v, D v → ∃ lam, v = fun i => dot lam (col i)) ∧
      (∀ i, active D i ↔ col i ≠ zero (dim D)) ∧
      (∀ i j, active D i → col i = col j → i = j) ∧
      (∀ u, (∃ i, active D i ∧ col i = u) ↔ ∃ U ∈ Us, U u ∧ u ≠ zero (dim D)) ∧
      (∀ U ∈ Us, Linear U ∧ (dim U = 2 ∨ dim U = 4)) ∧
      (∀ u, sumSubList Us u) ∧
      (Us.map dim).sum = dim D ∧
      Us.length + size (active D) = 2 * B ∧
      2 * ((Us.map dim).count 2) = dim D - dim (interSub D (perp D)) := by
  obtain ⟨col, h⟩ := column_model hD
  obtain ⟨Us, hd, hs, hL, hsum, hr, hlen, hg⟩ := h.gram_eq hD hmax heq
  have hlin : ∀ U ∈ Us, Linear U := fun U hu => (hL U hu).1
  have hdir : dim (sumSubList Us) = (Us.map dim).sum := by
    have he : sumSubList Us = fun _ => True := funext fun x => propext (iff_true_intro (hsum x))
    rw [he, dim_top, hr]
  have hcost : ((Us.map dim).map fun d => 2 ^ d - 1).sum = size (active D) := by
    rw [← card_simplexSupport hlin hdir, card_eq (fun u => ((h.support_iff u).trans (hs u)).symm)]
    have := h.gram_bound hD hmax
    have := h.support_le.1
    omega
  have h₃ := (no_three (Us.map dim) (by
    intro d hmem
    obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hmem
    exact (hL U hU).2)).2 (by rw [hcost, List.length_map, hr]; omega)
  exact ⟨col, Us, h.mem, h.onto, h.active_iff, hd, hs, fun U hU =>
    ⟨(hL U hU).1, h₃ _ (List.mem_map.mpr ⟨U, hU, rfl⟩)⟩, hsum, hr, hlen, hg⟩

/-- A functional separating a point from a subspace. -/
theorem separate_word {U : Code r} (hU : Linear U) {x : Word r} (hx : ¬U x) :
    ∃ lam, perp U lam ∧ dot lam x = true := by
  apply Classical.byContradiction
  intro hn
  apply hx
  apply (perp_perp hU x).mp
  intro y hy
  rw [dot_comm]
  exact Bool.eq_false_iff.mpr fun h => hn ⟨y, hy, h⟩

private def HasTriangle (A : Code r) : Prop :=
  ∃ x y z p q : Word r, A x ∧ A y ∧ A z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ z = x ⊞ y ∧
    (∀ u, A u → (dot p u = true ↔ u = x ∨ u = y)) ∧
    (∀ u, A u → (dot q u = true ↔ u = x ∨ u = z))

private theorem triangle_plane {U : Code r} (hU : Linear U) (hd : dim U = 2) :
    HasTriangle (fun u => U u ∧ u ≠ zero r) := by
  let A := fun u => U u ∧ u ≠ zero r
  have hc : card A = 3 := by rw [show card A = _ from card_nonzero hU, hd]
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < card A by omega)
  obtain ⟨y, hy, hxy⟩ : ∃ y, A y ∧ x ≠ y := by
    apply Classical.byContradiction
    intro hn
    have hle : card A ≤ card (fun u => u = x) := card_mono (fun u hu => by
      exact Classical.byContradiction fun h => hn ⟨u, hu, Ne.symm h⟩)
    rw [card_single] at hle
    omega
  let z := x ⊞ y
  have hz : A z := ⟨hU.add_mem hx.1 hy.1, fun h => hxy (by
    have := congrArg (· ⊞ y) h
    simpa [z, plus_assoc] using this)⟩
  have hxz : x ≠ z := fun h => hy.2 (by
    have := congrArg (plus x) h.symm; simpa [z, ← plus_assoc] using this)
  have hyz : y ≠ z := fun h => hx.2 (by
    have := congrArg (· ⊞ y) h.symm; simpa [z, plus_assoc] using this)
  have hall : ∀ u, A u → u = x ∨ u = y ∨ u = z := by
    refine subset_eq_of_card_eq (P := fun u => u = x ∨ u = y ∨ u = z) (Q := A)
      (by rintro u (rfl | rfl | rfl) <;> assumption) ?_
    rw [card_split (P := fun u => u = x) (Q := fun u => u = y ∨ u = z)
        (fun _ => Iff.rfl) (by grind),
      card_split (P := fun u => u = y) (Q := fun u => u = z)
        (fun _ => Iff.rfl) (by grind), card_single, card_single, card_single, hc]
  have sep (u v : Word r) (hu : A u) (hne : u ≠ v) :
      ∃ f, dot f u = true ∧ dot f v = false := by
    let L : Code r := fun t => t = zero r ∨ t = v
    have hL : Linear L := by
      refine ⟨.inl rfl, ?_⟩
      rintro s t (rfl | rfl) (rfl | rfl) <;> simp [L]
    obtain ⟨f, hf, he⟩ := separate_word hL (x := u) (fun h => h.elim hu.2 hne)
    exact ⟨f, he, hf v (.inr rfl)⟩
  obtain ⟨q, hqx, hqy⟩ := sep x y hx hxy
  obtain ⟨t, hty, htx⟩ := sep y x hy (Ne.symm hxy)
  refine ⟨x, y, z, q ⊞ t, q, hx, hy, hz, hxy, hxz, hyz, rfl, ?_, ?_⟩
  · intro u hu
    rcases hall u hu with rfl | rfl | rfl
    · simp [dot_add, hqx, htx]
    · simp [dot_add, hqy, hty]
    · simp only [Ne.symm hxz, Ne.symm hyz]
      simp [z, dot_add, dot_add_right, hqx, htx, hqy, hty]
  · intro u hu
    rcases hall u hu with rfl | rfl | rfl
    · simp [hqx]
    · simp [hqy, Ne.symm hxy, hyz]
    · simp [z, dot_add_right, hqx, hqy]

private theorem triangle_extend {A B C U W : Code r} (hU : Linear U) (hW : Linear W)
    (hdisj : ∀ u, U u → W u → u = zero r)
    (hA : ∀ u, A u → U u) (hB : ∀ u, B u → W u ∧ u ≠ zero r)
    (hC : ∀ u, C u ↔ A u ∨ B u) (ht : HasTriangle A) : HasTriangle C := by
  obtain ⟨x, y, z, p, q, hx, hy, hz, hxy, hxz, hyz, he, hp, hq⟩ := ht
  have lift (f u v : Word r) (hu : A u) (hv : A v)
      (hf : ∀ w, A w → (dot f w = true ↔ w = u ∨ w = v)) :
      ∃ g, ∀ w, C w → (dot g w = true ↔ w = u ∨ w = v) := by
    obtain ⟨g, hg, hg'⟩ := glue_characters hU hW hdisj f (zero r)
    refine ⟨g, ?_⟩
    intro w hw
    rcases (hC w).mp hw with h | h
    · rw [hg w (hA w h)]
      exact hf w h
    · obtain ⟨hwW, hw0⟩ := hB w h
      have hwu : w ≠ u := fun h => hw0 (hdisj w (h ▸ hA u hu) hwW)
      have hwv : w ≠ v := fun h => hw0 (hdisj w (h ▸ hA v hv) hwW)
      simp [hg' w hwW, hwu, hwv]
  obtain ⟨p', hp'⟩ := lift p x y hx hy hp
  obtain ⟨q', hq'⟩ := lift q x z hx hz hq
  exact ⟨x, y, z, p', q', (hC x).mpr (.inl hx), (hC y).mpr (.inl hy),
    (hC z).mpr (.inl hz), hxy, hxz, hyz, he, hp', hq'⟩

private theorem triangle_sum {Us : List (Code r)} (hL : ∀ U ∈ Us, Linear U)
    (hd : dim (sumSubList Us) = (Us.map dim).sum) (h2 : 2 ∈ Us.map dim) :
    HasTriangle (simplexSupport Us) := by
  induction Us with
  | nil => simp at h2
  | cons U Us ih =>
    have hU := hL U List.mem_cons_self
    have hUs : ∀ W ∈ Us, Linear W := fun W hW => hL W (List.mem_cons_of_mem U hW)
    obtain ⟨hdisj, htail⟩ := sumSubList_direct_head U Us hU hUs (by simpa using hd)
    rcases List.mem_cons.mp h2 with he | he
    · exact triangle_extend hU (linear_sumSubList hUs) hdisj
        (fun _ hu => hu.1)
        (fun u hu => ⟨simplexSupport_sub hUs _ hu, by obtain ⟨_, _, _, h⟩ := hu; exact h⟩)
        (simplexSupport_cons U Us) (triangle_plane hU he.symm)
    · exact triangle_extend (linear_sumSubList hUs) hU (fun u h₁ h₂ => hdisj u h₂ h₁)
        (simplexSupport_sub hUs) (fun _ h => h)
        (fun u => (simplexSupport_cons U Us u).trans or_comm) (ih hUs htail he)

/-- A positive Gram rank at equality supplies an isolated simplex plane:
the code projects onto the even code on three positions and contains
that code supported on just those positions. -/
theorem anticode_triangle (hD : Linear D) (hmax : ∀ v, D v → weight v ≤ B)
    (heq : 8 * dim D + 16 * size (active D) + 2 * (dim D - dim (interSub D (perp D))) = 34 * B)
    (hpos : dim (interSub D (perp D)) < dim D) :
    ∃ i j k : Fin n, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ D (unit i ⊞ unit j) ∧ D (unit i ⊞ unit k) ∧
      (∀ v, D v → v k = (v i ^^ v j)) := by
  obtain ⟨col, h⟩ := column_model hD
  obtain ⟨Us, hd, hs, hL, hsum, hr, _, hg⟩ := h.gram_eq hD hmax heq
  have hdir : dim (sumSubList Us) = (Us.map dim).sum := by
    have he : sumSubList Us = fun _ => True := funext fun x => propext (iff_true_intro (hsum x))
    rw [he, dim_top, hr]
  have h₂ : 2 ∈ Us.map dim := List.count_pos_iff.mp (by omega)
  obtain ⟨x, y, z, p, q, hx, hy, hz, hxy, hxz, hyz, he, hp, hq⟩ :=
    triangle_sum (fun U hU => (hL U hU).1) hdir h₂
  obtain ⟨i, hi, rfl⟩ := (hs x).mpr hx
  obtain ⟨j, hj, rfl⟩ := (hs y).mpr hy
  obtain ⟨k, hk, rfl⟩ := (hs z).mpr hz
  have pair (i j : Fin n) (hi : active D i) (hj : active D j) (hij : i ≠ j)
      (f : Word (dim D)) (hf : ∀ u, simplexSupport Us u →
        (dot f u = true ↔ u = col i ∨ u = col j)) : D (unit i ⊞ unit j) := by
    have hex : evalColumns col f = unit i ⊞ unit j := by
      funext t
      by_cases ht : active D t
      · have hit : col t = col i ↔ i = t := ⟨fun h => hd i t hi h.symm, by rintro rfl; rfl⟩
        have hjt : col t = col j ↔ j = t := ⟨fun h => hd j t hj h.symm, by rintro rfl; rfl⟩
        apply Bool.eq_iff_iff.mpr
        rw [evalColumns, hf _ ((hs _).mp ⟨t, ht, rfl⟩), hit, hjt]
        by_cases hit' : i = t
        · subst t; simp [unit, Ne.symm hij]
        · simp [unit, hit']
      · have hz : col t = zero (dim D) :=
          Classical.byContradiction fun hn => ht ((h.active_iff t).mpr hn)
        have hit : i ≠ t := fun he => ht (he ▸ hi)
        have hjt : j ≠ t := fun he => ht (he ▸ hj)
        simp [evalColumns, hz, unit, hit, hjt]
    rw [← hex]
    exact h.mem _
  have hij : i ≠ j := fun h => hxy (congrArg col h)
  have hik : i ≠ k := fun h => hxz (congrArg col h)
  have hjk : j ≠ k := fun h => hyz (congrArg col h)
  refine ⟨i, j, k, hij, hik, hjk, pair i j hi hj hij p hp, pair i k hi hk hik q hq, ?_⟩
  intro v hv
  obtain ⟨lam, rfl⟩ := h.onto v hv
  simp only [evalColumns, he, dot_add_right]

end
end FJ.BinaryShadows
