import FJ.CodingTheory.BinaryShadows.SimplexSum

/-!
## The binary Gram form

The coefficient of `u uᵀ` is the integer weight at `u` reduced modulo two.
The rank is computed on the ambient dual, so it remains unchanged when
extra zero coordinates are adjoined.
-/
namespace FJ.BinaryShadows

open Classical
noncomputable section

variable {n : Nat} {U W : Code n} {a b c : Word n → Int}

theorem sumInt_mod_two {f g : Word n → Int} (h : ∀ u, f u % 2 = g u % 2) :
    sumInt f % 2 = sumInt g % 2 := by
  unfold sumInt
  generalize allWords n = l
  induction l with
  | nil => rfl
  | cons u l ih =>
    simp only [List.map_cons, listSumInt_cons]
    have := h u
    omega

/-- Pairing on the dual induced by the matrix `∑ a(u) u uᵀ` over the binary field. -/
def gramPair (a : Word n → Int) (x y : Word n) : Bool :=
  decide (sumInt (fun u => if dot x u && dot y u then a u else 0) % 2 = 1)

/-- Radical of the pairing. -/
def gramRad (a : Word n → Int) : Code n := fun x => ∀ y, gramPair a x y = false

def gramRank (a : Word n → Int) : Nat := n - dim (gramRad a)

theorem gramPair_false_iff (a : Word n → Int) (x y : Word n) :
    gramPair a x y = false ↔ sumInt (fun u => if dot x u && dot y u then a u else 0) % 2 = 0 := by
  simp only [gramPair, decide_eq_false_iff_not]
  omega

theorem gramPair_comm (a : Word n → Int) (x y : Word n) : gramPair a x y = gramPair a y x := by
  simp only [gramPair, Bool.and_comm]

@[simp] theorem gramPair_zero (a : Word n → Int) (x : Word n) :
    gramPair a (zero n) x = false := by simp [gramPair, sumInt_zero]

private theorem parity_add (x y : Int) :
    decide ((x + y) % 2 = 1) = (decide (x % 2 = 1) ^^ decide (y % 2 = 1)) := by
  cases hx : decide (x % 2 = 1) <;> cases hy : decide (y % 2 = 1) <;>
    simp at hx hy ⊢ <;> omega

theorem gramPair_add (a : Word n → Int) (x y z : Word n) :
    gramPair a (x ⊞ y) z = (gramPair a x z ^^ gramPair a y z) := by
  let f (t u : Word n) := if dot t u && dot z u then a u else 0
  have h : ∀ u, f (x ⊞ y) u % 2 = (f x u + f y u) % 2 := by
    intro u
    unfold f
    rw [dot_add]
    cases dot x u <;> cases dot y u <;> cases dot z u <;> simp <;> omega
  unfold gramPair
  rw [sumInt_mod_two h, sumInt_add, parity_add]

theorem gramPair_add_right (a : Word n → Int) (x y z : Word n) :
    gramPair a x (y ⊞ z) = (gramPair a x y ^^ gramPair a x z) := by
  rw [gramPair_comm, gramPair_add, gramPair_comm _ y, gramPair_comm _ z]

theorem gramPair_sum (h : ∀ u, a u = b u + c u) (x y : Word n) :
    gramPair a x y = (gramPair b x y ^^ gramPair c x y) := by
  unfold gramPair
  have he (u : Word n) : (if dot x u && dot y u then a u else 0) =
      (if dot x u && dot y u then b u else 0) + (if dot x u && dot y u then c u else 0) := by
    split <;> simp [h]
  rw [sumInt_congr he, sumInt_add, parity_add]

theorem gramRad_linear (a : Word n → Int) : Linear (gramRad a) :=
  ⟨gramPair_zero a, fun hx hy z => by rw [gramPair_add, hx z, hy z]; rfl⟩

theorem gramPair_congr {x y z : Word n}
    (h : ∀ u, a u ≠ 0 → dot y u = dot z u) : gramPair a x y = gramPair a x z := by
  unfold gramPair
  have he (u : Word n) : (if dot x u && dot y u then a u else 0) =
      (if dot x u && dot z u then a u else 0) := by
    by_cases hu : a u = 0
    · simp [hu]
    · rw [h u hu]
  rw [sumInt_congr he]

theorem perp_sub_gramRad (hs : ∀ u, a u ≠ 0 → U u) :
    ∀ x, perp U x → gramRad a x := by
  intro x hx y
  rw [gramPair_comm, gramPair_congr (z := zero n) (fun u hu => by simp [hx _ (hs u hu)]),
    gramPair_comm, gramPair_zero]

theorem dim_le_ambient (hU : Linear U) : dim U ≤ n := by
  have := dim_add_dim_perp hU
  omega

theorem gramRank_le (hU : Linear U) (hs : ∀ u, a u ≠ 0 → U u) : gramRank a ≤ dim U := by
  have h := dim_mono (Linear.perp _) (gramRad_linear _) (perp_sub_gramRad hs)
  have := dim_add_dim_perp hU
  unfold gramRank
  omega

/-- Ranks add when the supports lie in disjoint subspaces. -/
theorem gramRank_direct (hU : Linear U) (hW : Linear W)
    (hdisj : ∀ u, U u → W u → u = zero n) (h : ∀ u, a u = b u + c u)
    (hb : ∀ u, b u ≠ 0 → U u) (hc : ∀ u, c u ≠ 0 → W u) :
    gramRank a = gramRank b + gramRank c := by
  have hrad : gramRad a = interSub (gramRad b) (gramRad c) := by
    funext x
    apply propext
    constructor
    · intro hx
      have hxb : gramRad b x := by
        intro y
        obtain ⟨theta, h₁, h₂⟩ := glue_characters hU hW hdisj y (zero n)
        have he := hx theta
        rw [gramPair_sum h,
          gramPair_congr (a := b) (fun u hu => h₁ u (hb u hu)),
          gramPair_congr (a := c) (fun u hu => h₂ u (hc u hu)),
          gramPair_comm c, gramPair_zero, Bool.xor_false] at he
        exact he
      refine ⟨hxb, ?_⟩
      intro y
      have he := hx y
      rwa [gramPair_sum h, hxb y, Bool.false_xor] at he
    · rintro ⟨hx, hy⟩ z
      rw [gramPair_sum h, hx z, hy z]
      rfl
  have hsum : addSub (gramRad b) (gramRad c) = fun _ => True := by
    funext x
    apply propext
    apply iff_true_intro
    obtain ⟨theta, h₁, h₂⟩ := glue_characters hU hW hdisj x (zero n)
    exact ⟨x ⊞ theta, theta,
      perp_sub_gramRad hb _ (fun u hu => by simp [dot_add, h₁ _ hu]),
      perp_sub_gramRad hc _ (fun u hu => by simp [h₂ _ hu]), by simp [plus_assoc]⟩
  have hg := dim_addSub_add_dim_interSub (gramRad_linear b) (gramRad_linear c)
  rw [hsum, dim_top, ← hrad] at hg
  have hb' := dim_le_ambient (gramRad_linear b)
  have hc' := dim_le_ambient (gramRad_linear c)
  unfold gramRank
  omega

/-- Cutting a subspace by one linear equation costs at most one dimension. -/
theorem dim_kernel_bound (hU : Linear U) (f : Word n → Bool)
    (hf : ∀ x y, f (x ⊞ y) = (f x ^^ f y)) :
    Linear (fun x => U x ∧ f x = false) ∧
    dim U ≤ dim (fun x => U x ∧ f x = false) + 1 := by
  let K := fun x => U x ∧ f x = false
  have hf0 : f (zero n) = false := by simpa using hf (zero n) (zero n)
  have hK : Linear K :=
    ⟨⟨hU.zero_mem, hf0⟩, fun hx hy => ⟨hU.add_mem hx.1 hy.1, by simp [hf, hx.2, hy.2]⟩⟩
  refine ⟨hK, ?_⟩
  by_cases he : ∀ u, U u → f u = false
  · have := dim_mono hU hK fun x hx => ⟨hx, he x hx⟩
    exact Nat.le_succ_of_le this
  obtain ⟨v, hv, hv1⟩ : ∃ v, U v ∧ f v = true :=
    Classical.byContradiction fun h => he fun v hv =>
      Bool.eq_false_iff.mpr fun hv1 => h ⟨v, hv, hv1⟩
  apply Nat.le_trans _ (dim_adjoin_le hK v)
  apply dim_mono hU (hK.adjoin v)
  intro x hx
  cases h : f x
  · exact Or.inl ⟨hx, h⟩
  · exact Or.inr ⟨hU.add_mem hx hv, by simp [hf, h, hv1]⟩

/-- Projecting the coefficient system modulo a pivot restricts the pairing
to its annihilator. The rank can decrease by at most two. -/
theorem gramRank_project {v : Word n} (hv : v ≠ zero n)
    (hp : ∀ x y, dot x v = false → dot y v = false → gramPair b x y = gramPair a x y) :
    gramRank a ≤ gramRank b + 2 := by
  obtain ⟨i, hi⟩ := exists_true_of_ne_zero hv
  obtain ⟨hK, hk⟩ := dim_kernel_bound (gramRad_linear b) (fun x => dot x v)
    (fun x y => dot_add x y v)
  obtain ⟨hS, hs⟩ := dim_kernel_bound hK (fun x => gramPair a x (unit i))
    (fun x y => gramPair_add a x y _)
  have hle := dim_mono hS (gramRad_linear a) (by
    rintro x ⟨⟨hx, hxv⟩, hxi⟩ y
    cases hy : dot y v
    · rw [← hp x y hxv hy]; exact hx _
    · have h : dot (y ⊞ unit i) v = false := by simp [dot_add, dot_unit, hy, hi]
      have hb := hx (y ⊞ unit i)
      rwa [hp x _ hxv h, gramPair_add_right, hxi, Bool.xor_false] at hb)
  unfold gramRank
  omega

/-- Modulo two, cancellation at the pivot just adds the two coefficients
in every nonzero quotient class. -/
theorem gramRank_restrict {v : Word n} {i : Fin n} (hi : v i = true)
    (hb : ∀ u, b u % 2 = (if u i = false ∧ u ≠ zero n then a u + a (u ⊞ v) else 0) % 2) :
    gramRank a ≤ gramRank b + 2 := by
  have hv : v ≠ zero n := fun h => by simp [h, zero] at hi
  apply gramRank_project hv
  intro x y hx hy
  let f := fun u => if dot x u && dot y u then a u else 0
  let g := fun u => if u i = false then f u else 0
  let k := fun u => if u i = true then f u else 0
  have hs : sumInt f = sumInt (fun u => g u + k (u ⊞ v)) := by
    rw [sumInt_add, sumInt_shift, ← sumInt_add]
    exact sumInt_congr fun u => by cases hu : u i <;> simp [g, k, hu]
  have he (u) : (if dot x u && dot y u then b u else 0) % 2 =
      (g u + k (u ⊞ v)) % 2 := by
    by_cases hu : u = zero n
    · subst hu
      simp [g, k, f, hx, hy, zero]
    · cases h : u i <;> cases hx' : dot x u <;> cases hy' : dot y u <;>
        simp [g, k, f, h, hi, hx, hy, hx', hy', dot_add_right, hb u, hu]
  unfold gramPair
  rw [sumInt_mod_two he, ← hs]

private def commonCount (U : Code n) (x y : Word n) : Int :=
  sumInt fun u => if U u ∧ dot x u = true ∧ dot y u = true then (1 : Int) else 0

private theorem gramPair_uniform {z : Int} (hs : ∀ u, a u ≠ 0 → U u)
    (ha : ∀ u, U u → u ≠ zero n → a u % 2 = z % 2) (x y : Word n) :
    gramPair a x y = decide ((z * commonCount U x y) % 2 = 1) := by
  unfold gramPair commonCount
  rw [← sumInt_mul]
  have he (u : Word n) : (if dot x u && dot y u then a u else 0) % 2 =
      (z * (if U u ∧ dot x u = true ∧ dot y u = true then 1 else 0)) % 2 := by
    by_cases hu0 : u = zero n
    · subst hu0; simp
    by_cases hu : U u
    · cases hx : dot x u <;> cases hy : dot y u <;> simp [hu, ha u hu hu0]
    · have h0 := Classical.byContradiction fun h => hu (hs u h)
      simp [hu, show a u = 0 from h0]
  rw [sumInt_mod_two he]

private theorem commonCount_formula (hU : Linear U) (x y : Word n) :
    4 * commonCount U x y + (if perp U x then (card U : Int) else 0) +
      (if perp U y then (card U : Int) else 0) =
      (card U : Int) + (if perp U (x ⊞ y) then (card U : Int) else 0) := by
  rw [← sum_bsign_subspace hU x, ← sum_bsign_subspace hU y,
    ← sum_bsign_subspace hU (x ⊞ y), ← sumInt_indicator U]
  unfold commonCount
  rw [← sumInt_mul, ← sumInt_add, ← sumInt_add, ← sumInt_add]
  apply sumInt_congr
  intro u
  by_cases hu : U u
  · rw [dot_add]
    cases dot x u <;> cases dot y u <;> simp [hu, bsign]
  · simp [hu]

/-- Every constant-parity punctured block of dimension at least three has
zero Gram form. The common support of two linear forms has even size. -/
theorem gramRank_uniform_ge_three {z : Int} (hU : Linear U) (hd : 3 ≤ dim U)
    (hs : ∀ u, a u ≠ 0 → U u)
    (ha : ∀ u, U u → u ≠ zero n → a u % 2 = z % 2) :
    gramRank a = 0 := by
  have hcard : card U = 8 * 2 ^ (dim U - 3) := by
    rw [card_eq_pow_dim hU, show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add,
      Nat.add_sub_of_le hd]
  have hr : gramRad a = fun _ => True := by
    funext x
    apply propext
    apply iff_true_intro
    intro y
    have hc := commonCount_formula hU x y
    rw [hcard] at hc
    have he : commonCount U x y % 2 = 0 := by
      split at hc <;> split at hc <;> split at hc <;> omega
    rw [gramPair_uniform hs ha, Int.mul_emod, he]
    simp
  rw [gramRank, hr, dim_top, Nat.sub_self]

/-- In dimension two the punctured block has three points. Odd
coefficients give a nondegenerate pairing on the dual of the block. -/
theorem gramRank_uniform_two (hU : Linear U) (hd : dim U = 2) (hs : ∀ u, a u ≠ 0 → U u)
    (ha : ∀ u, U u → u ≠ zero n → a u % 2 = 1) :
    gramRank a = 2 := by
  have hr : gramRad a = perp U := by
    funext x
    apply propext
    refine ⟨?_, perp_sub_gramRad hs x⟩
    intro hx
    apply Classical.byContradiction
    intro hnx
    obtain ⟨hK, hdim⟩ := dim_kernel_bound hU (fun u => dot x u) (dot_add_right x)
    obtain ⟨v, ⟨hv, hxv⟩, hv0⟩ :
        ∃ v, (U v ∧ dot x v = false) ∧ v ≠ zero n := by
      apply card_pos.mp
      rw [card_nonzero hK]
      have : 2 ^ 1 ≤ 2 ^ dim (fun u => U u ∧ dot x u = false) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    obtain ⟨i, hi⟩ := exists_true_of_ne_zero hv0
    have hy : ¬perp U (unit i) := fun h => by
      have := h _ hv
      simp [dot_unit, hi] at this
    have hxy : ¬perp U (x ⊞ unit i) := fun h => by
      have := h _ hv
      simp [dot_add, hxv, dot_unit, hi] at this
    have hc := commonCount_formula hU x (unit i)
    simp only [hnx, hy, hxy, ↓reduceIte, card_eq_pow_dim hU, hd] at hc
    have h₁ : commonCount U x (unit i) = 1 := by omega
    have h₂ := hx (unit i)
    rw [gramPair_uniform (z := 1) hs ha, h₁] at h₂
    exact Bool.noConfusion h₂
  rw [gramRank, hr]
  have := dim_add_dim_perp hU
  omega

end
end FJ.BinaryShadows
