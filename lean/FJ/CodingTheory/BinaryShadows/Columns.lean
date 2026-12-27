import FJ.CodingTheory.BinaryShadows.Gram

/-!
## From generator columns to character sums

Multiplicity is counted only on nonzero columns. The induced Gram
pairing is exactly the dot product on the code. Its radical corresponds
to the intersection of the code with its dual.
-/
namespace FJ.BinaryShadows

open Classical
noncomputable section

variable {n r B : Nat} {D : Code n} {col : Fin n → Word r}

def evalColumns (col : Fin n → Word r) (lam : Word r) : Word n :=
  fun i => dot lam (col i)

/-- A full-rank generator matrix, presented by its columns. -/
structure ColumnModel (D : Code n) (col : Fin n → Word r) : Prop where
  mem : ∀ lam, D (evalColumns col lam)
  onto : ∀ v, D v → ∃ lam, v = evalColumns col lam
  faithful : ∀ lam, (∀ i, dot lam (col i) = false) → lam = zero r

theorem column_model (hD : Linear D) : ∃ col : Fin n → Word (dim D), ColumnModel D col := by
  obtain ⟨col, hmem, hsurj, hinj⟩ := column_representation hD
  exact ⟨col, hmem, hsurj, hinj⟩

def columnWeights (col : Fin n → Word r) (u : Word r) : Int :=
  if u = zero r then 0 else (size fun i => col i = u : Nat)

@[simp] theorem columnWeights_zero (col : Fin n → Word r) :
    columnWeights col (zero r) = 0 := by simp [columnWeights]

theorem columnWeights_nonneg (col : Fin n → Word r) (u : Word r) :
    0 ≤ columnWeights col u := by unfold columnWeights; split <;> omega

theorem columnWeights_ne_zero (col : Fin n → Word r) (u : Word r) :
    columnWeights col u ≠ 0 ↔ u ≠ zero r ∧ ∃ i, col i = u := by
  by_cases hu : u = zero r
  · simp [hu]
  · simp only [columnWeights, hu, ↓reduceIte, ne_eq, not_false_eq_true,
      true_and, Int.natCast_eq_zero, ← Nat.pos_iff_ne_zero, size_pos]

/-- Count a property of the nonzero columns with multiplicity. -/
theorem sum_columnWeights (col : Fin n → Word r) (P : Code r) [DecidablePred P] :
    sumInt (fun u => if P u then columnWeights col u else 0) =
      (size (fun i => col i ≠ zero r ∧ P (col i)) : Int) := by
  let Q : Code r := fun u => u ≠ zero r ∧ P u
  let f (l : List (Fin n)) (u : Word r) : Int :=
    if Q u then (l.filter fun i => decide (col i = u)).length else 0
  have h (l : List (Fin n)) :
      sumInt (f l) = ((l.filter fun i => decide (Q (col i))).length : Int) := by
    induction l with
    | nil =>
      apply sumInt_of_eq_zero
      intro u; simp [f]
    | cons i l ih =>
      have he (u) : f (i :: l) u = (if u = col i then (if Q (col i) then 1 else 0) else 0) + f l u := by
        by_cases hu : u = col i
        · subst u; by_cases hq : Q (col i) <;> simp [f, hq, Int.add_comm]
        · simp [f, hu, Ne.symm hu]
      rw [sumInt_congr he, sumInt_add, sumInt_single, ih, List.filter_cons]
      by_cases hq : Q (col i) <;> simp [hq, Int.add_comm]
  have filter_eq (l : List (Fin n)) (p : Fin n → Prop) [DecidablePred p] :
      (l.filter fun i => decide (p i)) =
        l.filter (fun i => @decide (p i) (Classical.propDecidable _)) := by
    apply List.filter_congr
    intro i _
    exact Bool.eq_iff_iff.mpr (by simp)
  have he := h (List.finRange n)
  rw [filter_eq _ (fun i => Q (col i))] at he
  refine Eq.trans ?_ he
  apply sumInt_congr
  intro u
  by_cases hp : P u
  · by_cases hu : u = zero r
    · simp [f, Q, columnWeights, hu]
    · simp only [f, Q, columnWeights, hp, hu, ↓reduceIte, ne_eq, not_false_eq_true,
        and_self, size, indices]
  · simp [f, Q, hp]

theorem charSum_columns (col : Fin n → Word r) (lam : Word r) :
    charSum (columnWeights col) lam =
      (size (fun i => col i ≠ zero r) : Int) - 2 * weight (evalColumns col lam) := by
  have ht := sum_columnWeights col (fun _ => True)
  simp only [↓reduceIte, and_true] at ht
  let P := fun u => dot lam u = true
  have he (u) : columnWeights col u * bsign (dot lam u) =
      columnWeights col u + (-2) * (if P u then columnWeights col u else 0) := by
    unfold P
    cases dot lam u <;> simp [bsign] <;> omega
  have hw : size (fun i => col i ≠ zero r ∧ P (col i)) = weight (evalColumns col lam) := by
    apply size_eq
    intro i
    by_cases h : col i = zero r <;> simp [P, evalColumns, h]
  unfold charSum
  rw [sumInt_congr he, sumInt_add, sumInt_mul, sum_columnWeights col P, ht, hw]
  omega

theorem gramPair_columns (col : Fin n → Word r) (x y : Word r) :
    gramPair (columnWeights col) x y = dot (evalColumns col x) (evalColumns col y) := by
  let P := fun u => (dot x u && dot y u) = true
  have he : size (fun i => col i ≠ zero r ∧ P (col i)) =
      size (fun i => evalColumns col x i = true ∧ evalColumns col y i = true) := by
    apply size_eq
    intro i
    by_cases h : col i = zero r <;> simp [P, evalColumns, h]
  apply Bool.eq_iff_iff.mpr
  rw [gramPair, decide_eq_true_eq]
  have hs := sum_columnWeights col P
  rw [he] at hs
  rw [hs, dot, decide_eq_true_eq]
  omega

namespace ColumnModel

theorem injective (h : ColumnModel D col) {x y : Word r}
    (he : evalColumns col x = evalColumns col y) : x = y := by
  have hzero := h.faithful (x ⊞ y) (by
    intro i
    have := congrFun he i
    change dot x (col i) = dot y (col i) at this
    simp [dot_add, this])
  have := congrArg (· ⊞ y) hzero
  simpa [plus_assoc] using this

theorem active_iff (h : ColumnModel D col) (i : Fin n) : active D i ↔ col i ≠ zero r := by
  constructor
  · rintro ⟨v, hv, hvi⟩ hi
    obtain ⟨lam, rfl⟩ := h.onto v hv
    simp [evalColumns, hi] at hvi
  · intro hn
    obtain ⟨j, hj⟩ := exists_true_of_ne_zero hn
    exact ⟨_, h.mem (unit j), by simp [evalColumns, dot_unit, hj]⟩

theorem support_iff (h : ColumnModel D col) (u : Word r) :
    columnWeights col u ≠ 0 ↔ ∃ i, active D i ∧ col i = u := by
  rw [columnWeights_ne_zero]
  constructor
  · rintro ⟨hu, i, rfl⟩
    exact ⟨i, (h.active_iff i).mpr hu, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨(h.active_iff i).mp hi, i, rfl⟩

theorem spans (h : ColumnModel D col) (u : Word r) :
    True ↔ span (fun z => columnWeights col z ≠ 0) u := by
  apply Iff.symm; apply iff_true_intro
  apply (perp_perp (linear_span _) u).mp
  intro x hx
  have he := h.faithful x (by
    intro i
    by_cases hi : col i = zero r
    · simp [hi]
    · exact hx _ (.mem ((columnWeights_ne_zero _ _).mpr ⟨hi, i, rfl⟩)))
  rw [he, dot_zero_right]

theorem card_image (h : ColumnModel D col) {P : Code r} {Q : Code n}
    (he : ∀ x, P x ↔ Q (evalColumns col x)) (hQ : ∀ y, Q y → D y) :
    card P = card Q := by
  let inv (y : Word n) := if hy : D y then Classical.choose (h.onto y hy) else zero r
  have hright (y : Word n) (hy : D y) : y = evalColumns col (inv y) := by
    unfold inv
    rw [dif_pos hy]
    exact Classical.choose_spec (h.onto y hy)
  exact card_biject (evalColumns col) inv (fun x hx => (he x).mp hx)
    (fun y hy => (he _).mpr ((hright y (hQ y hy)) ▸ hy))
    (fun x _ => h.injective (hright _ (h.mem x)).symm)
    (fun y hy => (hright y (hQ y hy)).symm)

theorem dimension (h : ColumnModel D col) (hD : Linear D) : dim D = r := by
  apply dim_unique hD
  rw [← h.card_image (P := fun _ => True) (fun x => (iff_true_intro (h.mem x)).symm)
    (fun _ => id), card_all]

theorem gram (h : ColumnModel D col) (hD : Linear D) :
    gramRank (columnWeights col) = dim D - dim (interSub D (perp D)) := by
  have hrad (x) : gramRad (columnWeights col) x ↔ interSub D (perp D) (evalColumns col x) := by
    constructor
    · intro hx
      refine ⟨h.mem x, ?_⟩
      intro v hv
      obtain ⟨y, rfl⟩ := h.onto v hv
      rw [← gramPair_columns]
      exact hx y
    · intro hx y
      rw [gramPair_columns]
      exact hx.2 _ (h.mem y)
  have he : dim (gramRad (columnWeights col)) = dim (interSub D (perp D)) := by
    apply dim_unique (gramRad_linear _)
    rw [h.card_image hrad (fun _ hx => hx.1), card_eq_pow_dim (hD.interSub (Linear.perp _))]
  rw [gramRank, he, h.dimension hD]

theorem total (h : ColumnModel D col) :
    sumInt (columnWeights col) = (size (active D) : Int) := by
  have ht := sum_columnWeights col (fun _ => True)
  simp only [↓reduceIte, and_true] at ht
  rwa [size_eq h.active_iff]

theorem support_le (h : ColumnModel D col) :
    card (fun u => columnWeights col u ≠ 0) ≤ size (active D) ∧
    (card (fun u => columnWeights col u ≠ 0) = size (active D) →
      ∀ u, columnWeights col u ≠ 0 → columnWeights col u = 1) := by
  let A := fun u => columnWeights col u ≠ 0
  have hm := sumInt_mono (f := fun u => if A u then 1 else 0) (g := columnWeights col)
    (fun u => by have := columnWeights_nonneg col u; unfold A; split <;> omega)
  have hsum : sumInt (fun u => if A u then 1 else 0) = (card A : Int) := by
    rw [← sumInt_indicator]
    exact sumInt_congr fun u => by by_cases hu : A u <;> simp [hu]
  rw [h.total, hsum] at hm
  refine ⟨by change card A ≤ _; omega, ?_⟩
  intro he u hu
  have := hm.2 (congrArg Int.ofNat he) u
  exact this.symm.trans (if_pos hu)

theorem distinct (h : ColumnModel D col)
    (hc : card (fun u => columnWeights col u ≠ 0) = size (active D)) :
    ∀ i j, active D i → col i = col j → i = j := by
  intro i j hi hij
  have h1 := h.support_le.2 hc _ ((h.support_iff _).mpr ⟨i, hi, rfl⟩)
  have hz := (h.active_iff i).mp hi
  rw [columnWeights, if_neg hz] at h1
  apply Classical.byContradiction
  intro hn
  have h2 : size (fun k => k = i) + size (fun k => k = j) ≤ size (fun k => col k = col i) :=
    size_disjoint (by rintro _ rfl; rfl) (by rintro _ rfl; exact hij.symm) (by grind)
  rw [size_single, size_single] at h2
  omega

theorem spectrum (h : ColumnModel D col) (hmax : ∀ v, D v → weight v ≤ B) :
    size (active D) ≤ 2 * B ∧
    ∀ lam, -((2 * B - size (active D) : Nat) : Int) ≤ charSum (columnWeights col) lam := by
  have hs (lam) : (size (active D) : Int) - 2 * B ≤ charSum (columnWeights col) lam := by
    rw [charSum_columns, size_eq h.active_iff]
    have := hmax _ (h.mem lam)
    omega
  obtain ⟨lam, hl⟩ := charSum_nonpos (columnWeights_zero col)
  have := hs lam
  exact ⟨by omega, fun x => by have := hs x; omega⟩

end ColumnModel

end
end FJ.BinaryShadows
