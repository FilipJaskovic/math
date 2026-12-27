import FJ.Combinatorics.PartialHadamards.PathsChoices
import FJ.Combinatorics.PartialHadamards.RecoveryBasic
import FJ.Combinatorics.PartialHadamards.CodeRowsBasic

/-!
# Width 28: sign families and endpoint gains

A family of orthogonal signs perpendicular to the retained lines can be
adjoined by a single extension. Conversely the signs at a projective point
all belong to the same neighbor, even before checking mutual orthogonality.
-/
namespace FJ.Combinatorics.PartialHadamards.Local

open FJ.Lattices.LongShadows ModCode

abbrev Row := IntVec 28
abbrev Code := ModCode 7 28

theorem prime : Prime 7 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have := Nat.le_of_dvd (by decide : 0 < 7) hd
  have := Nat.pos_of_dvd_of_pos hd (by decide)
  rcases show d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 by omega with
    h | h | h | h | h | h | h <;> subst d <;> omega

variable {C E F : Code} {xs : List Row} {x y : Row}

theorem norm_ne_zero (hx : IsSign x) : dotI x x ≠ 0 := by
  rw [hx.dot_self]
  decide

theorem normalized (h : x 0 = 1) : Normalized x := by
  intro i hi
  rw [show i = 0 from Fin.ext hi]
  exact h

theorem balanced (hC : C.IsCode) (ho : ∀ y ∈ rows C, dotI x y = 0) : sumFinInt x = 0 :=
  (dotI_ones_right _).symm.trans (ho _ hC.ones_mem_rows)

theorem outside (hC : C.IsCode) (hx : IsSign x) (ho : ∀ y ∈ rows C, dotI x y = 0) :
    x ∉ C := by
  intro hm
  have hr : IsRow C x := ⟨hm, hx, Or.inl (balanced hC ho)⟩
  rcases hr.mem_rows_or_neg with h | h
  · exact norm_ne_zero hx (ho x h)
  · have := ho _ h
    rw [dotI_neg_right, hx.dot_self] at this
    omega

/-- A list of normalized new rows accounts for at least its length of gain. -/
theorem gain_of_new (hret : rows C ⊆ rows F) (hn : xs.Nodup)
    (hnew : ∀ x ∈ xs, x ∈ rows F ∧ x ∉ rows C) :
    C.t + xs.length ≤ F.t := by
  have hn' : (rows C ++ xs).Nodup := by
    refine List.nodup_append.mpr ⟨rows_nodup _, hn, ?_⟩
    rintro x hx y hy rfl
    exact (hnew _ hy).2 hx
  have hs : rows C ++ xs ⊆ rows F := by
    intro x hx
    rcases List.mem_append.mp hx with hm | hm
    · exact hret hm
    · exact (hnew _ hm).1
  simpa only [List.length_append, t] using hn'.length_le_of_subset hs

/-- Adjoining the span retains all old lines. No initial orientation of
the new signs is required. -/
theorem extend_signs (hC : C.IsCode) (hxs : IsPartialHadamard xs)
    (ho : ∀ x ∈ xs, ∀ y ∈ rows C, dotI x y = 0) :
    ∃ F : Code, F.IsCode ∧ rows C ⊆ rows F ∧ C.index F = (rowSpan 7 xs).index C ∧
      C.t + xs.length ≤ F.t := by
  let D := rowSpan 7 xs
  let F := C.extend D
  have holds {y : Row} (hy : y ∈ rows C) : y ∈ F := by
    have hperp : y ∈ D.perp := by
      refine mem_perp_span.mpr ?_
      intro x hx
      rw [dotI_comm, ho x hx y hy]
      exact Int.dvd_zero _
    exact D.le_add_right (C.inter D.perp) ⟨mem_of_mem_rows hy, hperp⟩
  have hF : F.IsCode :=
    ⟨C.extend_selfDual (by decide) hC.selfDual (hxs.rowSpan_isIsotropic rfl),
      holds hC.ones_mem_rows⟩
  have hret : rows C ⊆ rows F := fun _ hy => mem_rows_of_mem hy (holds hy)
  refine ⟨F, hF, hret, (index_symm (by decide) hC.selfDual hF.selfDual).trans
    (C.index_extend_left _ (by decide)), ?_⟩
  have hr (x : Row) (hx : x ∈ xs) : IsRow F x :=
    ⟨C.le_extend D (mem_rowSpan 7 hx), hxs.sign _ hx, Or.inl (balanced hC (ho x hx))⟩
  have hn : (xs.map orient).Nodup := by
    apply List.pairwise_map.mpr
    refine hxs.orth.imp_of_mem ?_
    intro x y hx _ hxy he
    have hz := orient_orth hxy
    rw [← he] at hz
    exact norm_ne_zero (mem_rows.mp (hr x hx).orient_mem).1.2.1 hz
  have hnew (y : Row) (hy : y ∈ xs.map orient) : y ∈ rows F ∧ y ∉ rows C := by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    refine ⟨(hr x hx).orient_mem, ?_⟩
    intro hm
    have hz := orient_orth (ho x hx _ hm)
    rw [(mem_rows.mp hm).2.orient_eq] at hz
    exact norm_ne_zero (mem_rows.mp hm).1.2.1 hz
  simpa only [List.length_map] using gain_of_new hret hn hnew

theorem bound (h : LocalProfile C 3 gain28) {j : Nat} (hj : j ≤ 3)
    {xs : List Row} (hxs : IsPartialHadamard xs)
    (ho : ∀ x ∈ xs, ∀ y ∈ rows C, dotI x y = 0)
    (hi : (rowSpan 7 xs).index C ≤ 7^j) : xs.length ≤ gain28 j := by
  obtain ⟨F, hF, hret, he, hg⟩ := extend_signs h.code hxs ho
  have := h.upper F hF hret j hj (he.symm ▸ hi)
  omega

/-- A nonzero point modulo the current code. -/
def point (C : Code) (x : Row) : Code := C.add (line 7 x)

theorem step (hC : C.IsCode) (hx : IsSign x) (ho : ∀ y ∈ rows C, dotI x y = 0) :
    PositiveMove C (C.adjoin x) := by
  have hp : Prime (C.order x) := by rw [order_prime_modulus prime (outside hC hx ho)]; exact prime
  exact positiveMove_adjoin rfl (by decide) rfl hC hx (balanced hC ho) hp
    (fun y hy => (dotI_comm _ _).trans (ho y hy))

/-- The projective comparison is equivalent to membership for a new sign. -/
theorem in_batch (hC : C.IsCode) (hx : IsSign x) (hy : IsSign y) (hne : y ∉ C) :
    y ∈ C.adjoin x ↔ y ∈ point C x :=
  (mem_adjoin_prime_modulus rfl prime rfl hC hx hy hne).trans mem_add_line.symm

theorem multiplicity (h : LocalProfile C 3 gain28) {xs : List Row} (hxs : xs.Nodup)
    (hs : ∀ x ∈ xs, IsSign x) (hp : ∀ x ∈ xs, x 0 = 1)
    (ho : ∀ x ∈ xs, ∀ y ∈ rows C, dotI x y = 0)
    {t : Row} (_ht : t ∉ C) (hm : ∀ x ∈ xs, x ∈ C.add (line 7 t)) :
    xs.length ≤ 3 := by
  by_cases hz : xs.length = 0
  · omega
  obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos (Nat.pos_of_ne_zero hz)
  have ex := outside h.code (hs _ hx) (ho x hx)
  have hmove := step h.code (hs _ hx) (ho x hx)
  have hpt : point C x = point C t := add_line_eq_prime_modulus prime ex (hm x hx)
  have hnew (y : Row) (hy : y ∈ xs) : y ∈ rows (C.adjoin x) ∧ y ∉ rows C := by
    have ey := outside h.code (hs _ hy) (ho y hy)
    have hmem := (in_batch h.code (hs _ hx) (hs _ hy) ey).mpr (hpt.symm ▸ hm y hy)
    exact ⟨mem_rows.mpr ⟨⟨hmem, hs _ hy, Or.inl (balanced h.code (ho y hy))⟩,
      normalized (hp y hy)⟩, fun h => ey (mem_of_mem_rows h)⟩
  have hgain := gain_of_new hmove.retains hxs hnew
  have hi := (Path.single hmove).positive_index_prime prime h.code
  have hu := h.upper _ hmove.target hmove.retains 1 (by decide) (Nat.le_of_eq hi)
  change (C.adjoin x).t ≤ C.t + 3 at hu
  omega

end FJ.Combinatorics.PartialHadamards.Local
