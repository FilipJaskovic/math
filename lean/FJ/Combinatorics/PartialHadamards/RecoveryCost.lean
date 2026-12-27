import FJ.Combinatorics.PartialHadamards.RecoveryProfile
import FJ.Combinatorics.PartialHadamards.OuterRows
import FJ.Combinatorics.PartialHadamards.SeparationBasic
import FJ.Combinatorics.PartialHadamards.PathsChoices

/-!
# The cost of the observed local signs

Given an arbitrary endpoint F, recover a local code at each position by
adjoining all balanced signs whose images lie in F. The product of these
codes lies in the sum of F and the starting product. This yields index
divisibility without any coprimality assumption on the outer multiplier.
The argument works even if some new signs at F are nonlocal.
-/

namespace FJ.Combinatorics.PartialHadamards

open FJ.Lattices.LongShadows

variable {p q u N : Nat}

theorem IsRow.of_retains {n : Nat} {C E : ModCode p n} {x : IntVec n}
    (hx : IsRow C x) (h : rows C ⊆ rows E) : IsRow E x := by
  refine ⟨?_, hx.2⟩
  rcases hx.mem_rows_or_neg with h' | h'
  · exact ModCode.mem_of_mem_rows (h h')
  · have hh := E.neg_mem (ModCode.mem_of_mem_rows (h h'))
    rwa [show negInt (negInt x) = x by funext i; simp [negInt]] at hh

namespace OuterDesign

variable (D : OuterDesign q u N) (δ : IntVec (N*q))

/-- The all-ones vector and the local signs seen at position i. -/
def Observed (F : ModCode (p*(q*u)) (N*q)) (i : Fin N) (f : IntVec (q+1)) : Prop :=
  f = ones _ ∨ (IsSign f ∧ sumFinInt f = 0 ∧ D.embed δ i f ∈ F)

def observedSpan (F : ModCode (p*(q*u)) (N*q)) (i : Fin N) : ModCode p (q+1) :=
  ModCode.span p (D.Observed δ F i)

def recovered (B : Fin N → ModCode p (q+1)) (F : ModCode (p*(q*u)) (N*q)) (i : Fin N) :
    ModCode p (q+1) :=
  (B i).extend (D.observedSpan δ F i)

/-- The preimage of the additional local classes modulo B. A sum-zero
representative is required only for the part taken from F. -/
private def classes (B : Fin N → ModCode p (q+1)) (F : ModCode (p*(q*u)) (N*q))
    (i : Fin N) : ModCode p (q+1) where
  carrier x := ∃ y, sumFinInt y = 0 ∧ D.embed δ i y ∈ F ∧ subInt x y ∈ B i
  subgroup := {
    zero_mem := by
      refine ⟨zeroInt _, sumFinInt_zero _ (fun _ => rfl), ?_, ?_⟩
      · rw [D.embed_zero]; exact F.zero_mem
      · exact (B i).sub_mem (B i).zero_mem (B i).zero_mem
    add_mem := by
      rintro x z ⟨y, hy, hf, hb⟩ ⟨w, hw, hg, hc⟩
      refine ⟨addInt y w, ?_, ?_, ?_⟩
      · unfold addInt; rw [sumFinInt_add, hy, hw]; rfl
      · rw [D.embed_add]; exact F.add_mem hf hg
      · rw [show subInt (addInt x z) (addInt y w) = addInt (subInt x y) (subInt z w) by
          funext j; simp only [subInt, addInt]; omega]
        exact (B i).add_mem hb hc
    neg_mem := by
      rintro x ⟨y, hy, hf, hb⟩
      refine ⟨negInt y, ?_, ?_, ?_⟩
      · unfold negInt; rw [sumFinInt_neg, hy]; rfl
      · rw [D.embed_neg]; exact F.neg_mem hf
      · rw [show subInt (negInt x) (negInt y) = negInt (subInt x y) by
          funext j; simp only [subInt, negInt]; omega]
        exact (B i).neg_mem hb }
  multiple_mem x := ⟨zeroInt _, sumFinInt_zero _ (fun _ => rfl),
    by rw [D.embed_zero]; exact F.zero_mem, (B i).sub_mem ((B i).multiple_mem x) (B i).zero_mem⟩

variable {D δ} {B C : Fin N → ModCode p (q+1)} {F : ModCode (p*(q*u)) (N*q)}

theorem mem_recovered {i : Fin N} {f : IntVec (q+1)} (hf : D.Observed δ F i f) :
    f ∈ D.recovered δ B F i :=
  (B i).le_extend _ (ModCode.mem_span _ hf)

theorem local_in_recovered {x : IntVec (N*q)} (hx : D.Local δ B x) (hm : x ∈ F)
    (hB : D.Valid δ B) : x ∈ D.code δ (D.recovered δ B F) := by
  obtain ⟨i, f, hs, ho, rfl⟩ := hx
  have hz : sumFinInt f = 0 := (dotI_ones_right f).symm.trans
    (ho _ (mem_rows.mp (hB.localCode i).ones_mem_rows).1)
  exact D.embed_mem_code δ (B := D.recovered δ B F) (i := i)
    ⟨mem_recovered (Or.inr ⟨hs, hz, hm⟩), hz, hs.constParity⟩

namespace Valid

variable (hB : D.Valid δ B)

include hB

theorem observed_isotropic (hF : F.IsCode) (i : Fin N) :
    (D.observedSpan δ F i).IsIsotropic := by
  apply ModCode.span_isIsotropic
  rintro f g (rfl | ⟨_, hf, hf'⟩) (rfl | ⟨_, hg, hg'⟩)
  · rw [dotI_ones_right, sum_ones, hB.sizes.width, Int.natCast_mul]
    exact Int.dvd_mul_left _ _
  · rw [dotI_ones_left, hg]; exact Int.dvd_zero _
  · rw [dotI_ones_right, hf]; exact Int.dvd_zero _
  · have h := hF.orth hf' hg'
    rw [D.dot_embed_self hB.sign i hf hg, Int.natCast_mul p (q*u), Int.mul_comm (p : Int)] at h
    exact Int.dvd_of_mul_dvd_mul_left (by have := hB.sizes.b_pos; omega) h

theorem recovered_code (hF : F.IsCode) (i : Fin N) :
    (D.recovered δ B F i).IsCode :=
  ModCode.extend_isCode (by have := hB.sizes.p_ge; omega) (hB.localCode i).selfDual
    (hB.observed_isotropic hF i) (ModCode.mem_span _ (Or.inl rfl))

theorem recovered_index (hF : F.IsCode) (i : Fin N) :
    (B i).index (D.recovered δ B F i) = (D.observedSpan δ F i).index (B i) :=
  ModCode.index_extend (by have := hB.sizes.p_ge; omega) (hB.localCode i).selfDual
    (hB.observed_isotropic hF i)

private theorem recovered_classes (F : ModCode (p*(q*u)) (N*q)) (i : Fin N) :
    D.recovered δ B F i ≤ D.classes δ B F i := by
  have h : B i ≤ D.classes δ B F i := by
    intro x hx
    exact ⟨zeroInt _, sumFinInt_zero _ (fun _ => rfl),
      by rw [D.embed_zero]; exact F.zero_mem, (B i).sub_mem hx (B i).zero_mem⟩
  unfold recovered ModCode.extend observedSpan
  apply ModCode.add_le
  · apply ModCode.span_le
    rintro x (rfl | ⟨_, hx, hf⟩)
    · exact h (hB.localCode i).ones_mem
    · exact ⟨x, hx, hf, by
        rw [show subInt x x = zeroInt _ by funext j; simp [subInt, zeroInt]]
        exact (B i).zero_mem⟩
  · exact fun hz => h hz.1

/-- Adding the recovered product to the base uses only classes coming from F. -/
theorem recovered_le (F : ModCode (p*(q*u)) (N*q)) :
    D.code δ (D.recovered δ B F) ≤ (D.code δ B).add F := by
  apply D.code_le
  intro i x hx
  obtain ⟨y, hy, hf, hb⟩ := hB.recovered_classes F i hx.1
  have hz : sumFinInt (subInt x y) = 0 := by
    unfold subInt; rw [sumFinInt_sub, hx.2.1, hy, Int.sub_self]
  refine ⟨_, (hB.embed_mem_code_iff _ hz).mpr hb, _, hf, ?_⟩
  rw [D.embed_sub]
  funext j; simp only [subInt, addInt]; omega

theorem recovered_dvd (F : ModCode (p*(q*u)) (N*q)) :
    (D.code δ (D.recovered δ B F)).index (D.code δ B) ∣ F.index (D.code δ B) := by
  have hm : 0 < p*(q*u) := by have := hB.sizes.m_ge; omega
  have hd := ModCode.index_dvd_of_le_left hm (hB.recovered_le F) (D.code δ B)
  rwa [ModCode.add_comm, ModCode.index_add _ _ hm] at hd

/-- A balanced local sign is counted at a position exactly when its image
is counted in the product. This statement does not require separation. -/
theorem balanced_row_iff (i : Fin N) {f : IntVec (q+1)}
    (hs : IsSign f) (hz : sumFinInt f = 0) :
    IsRow (D.code δ B) (D.embed δ i f) ↔ IsRow (B i) f := by
  constructor
  · intro hx
    exact ⟨(hB.embed_mem_code_iff _ hz).mp hx.1, hs, Or.inl hz⟩
  · exact fun hf => hB.row_embed i ⟨hf.1, hz, hs.constParity⟩ hs

/-- Recovering from B preserves the rows of every product retained by F,
not just the rows present at the start. -/
theorem recovered_retains (hC : D.Valid δ C) (hF : F.IsCode)
    (hr : rows (D.code δ C) ⊆ rows F) (i : Fin N) :
    rows (C i) ⊆ rows (D.recovered δ B F i) := by
  intro f hf
  apply ModCode.mem_rows_of_mem hf
  have hs := (mem_rows.mp hf).1
  rcases hs.2.2 with hz | rfl | rfl
  · have he := (hC.balanced_row_iff i hs.2.1 hz).mpr hs
    exact mem_recovered (Or.inr ⟨hs.2.1, hz, (he.of_retains hr).1⟩)
  · exact (hB.recovered_code hF i).ones_mem
  · exact (D.recovered δ B F i).neg_mem (hB.recovered_code hF i).ones_mem

theorem recovered_valid (hF : F.IsCode) (hr : rows (D.code δ B) ⊆ rows F) :
    D.Valid δ (D.recovered δ B F) :=
  hB.of_retains (hB.recovered_code hF) (hB.recovered_retains hB hF hr)

theorem recovered_index_dvd (hF : F.IsCode) (hr : rows (D.code δ B) ⊆ rows F) :
    (D.code δ B).index (D.code δ (D.recovered δ B F)) ∣ (D.code δ B).index F := by
  have hm : 0 < p*(q*u) := by have := hB.sizes.m_ge; omega
  rw [ModCode.index_symm hm hB.isCode.selfDual (hB.recovered_valid hF hr).isCode.selfDual,
    ModCode.index_symm hm hB.isCode.selfDual hF.selfDual]
  exact hB.recovered_dvd F

/-- Retention of the images of one summand forces retention in that summand. -/
theorem local_retains (hC : D.Valid δ C) (hr : rows (D.code δ B) ⊆ rows (D.code δ C))
    (i : Fin N) : rows (B i) ⊆ rows (C i) := by
  intro f hf
  apply ModCode.mem_rows_of_mem hf
  have hs := (mem_rows.mp hf).1
  rcases hs.2.2 with hz | rfl | rfl
  · have he := (hB.balanced_row_iff i hs.2.1 hz).mpr hs
    exact ((hC.balanced_row_iff i hs.2.1 hz).mp (he.of_retains hr)).1
  · exact (hC.localCode i).ones_mem
  · exact (C i).neg_mem (hC.localCode i).ones_mem

theorem orth_of_new (hF : F.IsCode) (hr : rows (D.code δ B) ⊆ rows F)
    {x : IntVec (N*q)} (hx : x ∈ rows F) (hn : x ∉ rows (D.code δ B)) :
    ∀ y, IsRow (D.code δ B) y → dotI x y = 0 := by
  have h := hB.sizes
  have ho : ∀ y ∈ rows (D.code δ B), dotI x y = 0 :=
    fun _ hy => hF.rows_orth h.global_width h.m_ge h.m_odd hx (hr hy)
      (fun he => hn (he.symm ▸ hy))
  intro y hy
  rcases hy.mem_rows_or_neg with hp | hp
  · exact ho _ hp
  · have hh := ho _ hp
    rw [dotI_neg_right] at hh
    omega

theorem new_local (hsep : D.Separates δ B) (hF : F.IsCode)
    (hr : rows (D.code δ B) ⊆ rows F) :
    ∀ x, x ∈ rows F → x ∉ rows (D.code δ B) → D.Local δ B x :=
  fun x hx hn => hsep x (mem_rows.mp hx).1.2.1 (hB.orth_of_new hF hr hx hn)

theorem retains_of_local (hr : ∀ i, rows (B i) ⊆ rows (C i)) :
    rows (D.code δ B) ⊆ rows (D.code δ C) := by
  intro x hx
  obtain ⟨i, f, hf, hs, rfl⟩ := hB.row_iff.mp (mem_rows.mp hx).1
  exact ModCode.mem_rows_of_mem hx
    (D.embed_mem_code δ (B := C) (i := i) (K_of_retains (hr i) hf hs))

theorem recovered_rows (hF : F.IsCode) (hr : rows (D.code δ B) ⊆ rows F)
    (hl : ∀ x, x ∈ rows F → x ∉ rows (D.code δ B) → D.Local δ B x) :
    rows F ⊆ rows (D.code δ (D.recovered δ B F)) := by
  intro x hx
  by_cases he : x ∈ rows (D.code δ B)
  · exact hB.retains_of_local (hB.recovered_retains hB hF hr) he
  · exact ModCode.mem_rows_of_mem hx
      (local_in_recovered (hl x hx he) (ModCode.mem_of_mem_rows hx) hB)

/-- Every retained endpoint whose gains are local is dominated by a
product endpoint with index dividing the original index. -/
theorem dominate (hF : F.IsCode) (hr : rows (D.code δ B) ⊆ rows F)
    (hl : ∀ x, x ∈ rows F → x ∉ rows (D.code δ B) → D.Local δ B x) :
    ∃ A, D.Valid δ A ∧ (∀ i, rows (B i) ⊆ rows (A i)) ∧
      rows F ⊆ rows (D.code δ A) ∧ D.code δ A ≤ (D.code δ B).add F ∧
      (D.code δ B).index (D.code δ A) ∣ (D.code δ B).index F :=
  ⟨_, hB.recovered_valid hF hr, hB.recovered_retains hB hF hr, hB.recovered_rows hF hr hl,
    hB.recovered_le _, hB.recovered_index_dvd hF hr⟩

/-- Recover any local code by testing balanced vectors. The correction at
one coordinate is a multiple of the modulus in every local code. -/
theorem eq_of_code_eq (hC : D.Valid δ C) (he : D.code δ B = D.code δ C) : B = C := by
  funext i
  apply ModCode.ext
  intro x
  by_cases h : (p : Int) ∣ sumFinInt x
  · let t := smulInt (sumFinInt x) (unitInt (0 : Fin (q+1)))
    have hz : sumFinInt (subInt x t) = 0 := by
      unfold subInt t smulInt
      rw [sumFinInt_sub, sumFinInt_mul_left, sum_unit, Int.mul_one, Int.sub_self]
    have hm : ∀ A : ModCode p (q+1), t ∈ A := by
      intro A
      obtain ⟨k, hk⟩ := h
      unfold t
      rw [hk, show smulInt ((p : Int)*k) (unitInt (0 : Fin (q+1))) =
        smulInt p (smulInt k (unitInt 0)) by funext j; simp only [smulInt, Int.mul_assoc]]
      exact A.multiple_mem _
    have ht : ∀ A : ModCode p (q+1), x ∈ A ↔ subInt x t ∈ A := by
      intro A
      refine ⟨fun hx => A.sub_mem hx (hm A), fun hx => ?_⟩
      have hh := A.add_mem hx (hm A)
      rwa [show addInt (subInt x t) t = x by funext j; simp only [subInt, addInt]; omega] at hh
    rw [ht (B i), ht (C i), ← hB.embed_mem_code_iff _ hz, ← hC.embed_mem_code_iff _ hz, he]
  · exact ⟨fun hx => False.elim (h ((hB.localCode i).sum_dvd hx)),
      fun hx => False.elim (h ((hC.localCode i).sum_dvd hx))⟩

/-- The order of any balanced local vector is unchanged by the lift. -/
theorem embed_order (i : Fin N) {f : IntVec (q+1)} (hz : sumFinInt f = 0) :
    (D.code δ B).order (D.embed δ i f) = (B i).order f := by
  have hp : 0 < p := by have := hB.sizes.p_ge; omega
  have hm : 0 < p*(q*u) := Nat.mul_pos hp hB.sizes.b_pos
  apply ((D.code δ B).order_spec hm _).unique
  refine ⟨(B i).order_pos hp f, fun a => ?_⟩
  have ha : sumFinInt (smulInt a f) = 0 := by
    unfold smulInt; rw [sumFinInt_mul_left, hz, Int.mul_zero]
  change smulInt a (D.embed δ i f) ∈ D.code δ B ↔ _
  rw [← D.embed_smul, hB.embed_mem_code_iff i ha]
  exact ((B i).order_spec hp f).iff a

/-- If the sign remains perpendicular after adding rows, the same local
representative is perpendicular to the corresponding enlarged row set. -/
theorem local_of_embed (i : Fin N) {f : IntVec (q+1)} (hs : IsSign f)
    (hz : sumFinInt f = 0)
    (ho : ∀ y, IsRow (D.code δ B) y → dotI (D.embed δ i f) y = 0) :
    D.Local δ B (D.embed δ i f) := by
  refine ⟨i, f, hs, fun y hy => ?_, rfl⟩
  rcases hy.2.2 with hb | rfl | rfl
  · have hh := ho _ ((hB.balanced_row_iff i hy.2.1 hb).mpr hy)
    rw [D.dot_embed_self hB.sign _ hz hb] at hh
    exact (Int.mul_eq_zero.mp hh).resolve_left (by have := hB.sizes.b_pos; omega)
  · exact (dotI_ones_right _).trans hz
  · rw [dotI_neg_right, dotI_ones_right, hz]; rfl

theorem separation_mono (hC : D.Valid δ C) (hs : D.Separates δ B)
    (hr : ∀ i, rows (B i) ⊆ rows (C i)) : D.Separates δ C := by
  intro x hx ho
  have hsub := hB.retains_of_local hr
  obtain ⟨i, f, hf, hp, rfl⟩ :=
    hs _ hx (fun y hy => ho y (hy.of_retains hsub))
  have hz : sumFinInt f = 0 :=
    (dotI_ones_right _).symm.trans (hp _ (mem_rows.mp (hB.localCode i).ones_mem_rows).1)
  exact hC.local_of_embed i hf hz ho

end Valid
end OuterDesign
end FJ.Combinatorics.PartialHadamards
