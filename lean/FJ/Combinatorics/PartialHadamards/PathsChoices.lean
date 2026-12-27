import FJ.Combinatorics.PartialHadamards.Code
import FJ.Combinatorics.PartialHadamards.PathsOrthogonality
import FJ.Combinatorics.PartialHadamards.PathsPositive
import FJ.Combinatorics.PartialHadamards.SignsRows

/-!
# Choices of a new sign

For odd m, prime-index changes are grouped by the cyclic subgroups of prime
order modulo the old code. Retention selects precisely the groups perpendicular
to every counted line. At prime modulus this recovers the projective-point rule.
-/

namespace FJ.Combinatorics.PartialHadamards.ModCode

open FJ.Lattices.LongShadows

variable {m n : Nat} {C E F : ModCode m n} {x y : IntVec n}

theorem extend_isCode (hm : 0 < m) (hE : E.IsSelfDual)
    (hc : C.IsIsotropic) (hone : ones n ∈ C) : (E.extend C).IsCode :=
  ⟨E.extend_selfDual hm hE hc, E.le_extend _ hone⟩

theorem adjoin_isCode (hm : 0 < m) (hE : E.IsCode) (hx : (m : Int) ∣ dotI x x)
    (hs : (m : Int) ∣ sumFinInt x) : (E.adjoin x).IsCode :=
  ⟨E.extend_selfDual hm hE.selfDual (line_isIsotropic hx),
   (mem_adjoin_of_mem hx hE.ones_mem).mpr (by rwa [dotI_ones_left])⟩

theorem sign_isotropic (hn : n = 4*m) (hx : IsSign x) : (m : Int) ∣ dotI x x := by
  rw [hx.dot_self, hn, Int.natCast_mul]
  exact Int.dvd_mul_left _ _

theorem adjoin_sign_isCode (hn : n = 4*m) (hm : 0 < m) (hE : E.IsCode)
    (hx : IsSign x) (hb : sumFinInt x = 0) : (E.adjoin x).IsCode :=
  adjoin_isCode hm hE (sign_isotropic hn hx) (by rw [hb]; exact Int.dvd_zero _)

/-- The direct change by a balanced sign is a neighbor precisely at prime order. -/
theorem neighbor_adjoin_iff (hn : n = 4*m) (hm : 0 < m) (hE : E.IsCode)
    (hx : IsSign x) (hb : sumFinInt x = 0) :
    Neighbor E (E.adjoin x) ↔ Prime (E.order x) := by
  rw [← index_adjoin hm hE.selfDual (sign_isotropic hn hx)]
  exact ⟨fun h => h.prime,
    fun hp => ⟨hE, adjoin_sign_isCode hn hm hE hx hb, hp⟩⟩

theorem new_sign_orth (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1)
    (hF : F.IsCode) (hx : IsSign x) (hb : sumFinInt x = 0) (hxF : x ∈ F)
    (hne : x ∉ E) (hy : y ∈ rows E) (hyF : y ∈ rows F) : dotI y x = 0 := by
  have hr : IsRow F x := ⟨hxF, hx, Or.inl hb⟩
  rcases hr.mem_rows_or_neg with hp | hp
  · exact hF.rows_orth hn hm hodd hyF hp (fun he => hne (he ▸ mem_of_mem_rows hy))
  · have hneg : negInt x ∉ E := by
      intro hx'
      have h := E.neg_mem hx'
      rw [show negInt (negInt x) = x by funext i; simp [negInt]] at h
      exact hne h
    have ho := hF.rows_orth hn hm hodd hyF hp
      (fun he => hneg (he ▸ mem_of_mem_rows hy))
    rw [dotI_neg_right] at ho
    omega

/-- This tests a single old line for retention at any order of the new class. -/
theorem retained_by_adjoin_iff (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1)
    (hE : E.IsCode) (hx : IsSign x) (hb : sumFinInt x = 0) (hne : x ∉ E)
    (hy : y ∈ rows E) : y ∈ rows (E.adjoin x) ↔ dotI y x = 0 := by
  constructor
  · exact new_sign_orth hn hm hodd (adjoin_sign_isCode hn (by omega) hE hx hb)
      hx hb (E.mem_adjoin _) hne hy
  · intro ho
    exact mem_rows_of_mem hy ((mem_adjoin_of_mem (sign_isotropic hn hx)
      (mem_of_mem_rows hy)).mpr (by rw [ho]; exact Int.dvd_zero _))

theorem exists_new_adjoin (hx : IsSign x) (hb : sumFinInt x = 0) (hne : x ∉ E) :
    ∃ y ∈ rows (E.adjoin x), y ∉ rows E := by
  have hr : IsRow (E.adjoin x) x := ⟨E.mem_adjoin _, hx, Or.inl hb⟩
  rcases hr.mem_rows_or_neg with hp | hp
  · exact ⟨x, hp, fun hy => hne (mem_of_mem_rows hy)⟩
  · refine ⟨negInt x, hp, fun hy => hne ?_⟩
    have h := E.neg_mem (mem_of_mem_rows hy)
    rwa [show negInt (negInt x) = x by funext i; simp [negInt]] at h

theorem positiveMove_adjoin_iff (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1)
    (hE : E.IsCode) (hx : IsSign x) (hb : sumFinInt x = 0) :
    PositiveMove E (E.adjoin x) ↔
      Prime (E.order x) ∧ ∀ y ∈ rows E, dotI y x = 0 := by
  have hm' : 0 < m := by omega
  have hnbr := neighbor_adjoin_iff hn hm' hE hx hb
  constructor
  · intro h
    have hp := hnbr.mp h.toNeighbor
    have hne := (E.order_gt_one_iff hm').mp hp.1
    exact ⟨hp, fun _ hy => (retained_by_adjoin_iff hn hm hodd hE hx hb hne hy).mp (h.retains hy)⟩
  · rintro ⟨hp, ho⟩
    have hne := (E.order_gt_one_iff hm').mp hp.1
    have h : Move E (E.adjoin x) :=
      ⟨hnbr.mpr hp, fun y hy => (retained_by_adjoin_iff hn hm hodd hE hx hb hne hy).mpr (ho y hy)⟩
    exact ⟨h, h.gain_iff.mpr (exists_new_adjoin hx hb hne)⟩

theorem positiveMove_adjoin (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1)
    (hE : E.IsCode) (hx : IsSign x) (hbal : sumFinInt x = 0)
    (hp : Prime (E.order x)) (horth : ∀ y ∈ rows E, dotI y x = 0) :
    PositiveMove E (E.adjoin x) :=
  (positiveMove_adjoin_iff hn hm hodd hE hx hbal).mpr ⟨hp, horth⟩

/-- At prime modulus every nonzero class has the full prime order. -/
theorem order_prime_modulus (hm : Prime m) (hne : x ∉ E) : E.order x = m :=
  (hm.2 _ (E.order_dvd hm.pos x)).resolve_left
    (fun h => hne ((E.order_eq_one_iff hm.pos).mp h))

theorem add_line_eq_prime_modulus (hm : Prime m) (hne : y ∉ E)
    (hy : y ∈ E.add (line m x)) : E.add (line m y) = E.add (line m x) := by
  have hx : x ∉ E := by
    intro hx
    exact hne (add_line_le E.le_refl hx hy)
  apply add_line_eq_of_order hm.pos (E.le_add_left _) hy
  rw [index_add_line _ hm.pos, order_prime_modulus hm hx, order_prime_modulus hm hne]

/-- Over a field the batch test is a single projective comparison. -/
theorem mem_adjoin_prime_modulus (hn : n = 4*m) (hm : Prime m) (hodd : m%2 = 1)
    (hE : E.IsCode) (hx : IsSign x) (hy : IsSign y) (hne : y ∉ E) :
    y ∈ E.adjoin x ↔ ∃ k : Int, subInt y (smulInt k x) ∈ E := by
  rw [← mem_add_line]
  constructor
  · exact fun h => ((mem_adjoin_iff (sign_isotropic hn hx)).mp h).1
  · intro h
    have he := (adjoin_eq_iff hodd hE.isIsotropic (sign_isotropic hn hy)
      (sign_isotropic hn hx)).mpr (add_line_eq_prime_modulus hm hne h)
    rw [← he]
    exact E.mem_adjoin _

/-- New lines at prime index p are exactly the balanced signs whose residues
generate the same order-p subgroup modulo E. The ambient modulus can be composite. -/
theorem Neighbor.new_rows_iff (h : Neighbor E F) (hn : n = 4*m) (hodd : m%2 = 1)
    (hx : x ∈ rows F) (hne : x ∉ rows E) :
    (y ∈ rows F ∧ y ∉ rows E) ↔
      IsSign y ∧ Normalized y ∧ sumFinInt y = 0 ∧ y ∉ E ∧
        E.add (line m y) = E.add (line m x) := by
  have hm : 0 < m := by omega
  have hs := (mem_rows.mp hx).1.2.1
  have he := h.eq_adjoin hm hx hne
  have hp : Prime (E.order x) := by rw [h.order_new hm hx hne]; exact h.prime
  constructor
  · rintro ⟨hy, hny⟩
    obtain ⟨⟨hyF, hsy, _⟩, hnorm⟩ := mem_rows.mp hy
    have hyE := not_mem_of_new hy hny
    refine ⟨hsy, hnorm, balanced_of_new h.source hy hny, hyE, ?_⟩
    exact (adjoin_prime_mem_iff hodd h.source.isIsotropic (sign_isotropic hn hs)
      (sign_isotropic hn hsy) hp hyE).mp (he ▸ hyF)
  · rintro ⟨hsy, hnorm, hb, hyE, hline⟩
    have hy' := (adjoin_prime_mem_iff hodd h.source.isIsotropic (sign_isotropic hn hs)
      (sign_isotropic hn hsy) hp hyE).mpr hline
    exact ⟨mem_rows.mpr ⟨⟨he.symm ▸ hy', hsy, Or.inl hb⟩, hnorm⟩,
      fun hy => hyE (mem_of_mem_rows hy)⟩

/-- Old rows are lost exactly when they fail the ordinary orthogonality test. -/
theorem Neighbor.retained_iff (h : Neighbor E F) (hn : n = 4*m) (hm : 3 ≤ m)
    (hodd : m%2 = 1) (hx : x ∈ rows F) (hne : x ∉ rows E) (hy : y ∈ rows E) :
    y ∈ rows F ↔ dotI y x = 0 := by
  rw [h.eq_adjoin (by omega) hx hne]
  exact retained_by_adjoin_iff hn hm hodd h.source (mem_rows.mp hx).1.2.1
    (balanced_of_new h.source hx hne) (not_mem_of_new hx hne) hy

end FJ.Combinatorics.PartialHadamards.ModCode
