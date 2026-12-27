import FJ.Combinatorics.PartialHadamards.PathsChoices

/-!
# Comparing cyclic images by a syndrome map

For a class of order d modulo E, the scalars carrying it to another generator
are units modulo d. A linear map with kernel E gives the same test on the
syndromes. When d is prime this is projective equivalence over the prime field.
-/

namespace FJ.Combinatorics.PartialHadamards.ModCode

open FJ.Lattices.LongShadows

variable {m n r p : Nat} {E F : ModCode m n} {x y : IntVec n}

/-- Equality of cyclic images amounts to multiplication by a unit modulo the order. -/
theorem add_line_eq_iff_unit (hm : 0 < m) :
    E.add (line m y) = E.add (line m x) ↔
      ∃ a : Int, Nat.Coprime (E.order x) a.natAbs ∧ subInt y (smulInt a x) ∈ E := by
  constructor
  · intro h
    obtain ⟨hy, hx⟩ := add_line_eq_iff.mp h
    obtain ⟨a, ha⟩ := mem_add_line.mp hy
    obtain ⟨b, hb⟩ := mem_add_line.mp hx
    refine ⟨a, ?_, ha⟩
    have he := E.add_mem hb (E.smul_mem b ha)
    rw [show addInt (subInt x (smulInt b y)) (smulInt b (subInt y (smulInt a x))) =
        smulInt (1 - b*a) x by
      funext i; simp only [addInt, subInt, smulInt, Int.mul_sub, Int.sub_mul, Int.mul_assoc,
        Int.one_mul]; omega] at he
    have hd := ((E.order_spec hm x).iff _).mp he
    let g := Nat.gcd (E.order x) a.natAbs
    have hg : (g : Int) ∣ E.order x := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
    have hga : (g : Int) ∣ a := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)
    have h₁ := Int.dvd_add (Int.dvd_trans hg hd) (Int.dvd_mul_of_dvd_right (b := b) hga)
    rw [Int.sub_add_cancel] at h₁
    exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd_left.mp h₁)
  · rintro ⟨a, hc, ha⟩
    obtain ⟨b, k, hk⟩ := exists_bezout_int (a := a) hc
    apply add_line_eq_iff.mpr
    refine ⟨mem_add_line.mpr ⟨a, ha⟩, mem_add_line.mpr ⟨b, ?_⟩⟩
    have hm' := E.sub_mem (E.smul_mem k (E.order_spec hm x).multiple) (E.smul_mem b ha)
    rwa [show subInt (smulInt k (smulInt (E.order x) x)) (smulInt b (subInt y (smulInt a x))) =
        subInt x (smulInt b y) by
      funext i; simp only [subInt, smulInt]; grind] at hm'

/-- Integer representatives of a linear map modulo m with kernel E. -/
structure Syndrome (E : ModCode m n) (r : Nat) where
  eval : IntVec n → IntVec r
  sub : ∀ x y i, (m : Int) ∣ eval (subInt x y) i - (eval x i - eval y i)
  smul : ∀ a x i, (m : Int) ∣ eval (smulInt a x) i - a * eval x i
  kernel : ∀ x, x ∈ E ↔ ∀ i, (m : Int) ∣ eval x i

namespace Syndrome

/-- Pairing with any generating family of a self-dual code is a syndrome map. -/
def ofGenerators (hE : E.IsSelfDual) (v : Fin r → IntVec n)
    (hv : span m (fun z => ∃ j, v j = z) = E) : Syndrome E r where
  eval x i := dotI x (v i)
  sub x y i := by rw [dotI_sub_left, Int.sub_self]; exact Int.dvd_zero _
  smul a x i := by rw [dotI_smul_left, Int.sub_self]; exact Int.dvd_zero _
  kernel x := by
    rw [hE.mem_iff, ← hv, mem_perp_span]
    constructor
    · exact fun h i => h ⟨i, rfl⟩
    · rintro h _ ⟨i, rfl⟩
      exact h i

/-- The canonical residue list supplies such a map without a chosen basis. -/
noncomputable def ofWords (hm : 0 < m) (hE : E.IsSelfDual) : Syndrome E E.card :=
  ofGenerators hE E.words.get (by
    apply le_antisymm
    · apply span_le
      rintro _ ⟨i, rfl⟩
      exact (E.mem_words.mp (List.get_mem E.words i)).1
    · intro x hx
      obtain ⟨y, hy, z, rfl⟩ := E.exists_word hm hx
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp hy
      exact add_mem _ (mem_span m ⟨i, hi⟩) (multiple_mem _ z))

theorem proportional (s : Syndrome E r) (x y : IntVec n) (a : Int) :
    subInt y (smulInt a x) ∈ E ↔
      ∀ i, (m : Int) ∣ s.eval y i - a * s.eval x i := by
  rw [s.kernel]
  have hc (i : Fin r) : (m : Int) ∣
      s.eval (subInt y (smulInt a x)) i - (s.eval y i - a * s.eval x i) := by
    have h := Int.dvd_sub (s.sub y (smulInt a x) i) (s.smul a x i)
    rwa [show s.eval (subInt y (smulInt a x)) i - (s.eval y i - s.eval (smulInt a x) i) -
      (s.eval (smulInt a x) i - a * s.eval x i) =
      s.eval (subInt y (smulInt a x)) i - (s.eval y i - a * s.eval x i) by omega] at h
  constructor
  · intro h i
    have hh := Int.dvd_sub (h i) (hc i)
    rwa [Int.sub_sub_self] at hh
  · intro h i
    have hh := Int.dvd_add (hc i) (h i)
    rwa [Int.sub_add_cancel] at hh

theorem same_cyclic_iff (s : Syndrome E r) (hm : 0 < m) :
    E.add (line m y) = E.add (line m x) ↔
      ∃ a : Int, Nat.Coprime (E.order x) a.natAbs ∧
        ∀ i, (m : Int) ∣ s.eval y i - a * s.eval x i := by
  rw [add_line_eq_iff_unit hm]
  simp only [s.proportional]

/-- At prime order p, the nonzero multiplier is taken modulo p, even if m is composite. -/
theorem same_point_iff (s : Syndrome E r) (hm : 0 < m) (hp : Prime (E.order x)) :
    E.add (line m y) = E.add (line m x) ↔
      ∃ a : Int, ¬ (E.order x : Int) ∣ a ∧
        ∀ i, (m : Int) ∣ s.eval y i - a * s.eval x i := by
  rw [s.same_cyclic_iff hm]
  constructor
  · rintro ⟨a, hc, he⟩
    refine ⟨a, fun ha => ?_, he⟩
    have hg := Nat.gcd_eq_left_iff_dvd.mpr (Int.ofNat_dvd_left.mp ha)
    exact Nat.ne_of_gt hp.1 (hg.symm.trans hc)
  · rintro ⟨a, ha, he⟩
    exact ⟨a, hp.coprime_of_not_dvd (fun h => ha (Int.ofNat_dvd_left.mpr h)), he⟩

/-- Two balanced signs outside E give the same neighbor precisely when their
nonzero syndromes represent the same projective point. -/
theorem adjoin_eq_prime_iff (s : Syndrome E r) (hn : n = 4*m) (hm : Prime m)
    (hodd : m%2 = 1) (hE : E.IsCode) (hx : IsSign x) (hy : IsSign y) (hne : x ∉ E) :
    E.adjoin y = E.adjoin x ↔
      ∃ a : Int, ¬ (m : Int) ∣ a ∧ ∀ i, (m : Int) ∣ s.eval y i - a * s.eval x i := by
  have he := order_prime_modulus hm hne
  have hp : Prime (E.order x) := by rwa [he]
  rw [adjoin_eq_iff hodd hE.isIsotropic (sign_isotropic hn hy)
    (sign_isotropic hn hx), s.same_point_iff hm.pos hp, he]

end Syndrome

/-- Every new normalized sign of prime order occurs in a unique neighbor,
whether or not losses are allowed in its construction. -/
theorem neighbor_choices (hn : n = 4*m) (hm : 0 < m) (hE : E.IsCode)
    (hx : IsSign x) (hbal : sumFinInt x = 0) (hnorm : Normalized x) :
    Prime (E.order x) ↔
      ∃ F, Neighbor E F ∧ x ∈ rows F ∧ x ∉ rows E ∧
        ∀ G, Neighbor E G → x ∈ rows G → G = F := by
  constructor
  · intro hp
    have hne := (E.order_gt_one_iff hm).mp hp.1
    have hnr : x ∉ rows E := fun h => hne (mem_of_mem_rows h)
    exact ⟨E.adjoin x, (neighbor_adjoin_iff hn hm hE hx hbal).mpr hp,
      mem_rows.mpr ⟨⟨E.mem_adjoin _, hx, Or.inl hbal⟩, hnorm⟩, hnr,
      fun _ h hrow => h.eq_adjoin hm hrow hnr⟩
  · rintro ⟨_, h, hr, hne, _⟩
    rw [h.order_new hm hr hne]
    exact h.prime

/-- Retention selects precisely those prime-order batches perpendicular to
every current row. A new line determines the unique move. -/
theorem positive_choices (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) (hE : E.IsCode)
    (hx : IsSign x) (hnorm : Normalized x) :
    (Prime (E.order x) ∧ ∀ y ∈ rows E, dotI y x = 0) ↔
      ∃ F, PositiveMove E F ∧ x ∈ rows F ∧ x ∉ rows E ∧
        ∀ G, Neighbor E G → x ∈ rows G → G = F := by
  have hm' : 0 < m := by omega
  constructor
  · rintro ⟨hp, ho⟩
    have hb := ho _ hE.ones_mem_rows
    rw [dotI_ones_left] at hb
    have hnr : x ∉ rows E := fun h => (E.order_gt_one_iff hm').mp hp.1 (mem_of_mem_rows h)
    exact ⟨E.adjoin x, positiveMove_adjoin hn hm hodd hE hx hb hp ho,
      mem_rows.mpr ⟨⟨E.mem_adjoin _, hx, Or.inl hb⟩, hnorm⟩, hnr,
      fun _ h hrow => h.eq_adjoin hm' hrow hnr⟩
  · rintro ⟨_, h, hr, hne, _⟩
    refine ⟨by rw [h.toNeighbor.order_new hm' hr hne]; exact h.prime, ?_⟩
    exact fun _ hy => (h.toNeighbor.retained_iff hn hm hodd hr hne hy).mp (h.retains hy)

/-- At prime modulus orthogonality alone suffices. -/
theorem positive_choices_prime (hn : n = 4*m) (hm : Prime m) (hodd : m%2 = 1)
    (hE : E.IsCode) (hx : IsSign x) (hnorm : Normalized x) :
    (∀ y ∈ rows E, dotI y x = 0) ↔
      ∃ F, PositiveMove E F ∧ x ∈ rows F ∧ x ∉ rows E ∧
        ∀ G, Neighbor E G → x ∈ rows G → G = F := by
  have hm' : 3 ≤ m := by have := hm.1; omega
  rw [← positive_choices hn hm' hodd hE hx hnorm]
  constructor
  · intro h
    have hb := h _ hE.ones_mem_rows
    rw [dotI_ones_left] at hb
    have hne : x ∉ E := by
      intro he
      have hh := h _ (mem_rows.mpr ⟨⟨he, hx, Or.inl hb⟩, hnorm⟩)
      rw [hx.dot_self] at hh
      omega
    exact ⟨by rw [order_prime_modulus hm hne]; exact hm, h⟩
  · exact And.right

end FJ.Combinatorics.PartialHadamards.ModCode
