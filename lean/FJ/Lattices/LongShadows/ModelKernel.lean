import FJ.Lattices.LongShadows.ModelFrame

/-!
# Signed triples generate the integer kernel

Reduce a vector by its five integer check sums, using the five pivot
axes.  The resulting vector is additive in the input.  The Hamming
lines and the two triples through each nonzero label reduce all axes
to the pivots.  This proves generation without a dimension count.
-/

namespace FJ.Lattices.LongShadows.IntLattice.Model

variable {n m : Nat}

theorem comb_units (x : IntVec n) : linCombInt x unitInt = x := by
  funext i
  unfold linCombInt
  rw [sumFinInt_congr (g := fun j => if j = i then x j else 0)
    (fun j => by by_cases h : j = i <;> simp [unitInt, h, Ne.symm])]
  exact sumFinInt_single i x

theorem subgroup_total {S : IntVec n → Prop} (hS : IsIntSubgroup S)
    (hu : ∀ i, S (unitInt i)) (x : IntVec n) : S x := by
  rw [← comb_units x]
  exact hS.linComb_mem x unitInt hu

theorem subgroup_halves {S : IntVec n → Prop} (hS : IsIntSubgroup S) :
    IsIntSubgroup (fun y => S (smulInt 2 y)) := by
  constructor
  · rw [show smulInt 2 (zeroInt n) = zeroInt n by funext i; simp [zeroInt, smulInt]]
    exact hS.zero_mem
  · intro y z hy hz
    rw [show smulInt 2 (addInt y z) = addInt (smulInt 2 y) (smulInt 2 z)
      by funext i; simp only [addInt, smulInt, Int.mul_add]]
    exact hS.add_mem hy hz
  · intro y hy
    rw [show smulInt 2 (negInt y) = negInt (smulInt 2 y)
      by funext i; simp only [negInt, smulInt, Int.mul_neg]]
    exact hS.neg_mem hy

def triple (i j k : Fin 23) : IntVec 23 :=
  addInt (addInt (unitInt i) (unitInt j)) (unitInt k)

/-- Unreduced check sums. -/
def check (x : IntVec 23) : IntVec 5 := fun i => ip (row i) x

private def removePivots (x : IntVec 23) : IntVec 23 :=
  subInt x (linCombInt (check x) (fun i => unitInt (pivot i)))

private theorem removePivots_add (x y : IntVec 23) :
    removePivots (addInt x y) = addInt (removePivots x) (removePivots y) := by
  funext j
  simp only [removePivots, check, linCombInt, subInt, addInt, ip_add, Int.add_mul, sumFinInt_add]
  omega

private theorem removePivots_neg (x : IntVec 23) :
    removePivots (negInt x) = negInt (removePivots x) := by
  funext j
  simp only [removePivots, check, linCombInt, subInt, negInt, ip_neg, Int.neg_mul, sumFinInt_neg]
  omega

private theorem removePivots_pivot (i : Fin 5) :
    removePivots (unitInt (pivot i)) = zeroInt 23 := by
  have hc : check (unitInt (pivot i)) = unitInt i := by
    funext j
    rw [check, ip_unit, row_pivot]
    by_cases h : i = j <;> simp [unitInt, h, Ne.symm]
  funext j
  simp only [removePivots, hc, linCombInt, subInt]
  let f := fun k => unitInt (pivot k) j
  have he : sumFinInt (fun k => unitInt i k * unitInt (pivot k) j) = unitInt (pivot i) j :=
    (ip_comm (unitInt i) f).trans (ip_unit f i)
  rw [he, Int.sub_self]
  rfl

private theorem generate_axes {S : IntVec 23 → Prop} (hS : IsIntSubgroup S)
    (hp : ∀ i, S (unitInt (pivot i)))
    (hl : ∀ i j k : Fin 7, (i.val + 1) ^^^ (j.val + 1) = k.val + 1 →
      S (triple (v i) (v j) (v k)))
    (ha : ∀ i, S (triple (v i) 7 (aPos i)))
    (hb : ∀ i, S (triple (v i) 15 (bPos i))) :
    ∀ x, S x := by
  have step (i j k : Fin 23) (hi : S (unitInt i)) (hj : S (unitInt j))
      (ht : S (triple i j k)) : S (unitInt k) := by
    have := hS.sub_mem ht (hS.add_mem hi hj)
    rw [show subInt (triple i j k) (addInt (unitInt i) (unitInt j)) = unitInt k
        by funext r; simp only [triple, addInt, subInt]; omega] at this
    exact this
  have h0 : S (unitInt (v 0)) := hp 0
  have h1 : S (unitInt (v 1)) := hp 1
  have h3 : S (unitInt (v 3)) := hp 2
  have h2 := step _ _ _ h0 h1 (hl 0 1 2 (by decide))
  have hv (i : Fin 7) : S (unitInt (v i)) := by
    have h : ∀ j : Fin 7, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by decide
    rcases h i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact step _ _ _ h0 h3 (hl 0 3 4 (by decide))
    · exact step _ _ _ h1 h3 (hl 1 3 5 (by decide))
    · exact step _ _ _ h2 h3 (hl 2 3 6 (by decide))
  apply subgroup_total hS
  intro j
  have h : ∀ j : Fin 23, j = 7 ∨ j = 15 ∨ ∃ i, j = v i ∨ j = aPos i ∨ j = bPos i := by decide
  rcases h j with rfl | rfl | ⟨i, rfl | rfl | rfl⟩
  · exact hp 3
  · exact hp 4
  · exact hv i
  · exact step _ _ _ (hv i) (hp 3) (ha i)
  · exact step _ _ _ (hv i) (hp 4) (hb i)

theorem line_triple : ∀ i j k : Fin 7, (i.val + 1) ^^^ (j.val + 1) = k.val + 1 →
    let t := triple (v i) (v j) (v k)
    Kernel t ∧ ip t t = 3 := by
  unfold Kernel
  decide +kernel

theorem first_triple : ∀ i, let t := triple (v i) 7 (aPos i)
    Kernel t ∧ ip t t = 3 := by
  unfold Kernel
  decide

theorem second_triple : ∀ i, let t := triple (v i) 15 (bPos i)
    Kernel t ∧ ip t t = 3 := by
  unfold Kernel
  decide

/-- All signed triples are obtained from the positive triples by
subtracting doubled axes. These suffice for arbitrary integer vectors
whose check sums are even. -/
theorem kernel_generated {S : IntVec 23 → Prop} (hS : IsIntSubgroup S)
    (hd : ∀ j, S (smulInt 2 (unitInt j)))
    (hl : ∀ i j k : Fin 7, (i.val + 1) ^^^ (j.val + 1) = k.val + 1 →
      S (triple (v i) (v j) (v k)))
    (ha : ∀ i, S (triple (v i) 7 (aPos i)))
    (hb : ∀ i, S (triple (v i) 15 (bPos i))) :
    ∀ x, Kernel x → S x := by
  let R := fun x => S (removePivots x)
  have hR : IsIntSubgroup R := by
    constructor
    · have h := removePivots_add (zeroInt 23) (zeroInt 23)
      rw [show addInt (zeroInt 23) (zeroInt 23) = zeroInt 23 by funext j; rfl] at h
      have hz : removePivots (zeroInt 23) = zeroInt 23 := by
        funext j
        have := congrFun h j
        simp only [addInt, zeroInt] at this ⊢
        omega
      exact show S (removePivots (zeroInt 23)) from hz.symm ▸ hS.zero_mem
    · intro x y hx hy
      unfold R
      rw [removePivots_add]
      exact hS.add_mem hx hy
    · intro x hx
      unfold R
      rw [removePivots_neg]
      exact hS.neg_mem hx
  have same (x : IntVec 23) (hx : Kernel x) : R x ↔ S x := by
    let u := linCombInt (check x) (fun i => unitInt (pivot i))
    have hu : S u := by
      obtain ⟨c, hc⟩ := is_double (x := check x) hx
      have he : u = linCombInt c (fun i => smulInt 2 (unitInt (pivot i))) := by
        funext j
        simp only [u, hc, linCombInt, smulInt]
        apply sumFinInt_congr
        intro i
        rw [Int.mul_assoc, Int.mul_left_comm]
      rw [he]
      exact hS.linComb_mem _ _ fun i => hd (pivot i)
    change S (subInt x u) ↔ _
    constructor
    · intro h
      have he : addInt (subInt x u) u = x := by funext j; simp [subInt, addInt]
      exact he ▸ hS.add_mem h hu
    · exact fun h => hS.sub_mem h hu
  have all := generate_axes hR
    (fun i => show S (removePivots (unitInt (pivot i))) from
      (removePivots_pivot i).symm ▸ hS.zero_mem)
    (fun i j k h => (same _ (line_triple i j k h).1).mpr (hl i j k h))
    (fun i => (same _ (first_triple i).1).mpr (ha i))
    (fun i => (same _ (second_triple i).1).mpr (hb i))
  exact fun x hx => (same x hx).mp (all x)

theorem ip_add_self (x y : IntVec n) :
    ip (addInt x y) (addInt x y) = ip x x + 2 * ip x y + ip y y := by
  rw [ip_add, ip_comm _ x, ip_comm _ y, ip_add, ip_add, ip_comm y x]
  omega

theorem ip_sub_self (x y : IntVec n) :
    ip (subInt x y) (subInt x y) = ip x x - 2 * ip x y + ip y y := by
  rw [ip_sub, ip_comm _ x, ip_comm _ y, ip_sub, ip_sub, ip_comm y x]
  omega

theorem ip_smul_self (c : Int) (x : IntVec n) :
    ip (smulInt c x) (smulInt c x) = c * (c * ip x x) := by
  rw [ip_smul, ip_comm, ip_smul]

theorem ip_unit_self (i : Fin n) : ip (unitInt i) (unitInt i) = 1 := by
  rw [ip_unit]
  simp [unitInt]

/-- Every axis occurs in one of the fourteen mixed triples. -/
theorem through_axis (j : Fin 23) : ∃ t, Kernel t ∧ ip t t = 3 ∧ t j = 1 := by
  have h : ∀ j : Fin 23, (∃ i, triple (v i) 7 (aPos i) j = 1) ∨
      ∃ i, triple (v i) 15 (bPos i) j = 1 := by decide
  rcases h j with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact ⟨_, (first_triple i).1, (first_triple i).2, hi⟩
  · exact ⟨_, (second_triple i).1, (second_triple i).2, hi⟩

theorem kernel_generated_three {S : IntVec 23 → Prop} (hS : IsIntSubgroup S)
    (ht : ∀ x, Kernel x → ip x x = 3 → S x) :
    ∀ x, Kernel x → S x := by
  apply kernel_generated hS
  · intro j
    obtain ⟨t, hk, hn, hj⟩ := through_axis j
    let d := smulInt 2 (unitInt j)
    have h : ip (subInt t d) (subInt t d) = 3 := by
      unfold d
      rw [ip_sub_self, ip_smul_self, ip_unit_self, ip_smul, ip_unit, hn, hj]
      rfl
    have hs := ht _ (kernel_subgroup.sub_mem hk (kernel_double _)) h
    have he : subInt t (subInt t d) = d := by funext i; simp only [subInt]; omega
    change S d
    rw [← he]
    exact hS.sub_mem (ht _ hk hn) hs
  · intro i j k h
    exact ht _ (line_triple i j k h).1 (line_triple i j k h).2
  · exact fun i => ht _ (first_triple i).1 (first_triple i).2
  · exact fun i => ht _ (second_triple i).1 (second_triple i).2

theorem block_generated_three {S : IntVec 23 → Prop} (hS : IsIntSubgroup S)
    (ht : ∀ x, Block x → ip x x = 12 → S x) :
    ∀ x, Block x → S x := by
  apply block_generated hS
  · apply kernel_generated_three (subgroup_halves hS)
    · intro x hx hn
      exact ht _ ((block_double_iff _).mpr hx) (by rw [ip_smul_self, hn]; rfl)
  · exact fun i => ht _ (gen_block i) (gen_norm i)

end FJ.Lattices.LongShadows.IntLattice.Model
