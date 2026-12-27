import FJ.Combinatorics.MaximalDeterminants.Absolute

/-!
Rational upper cuts for the natural logarithm. A factorization
x = ∏ pᵢ with pᵢ > 0 certifies log x ≤ ∑ (pᵢ - 1). We allow
arbitrarily small slack in the certificate. Opposite bounds are
compared by the arithmetic-geometric mean inequality for product one.
-/

namespace FJ.MaxDet

def LogLE (x b : Rat) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ L : List Rat, (∀ t ∈ L, 0 < t) ∧ prod L id = x ∧
    total L (fun t => t-1) ≤ b+ε

variable {α : Type} {x y a b c : Rat}

theorem close_le (h : ∀ ε : Rat, 0 < ε → a ≤ b+ε) : a ≤ b := by
  by_cases e : a ≤ b
  · exact e
  have := h ((a-b)/2) (by grind); grind

theorem LogLE.pos (h : LogLE x a) : 0 < x := by
  obtain ⟨L,p,rfl,_⟩ := h 1 (by decide)
  exact prod_pos (f := id) p

theorem LogLE.tangent (h : 0 < x) : LogLE x (x-1) := by
  intro ε he
  exact ⟨[x],by simpa using h,by simp [Rat.mul_one],by simp [Rat.add_zero]; grind⟩

theorem LogLE.one : LogLE 1 0 := by
  intro ε he
  exact ⟨[],by simp,rfl,by rw [total_nil]; grind⟩

theorem LogLE.weaken (h : LogLE x a) (e : a ≤ b) : LogLE x b := by
  intro ε he
  obtain ⟨L,p,g,t⟩ := h ε he
  exact ⟨L,p,g,by grind⟩

theorem LogLE.mul (h : LogLE x a) (g : LogLE y b) : LogLE (x*y) (a+b) := by
  intro ε he
  obtain ⟨L,p,r,u⟩ := h (ε/2) (by grind)
  obtain ⟨K,q,s,v⟩ := g (ε/2) (by grind)
  refine ⟨L++K,?_,by rw [prod_append,r,s],?_⟩
  · intro t ht; exact (List.mem_append.mp ht).elim (p t) (q t)
  rw [total_append]; grind

theorem LogLE.prod_le {L : List α} {f g : α → Rat} (h : ∀ i ∈ L, LogLE (f i) (g i)) :
    LogLE (prod L f) (total L g) := by
  induction L with
  | nil => exact .one
  | cons i L ih =>
    rw [prod_cons,total_cons]
    exact (h i (by simp)).mul (ih fun k hk => h k (List.mem_cons_of_mem _ hk))

theorem LogLE.pow (h : LogLE x a) (n : Nat) : LogLE (x^n) (n*a) := by
  induction n with
  | zero => rw [Rat.pow_zero,show ((0 : Nat) : Rat) = 0 from rfl,Rat.zero_mul]; exact .one
  | succ n ih =>
    rw [Rat.pow_succ,Rat.natCast_add,Rat.natCast_ofNat,Rat.add_mul,Rat.one_mul]
    exact ih.mul h

theorem LogLE.unit (h : LogLE 1 a) : 0 ≤ a := by
  apply close_le
  intro ε he
  obtain ⟨L,p,r,u⟩ := h ε he
  exact Rat.le_trans (amgm_unit L p r) u

theorem LogLE.compare (h : LogLE x a) (g : LogLE x⁻¹ b) : 0 ≤ a+b := by
  have t := h.mul g
  rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt h.pos)] at t
  exact t.unit

theorem LogLE.of_le (g : LogLE y b) (p : 0 < x) (t : x ≤ y) : LogLE x b := by
  have k := g.pos
  have e := (div_le k).mpr (show x ≤ 1*y by grind)
  have f := (LogLE.tangent (div_pos p k)).mul g
  rw [Rat.div_mul_cancel (Rat.ne_of_gt k)] at f
  exact f.weaken (by grind)

theorem LogLE.lower (h : LogLE x a) : 1-x⁻¹ ≤ a := by
  have t := h.compare (.tangent (Rat.inv_pos.mpr h.pos))
  grind

theorem LogLE.gap (h : LogLE x a) (g : LogLE y⁻¹ b) (p : a+b < 0) : x < y := by
  have k := Rat.inv_pos.mp g.pos
  have t := (h.mul g).lower
  by_cases u : x < y
  · exact u
  have z : 1 ≤ x*y⁻¹ := by
    have := Rat.mul_le_mul_of_nonneg_right (show y ≤ x by grind)
      (Rat.le_of_lt (Rat.inv_pos.mpr k))
    rwa [Rat.mul_inv_cancel _ (Rat.ne_of_gt k)] at this
  have s := Rat.inv_pos.mpr (show 0 < x*y⁻¹ by grind)
  have q := Rat.mul_le_mul_of_nonneg_right z (Rat.le_of_lt s)
  rw [Rat.one_mul,Rat.mul_inv_cancel _ (by grind)] at q
  grind

theorem large_nat (x : Rat) : ∃ n : Nat, x < n := by
  have z := Rat.intCast_le_intCast.mpr (Int.self_le_toNat x.ceil)
  rw [Rat.intCast_natCast] at z
  have w := Rat.le_ceil (x := x)
  exact ⟨x.ceil.toNat + 1,by rw [Rat.natCast_add,Rat.natCast_ofNat]; grind⟩

end FJ.MaxDet
