import FJ.Lattices.LongShadows.PackingSigns

/-!
# The half-entry mask and its selector

Twice the pairing of an integral part with a relation is even. Each
half entry counts once in this pairing and each whole entry counts twice.
This proves the functional condition on the mask without extending a
character or choosing a basis for the label space.
-/

namespace FJ.Lattices.LongShadows.IntLattice.LeadingList.Bulk

open Classical FJ.BinaryShadows Circuits

variable {m n : Nat} {L : IntLattice n} {a b w : IntVec n}
  {T : L.LeadingList a b w m} {P : List (Fin m)}

variable {z p : IntVec n} {c : Word m} {ws : List Nat}

def Allowed (T : L.LeadingList a b w m) (P : List (Fin m)) (p : IntVec n) : Prop :=
  ∀ i ∈ P, L.dotQ (ofInt p) (T.f i) = 0 ∨ L.dotQ (ofInt p) (T.f i) = 1 / 2 ∨
    L.dotQ (ofInt p) (T.f i) = 1

def Whole (T : L.LeadingList a b w m) (P : List (Fin m)) (p : IntVec n) : Prop :=
  ∀ i ∈ P, L.dotQ (ofInt p) (T.f i) = 0 ∨ L.dotQ (ofInt p) (T.f i) = 1

def mask (T : L.LeadingList a b w m) (P : List (Fin m)) (p : IntVec n) : Word m :=
  fun i => decide (i ∈ P ∧ L.dotQ (ofInt p) (T.f i) = 1 / 2)

def fixedBits (T : L.LeadingList a b w m) (P : List (Fin m)) (p : IntVec n) : Word m :=
  fun i => decide (i ∈ P ∧ L.dotQ (ofInt p) (T.f i) = 1)

theorem mask_on (T : L.LeadingList a b w m) (P : List (Fin m)) (p : IntVec n) :
    On P (mask T P p) := fun _ h => (of_decide_eq_true h).1

theorem fixed_on (T : L.LeadingList a b w m) (P : List (Fin m)) (p : IntVec n) :
    On P (fixedBits T P p) := fun _ h => (of_decide_eq_true h).1

private theorem half_ne_zero : (1 / 2 : Rat) ≠ 0 := by grind
private theorem half_ne_one : (1 / 2 : Rat) ≠ 1 := by grind

theorem Whole.mask_zero (hp : Whole T P p) : mask T P p = zero m := by
  funext i
  by_cases hi : i ∈ P
  · rcases hp i hi with h | h <;> simp [mask, h, zero, Ne.symm half_ne_zero, Ne.symm half_ne_one]
  · simp [mask, hi, zero]

theorem Whole.fixed (hp : Whole T P p) {i : Fin m} (hi : i ∈ P) :
    (bits (fixedBits T P p) i : Rat) = L.dotQ (ofInt p) (T.f i) := by
  rcases hp i hi with h | h <;> simp [bits, fixedBits, hi, h]

theorem Allowed.whole (hr : Allowed T P p) (he : mask T P p = zero m) : Whole T P p := by
  intro i hi
  rcases hr i hi with h | h | h
  · exact Or.inl h
  · have := congrFun he i
    simp [mask, hi, h, zero] at this
  · exact Or.inr h

theorem mask_functional (hr : Allowed T P p) : Functional T.H P (mask T P p) := by
  refine ⟨mask_on _ _ _, ?_⟩
  intro x hx hrel
  let s := fun i => mask T P p i = true ∧ x i = true
  let t := fun i => fixedBits T P p i = true ∧ x i = true
  have he : 2 * L.dotQ (T.F (bits x)) (ofInt p) =
      (size s : Rat) + 2 * (size t : Rat) := by
    rw [T.F_dot, ← size_cast s, ← size_cast t, ← sumFinRat_mul_left,
      ← sumFinRat_mul_left, ← sumFinRat_add]
    apply sumFinRat_congr
    intro i
    rw [L.dotQ_comm]
    by_cases h : x i = true
    · rcases hr i (hx i h) with e | e | e <;>
        simp [s, t, bits, mask, fixedBits, e, h, hx i h] <;> grind
    · simp [s, t, bits, h, Rat.add_zero]
  rw [← T.lift_spec hrel, L.dotQ_ofInt] at he
  have hi : 2 * L.dotI (T.lift (bits x)) p = (size s : Int) + 2 * (size t : Int) := by
    apply Rat.intCast_inj.mp
    simpa only [Rat.intCast_mul, Rat.intCast_add, Rat.intCast_natCast, Rat.intCast_ofNat] using he
  change decide (size s % 2 = 1) = false
  exact decide_eq_false (by omega)

/-- On each lift this quadratic is the number of zero coordinates. -/
def maskWeight (T : L.LeadingList a b w m) (P : List (Fin m)) (u : RatVec n) : Rat :=
  sumFinRat fun i => if i ∈ P then 1 - (L.dotQ (T.f i) u) ^ 2 else 0

theorem maskWeight_poly (T : L.LeadingList a b w m) (P : List (Fin m)) :
    PolyFun n 2 (maskWeight T P) := by
  apply PolyFun.finSum (fun i u => if i ∈ P then 1 - (L.dotQ (T.f i) u) ^ 2 else 0)
  intro i
  by_cases hi : i ∈ P
  · simp only [hi, ↓reduceIte]
    apply PolyFun.sub (PolyFun.const _ _)
    rw [show (fun u => L.dotQ (T.f i) u ^ 2) = (fun u => L.dotQ u (T.f i) ^ 2) from by
      funext u; rw [L.dotQ_comm]]
    exact PolyFun.pow (PolyFun.dot_form _ _) 2
  · simp only [hi, ↓reduceIte]
    exact PolyFun.const _ _

def HasOnes (T : L.LeadingList a b w m) (P : List (Fin m)) (z : IntVec n) : Prop :=
  ∀ i ∈ P, L.dotQ (T.f i) (ofInt z) = 1

theorem HasOnes.coord (hz : HasOnes T P z) (p : IntVec n) {i : Fin m} (hi : i ∈ P) :
    L.dotQ (T.f i) (ofInt (subInt z (smulInt 2 p))) = 1 - 2 * L.dotQ (ofInt p) (T.f i) := by
  rw [ofInt_sub, ofInt_smul, L.dotQ_sub_right, L.dotQ_smul_right, hz i hi, L.dotQ_comm]
  rfl

theorem maskWeight_value (hz : HasOnes T P z) (hr : Allowed T P p) :
    maskWeight T P (ofInt (subInt z (smulInt 2 p))) = (weight (mask T P p) : Rat) := by
  rw [maskWeight, weight, ← size_cast]
  apply sumFinRat_congr
  intro i
  by_cases hi : i ∈ P
  · rw [if_pos hi, hz.coord p hi]
    rcases hr i hi with h | h | h <;> simp [mask, h, hi] <;> grind
  · simp [mask, hi]

/-- At each proposed nonzero weight a quadratic factor vanishes. Repeated
weights and a redundant zero in the list are harmless. -/
def kill (T : L.LeadingList a b w m) (P : List (Fin m)) (ws : List Nat) (u : RatVec n) : Rat :=
  (ws.map fun j : Nat => 1 - (j : Rat)⁻¹ * maskWeight T P u).prod

theorem kill_poly (T : L.LeadingList a b w m) (P : List (Fin m)) (ws : List Nat) :
    PolyFun n (2 * ws.length) (kill T P ws) := by
  induction ws with
  | nil => exact PolyFun.const _ 1
  | cons j ws ih =>
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm]
    unfold kill
    simp only [List.map_cons, List.prod_cons]
    exact PolyFun.mul
      (PolyFun.sub (PolyFun.const 2 1) (PolyFun.smul _ (maskWeight_poly T P))) ih

theorem kill_eq_one {u : RatVec n} (hu : maskWeight T P u = 0) :
    kill T P ws u = 1 := by
  induction ws with
  | nil => rfl
  | cons j ws ih =>
    unfold kill at *
    rw [List.map_cons, List.prod_cons, ih, hu, Rat.mul_zero, Rat.mul_one]
    grind

theorem kill_eq_zero {u : RatVec n} {k : Nat} (hu : maskWeight T P u = (k : Rat))
    (hk : k ∈ ws) (hk0 : k ≠ 0) : kill T P ws u = 0 := by
  apply product_zero hk (fun j => 1 - (j : Rat)⁻¹ * maskWeight T P u)
  rw [hu, Rat.inv_mul_cancel _ (rat_natCast_ne_zero hk0)]
  grind

/-- A bound on the weights actually seen after multiplying by the positive signs. -/
def MaskBound (T : L.LeadingList a b w m) (P : List (Fin m)) (z : IntVec n)
    (c : Word m) (ws : List Nat) : Prop :=
  ∀ p, L.IsPart z p → (∀ i, mask T P p i = true → c i = true) →
    weight (mask T P p) = 0 ∨ weight (mask T P p) ∈ ws

theorem mask_bound_w (T : L.LeadingList a b w m) (P : List (Fin m)) (c : Word m) :
    MaskBound T P w c [] := by
  intro p hp _
  have hw : Whole T P p := fun i _ => T.axis_bits i p hp
  exact Or.inl (weight_eq_zero_iff.mpr hw.mask_zero)

theorem select_zero (hz : HasOnes T P z) (hp : L.IsPart z p) (hr : Allowed T P p)
    (hb : MaskBound T P z c ws) (hn : ¬Whole T P p) :
    retain T P c (ofInt (subInt z (smulInt 2 p))) *
      kill T P ws (ofInt (subInt z (smulInt 2 p))) = 0 := by
  by_cases hc : ∀ i, mask T P p i = true → c i = true
  · have he : weight (mask T P p) ≠ 0 :=
      fun h => hn (hr.whole (weight_eq_zero_iff.mp h))
    rw [kill_eq_zero (maskWeight_value hz hr) ((hb p hp hc).resolve_left he) he, Rat.mul_zero]
  · obtain ⟨i, hi⟩ := Classical.not_forall.mp hc
    have hm : mask T P p i = true := Classical.byContradiction fun h => hi (fun hh => False.elim (h hh))
    have hf : c i = false := Bool.eq_false_iff.mpr (fun h => hi (fun _ => h))
    obtain ⟨hip, hh⟩ := of_decide_eq_true hm
    rw [retain_zero hip hf (by rw [hz.coord p hip, hh]; grind), Rat.zero_mul]

end FJ.Lattices.LongShadows.IntLattice.LeadingList.Bulk
