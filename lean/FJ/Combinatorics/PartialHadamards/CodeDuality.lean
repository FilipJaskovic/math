import FJ.Combinatorics.PartialHadamards.CodeBasic
import FJ.Lattices.LongShadows.Poly

/-!
Double counting the sum of an additive character gives the dual size formula
for all moduli. We work in a cyclotomic extension of the rationals, using the
primitive root constructed in the lattice library.
-/

namespace FJ.Combinatorics.PartialHadamards.ModCode
open FJ.Lattices.LongShadows

variable {m n : Nat}

section Characters

variable (F : RootField m)

private def natValue : Nat → F.Carrier
  | 0 => F.zero
  | k+1 => F.add F.one (natValue k)

private theorem natValue_add (a b : Nat) :
    natValue F (a+b) = F.add (natValue F a) (natValue F b) := by
  induction a with
  | zero => rw [Nat.zero_add, natValue, F.zero_add]
  | succ a ih => rw [Nat.succ_add, natValue, ih, natValue, F.add_assoc]

/-- In the concrete root field, natural numbers are the images of constant
polynomials. Their differences have degree zero, below the modulus degree. -/
private theorem natValue_injective (hm : 0 < m) {a b : Nat}
    (h : natValue (mkRootField m hm) a = natValue (mkRootField m hm) b) : a = b := by
  let q := Classical.choose (RatPoly.exists_primitive_irred m hm)
  have hq : RatPoly.IsIrreducible q :=
    (Classical.choose_spec (RatPoly.exists_primitive_irred m hm)).1
  let red := ModPoly.reduce q hq
  have rep (k : Nat) : natValue (mkRootField m hm) k = red (RatPoly.C k) := by
    induction k with
    | zero =>
      change red 0 = red (RatPoly.C 0)
      congr 1
      apply RatPoly.ext
      intro i
      simp
    | succ k ih =>
      rw [natValue, ih]
      change red ((red 1).rep + (red (RatPoly.C k)).rep) = red (RatPoly.C (k+1 : Nat))
      have hsum : (1 : RatPoly) + RatPoly.C k = RatPoly.C (k+1 : Nat) := by
        apply RatPoly.ext
        intro i
        by_cases hi : i = 0 <;> simp [hi, Rat.natCast_add] <;> grind
      symm
      rw [← hsum]
      apply (ModPoly.reduce_eq_iff _ _ _ _).mpr
      have he : (1 : RatPoly) + RatPoly.C k - ((red 1).rep + (red (RatPoly.C k)).rep) =
          (1 - (red 1).rep) + (RatPoly.C k - (red (RatPoly.C k)).rep) := by
        apply RatPoly.ext
        intro i
        simp
        grind
      rw [he]
      exact RatPoly.polyDvd_add (ModPoly.reduce_spec _ _ _) (ModPoly.reduce_spec _ _ _)
  rw [rep, rep] at h
  have hd := (ModPoly.reduce_eq_iff q hq _ _).mp h
  have hdif : RatPoly.C a - RatPoly.C b = RatPoly.C ((a : Rat) - b) := by
    apply RatPoly.ext
    intro i
    by_cases hi : i = 0 <;> simp [hi] <;> grind
  rw [hdif] at hd
  have hz : RatPoly.C ((a : Rat) - b) = 0 := by
    apply Classical.byContradiction
    intro hne
    have hle := RatPoly.polyDvd_deg_le hne hd
    rw [RatPoly.C_deg] at hle
    exact Nat.not_lt_of_ge hle hq.1
  have he := congrArg (fun p => p.coeff 0) hz
  simp only [RatPoly.C_coeff, if_true, RatPoly.zero_coeff] at he
  exact Rat.natCast_inj.mp (by grind)

private def phase (a : Int) : F.Carrier := F.pow F.zeta (a % (m : Int)).toNat

private theorem phase_eq_one (hm : 0 < m) (a : Int) :
    phase F a = F.one ↔ (m : Int) ∣ a := by
  rw [Int.dvd_iff_emod_eq_zero]
  constructor
  · intro he
    have hn := Int.emod_nonneg a (by omega : (m : Int) ≠ 0)
    have hl := Int.emod_lt_of_pos a (by omega : 0 < (m : Int))
    apply Classical.byContradiction
    intro hne
    exact F.zeta_order (a % (m : Int)).toNat (by omega) (by omega) he
  · intro hd
    rw [phase, hd, Int.toNat_zero, F.pow_zero]

private theorem phase_add (hm : 0 < m) (a b : Int) :
    phase F (a+b) = F.mul (phase F a) (phase F b) := by
  have hpow (k : Nat) : F.pow F.zeta (k % m) = F.pow F.zeta k := by
    have hone (j : Nat) : F.pow F.one j = F.one := by
      induction j with
      | zero => exact F.pow_zero _
      | succ j ih => rw [F.pow_succ, ih, F.one_mul]
    have hh := F.pow_add F.zeta (k % m) (m * (k/m))
    rw [Nat.mod_add_div, F.pow_mul, F.zeta_pow_N, hone, F.mul_one] at hh
    exact hh.symm
  have ha := Int.emod_nonneg a (by omega : (m : Int) ≠ 0)
  have hb := Int.emod_nonneg b (by omega : (m : Int) ≠ 0)
  rw [phase, Int.add_emod, Int.toNat_emod (by omega) (by omega), Int.toNat_natCast,
      hpow, Int.toNat_add ha hb, F.pow_add]
  rfl

private theorem phase_add_multiple (a b : Int) :
    phase F (a + (m : Int) * b) = phase F a := by
  rw [phase, Int.add_mul_emod_self_left]
  rfl

private theorem fixed_zero {a b : F.Carrier} (ha : a ≠ F.one) (he : F.mul a b = b) :
    b = F.zero := by
  have h : F.mul (F.add a (F.neg F.one)) b = F.zero := by
    rw [F.add_mul, he, F.neg_mul, F.one_mul, F.add_neg]
  rcases F.mul_eq_zero _ _ h with hz | hz
  · have hh := congrArg (fun c => F.add c F.one) hz
    rw [F.add_assoc, F.add_comm (F.neg F.one), F.add_neg, F.add_zero, F.zero_add] at hh
    exact (ha hh).elim
  · exact hz

end Characters

section FiniteSums

variable (F : RootField m) {α : Type}

private def sumOn (xs : List α) (f : α → F.Carrier) : F.Carrier :=
  xs.foldr (fun x z => F.add (f x) z) F.zero

private theorem sumOn_cons (x : α) (xs : List α) (f : α → F.Carrier) :
    sumOn F (x :: xs) f = F.add (f x) (sumOn F xs f) := rfl

private theorem sumOn_congr (xs : List α) {f g : α → F.Carrier}
    (h : ∀ x ∈ xs, f x = g x) : sumOn F xs f = sumOn F xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [sumOn_cons, sumOn_cons, h x (by simp), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem sumOn_map (xs : List α) (f : α → α) (g : α → F.Carrier) :
    sumOn F (xs.map f) g = sumOn F xs (fun x => g (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, sumOn_cons, sumOn_cons, ih]

private theorem sumOn_perm {xs ys : List α} (h : xs.Perm ys) (f : α → F.Carrier) :
    sumOn F xs f = sumOn F ys f := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [sumOn_cons, sumOn_cons, ih]
  | swap x y xs =>
    simp only [sumOn_cons]
    rw [← F.add_assoc, F.add_comm (f y), F.add_assoc]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem sumOn_const (xs : List α) :
    sumOn F xs (fun _ => F.one) = natValue F xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [sumOn_cons, ih, List.length_cons, natValue]

private theorem sumOn_add (xs : List α) (f g : α → F.Carrier) :
    sumOn F xs (fun x => F.add (f x) (g x)) = F.add (sumOn F xs f) (sumOn F xs g) := by
  induction xs with
  | nil => exact (F.zero_add _).symm
  | cons x xs ih =>
    simp only [sumOn_cons, ih]
    rw [F.add_assoc, ← F.add_assoc (g x), F.add_comm (g x),
        F.add_assoc (sumOn F xs f), ← F.add_assoc]

private theorem sumOn_mul (xs : List α) (a : F.Carrier) (f : α → F.Carrier) :
    sumOn F xs (fun x => F.mul a (f x)) = F.mul a (sumOn F xs f) := by
  induction xs with
  | nil => exact (F.mul_zero _).symm
  | cons x xs ih => rw [sumOn_cons, sumOn_cons, ih, F.mul_add]

private theorem sumOn_swap (xs ys : List α) (f : α → α → F.Carrier) :
    sumOn F xs (fun x => sumOn F ys (f x)) =
      sumOn F ys (fun y => sumOn F xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    change F.zero = sumOn F ys (fun _ => F.zero)
    induction ys with
    | nil => rfl
    | cons y ys ih => rw [sumOn_cons, F.zero_add, ← ih]
  | cons x xs ih =>
    simp only [sumOn_cons, ih]
    rw [sumOn_add]

open Classical in
private theorem sumOn_filter (xs : List α) (p : α → Prop) (c : Nat) :
    sumOn F xs (fun x => if p x then natValue F c else F.zero) =
      natValue F (c * (xs.filter fun x => p x).length) := by
  induction xs with
  | nil => rw [List.filter_nil, List.length_nil, Nat.mul_zero]; rfl
  | cons x xs ih =>
    rw [sumOn_cons, ih]
    by_cases h : p x
    · rw [if_pos h, List.filter_cons, if_pos (decide_eq_true h), List.length_cons,
        Nat.mul_succ, Nat.add_comm _ c, natValue_add]
    · rw [if_neg h, List.filter_cons, if_neg (by simp [h]), F.zero_add]

end FiniteSums

/-- Translation, followed by reduction, permutes the representatives of a code. -/
theorem translate_words (C : ModCode m n) (hm : 0 < m) {a : IntVec n} (ha : a ∈ C) :
    (C.words.map fun x => residue m (addInt a x)).Perm C.words := by
  have inv (x : IntVec n) (hx : x ∈ C.words) :
      residue m (addInt (negInt a) (residue m (addInt a x))) = x := by
    have he : residue m (addInt (negInt a) (residue m (addInt a x))) = residue m x := by
      funext i
      simp only [residue, addInt, negInt, Int.add_emod_emod, Int.neg_add_cancel_left]
    exact he.trans (C.residue_of_mem_words hx)
  apply (List.perm_ext_iff_of_nodup (nodup_map_on C.words_nodup ?_) C.words_nodup).mpr
  · intro y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact C.residue_mem_words hm (C.add_mem ha (C.mem_words.mp hx).1)
    · intro hy
      refine List.mem_map.mpr ⟨_, C.residue_mem_words hm
        (C.add_mem (C.neg_mem ha) (C.mem_words.mp hy).1), ?_⟩
      have he : residue m (addInt a (residue m (addInt (negInt a) y))) = residue m y := by
        funext i
        simp only [residue, addInt, negInt, Int.add_emod_emod, Int.add_neg_cancel_left]
      exact he.trans (C.residue_of_mem_words hy)
  · intro x hx y hy he
    rw [← inv x hx, ← inv y hy, he]

section Counting

open Classical
variable (F : RootField m) (C D : ModCode m n)

private theorem phase_residue (x y : IntVec n) :
    phase F (dotI x (residue m y)) = phase F (dotI x y) := by
  obtain ⟨z, he⟩ := exists_residue m y
  have hh := congrArg (fun v => phase F (dotI x v)) he
  rw [dotI_add_right, dotI_smul_right, phase_add_multiple] at hh
  exact hh.symm

/-- A nontrivial character sum vanishes by translation by any element on
which the character is nontrivial. -/
private theorem character_sum (hm : 0 < m) (x : IntVec n) :
    sumOn F C.words (fun y => phase F (dotI x y)) =
      if x ∈ C.perp then natValue F C.card else F.zero := by
  by_cases hx : x ∈ C.perp
  · rw [if_pos (show x ∈ C.perp from hx), card, ← sumOn_const]
    apply sumOn_congr
    intro y hy
    exact (phase_eq_one F hm _).mpr (hx (C.mem_words.mp hy).1)
  · rw [if_neg hx]
    have hex : ∃ a ∈ C, ¬ (m : Int) ∣ dotI x a := by
      apply Classical.byContradiction
      intro h
      apply hx
      intro y hy
      exact Classical.byContradiction fun hz => h ⟨y, hy, hz⟩
    obtain ⟨a, ha, hne⟩ := hex
    apply fixed_zero F (a := phase F (dotI x a)) (fun he => hne ((phase_eq_one F hm _).mp he))
    rw [← sumOn_mul]
    have hperm := sumOn_perm F (C.translate_words hm ha) (fun y => phase F (dotI x y))
    rw [sumOn_map] at hperm
    refine Eq.trans ?_ hperm
    apply sumOn_congr
    intro y _
    rw [phase_residue, dotI_add_right, phase_add F hm]

private theorem character_sum_pairs (hm : 0 < m) :
    sumOn F D.words (fun x => sumOn F C.words (fun y => phase F (dotI x y))) =
      natValue F (C.card * (D.inter C.perp).card) := by
  simp only [character_sum F C hm, sumOn_filter]
  have hw : (D.words.filter fun x => x ∈ C.perp).Perm (D.inter C.perp).words := by
    apply (List.perm_ext_iff_of_nodup (D.words_nodup.sublist List.filter_sublist)
      (D.inter C.perp).words_nodup).mpr
    intro x
    simp only [List.mem_filter, mem_words, decide_eq_true_eq, mem_inter]
    grind
  rw [hw.length_eq]
  rfl

/-- Count a bilinear character sum in both orders. -/
theorem card_mul_card_inter_perp (hm : 0 < m) :
    C.card * (D.inter C.perp).card = D.card * (C.inter D.perp).card := by
  apply natValue_injective hm
  rw [← character_sum_pairs _ C D hm, ← character_sum_pairs _ D C hm, sumOn_swap]
  apply sumOn_congr
  intro y _
  apply sumOn_congr
  intro x _
  rw [dotI_comm]

/-- Ambient module. -/
def full (m n : Nat) : ModCode m n where
  carrier _ := True
  subgroup := ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩
  multiple_mem _ := trivial

theorem full_card (m n : Nat) : (full m n).card = m^n := by
  have he : (full m n).words = allWords m n :=
    List.filter_eq_self.mpr fun _ _ => decide_eq_true (show _ ∈ full m n from trivial)
  rw [card, he, allWords_length]

theorem inter_full_left : (full m n).inter C = C :=
  ((full m n).inter C).ext fun _ => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

private theorem card_inter_full_perp (hm : 0 < m) :
    (C.inter (full m n).perp).card = 1 := by
  have hperm : (C.inter (full m n).perp).words.Perm [zeroInt n] := by
    apply (List.perm_ext_iff_of_nodup (C.inter (full m n).perp).words_nodup (by simp)).mpr
    intro x
    rw [List.mem_singleton, mem_words]
    constructor
    · rintro ⟨⟨_, hx⟩, hr⟩
      funext i
      have hd : (m : Int) ∣ dotI x (unitInt i) := hx (y := unitInt i) trivial
      rw [dotI_unit_right, Int.dvd_iff_emod_eq_zero, Int.emod_eq_of_lt (hr i).1 (hr i).2] at hd
      exact hd
    · rintro rfl
      exact ⟨(C.inter (full m n).perp).zero_mem, fun i => by simp [zeroInt, hm]⟩
  exact hperm.length_eq

/-- The order formula includes nonfree submodules at composite moduli. -/
theorem card_mul_card_perp (hm : 0 < m) : C.card * C.perp.card = m^n := by
  have he := C.card_mul_card_inter_perp (full m n) hm
  rw [inter_full_left, full_card, card_inter_full_perp _ hm, Nat.mul_one] at he
  exact he

theorem perp_perp (hm : 0 < m) : C.perp.perp = C := by
  symm
  apply eq_of_le_of_card_le hm C.le_perp_perp
  have h₁ := C.card_mul_card_perp hm
  have h₂ := C.perp.card_mul_card_perp hm
  rw [Nat.mul_comm] at h₁
  exact Nat.le_of_eq (Nat.mul_left_cancel (C.perp.card_pos hm) (h₂.trans h₁.symm))

theorem perp_inter (hm : 0 < m) : (C.inter D).perp = C.perp.add D.perp := by
  have h := (C.perp.add D.perp).perp_perp hm
  rw [perp_add, C.perp_perp hm, D.perp_perp hm] at h
  exact h

end Counting

end FJ.Combinatorics.PartialHadamards.ModCode
