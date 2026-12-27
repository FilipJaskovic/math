import FJ.Combinatorics.PartialHadamards.FiniteFieldFrobenius
import FJ.Combinatorics.PartialHadamards.FiniteFieldSplitting

/-!
# Finite fields of prime power order

Split `X^r - X` in a finite extension of the prime field. Its derivative
is `-1`, so we obtain exactly `r` distinct roots. Iterated Frobenius
shows that the list of roots is a subfield. Indexing the list by `Fin r`
gives the operations used to construct the affine classes.
-/
namespace FJ.Combinatorics.PartialHadamards

open FJ.Lattices.LongShadows

namespace FieldOps

variable {α β : Type} {p n r : Nat} (F : FieldOps α)

private theorem eval_monomial (x : α) (n : Nat) :
    F.eval (List.replicate n F.zero) x = F.pow x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, eval, F.zero_add, ih, F.pow_succ]

private theorem derivative_monomial (x : α) (n : Nat) :
    F.mul x (F.derivative (List.replicate n F.zero) x) = F.mul (F.nat n) (F.pow x n) := by
  induction n with
  | zero => rw [F.nat_zero, F.zero_mul]; exact F.mul_zero _
  | succ n ih =>
    rw [List.replicate_succ, derivative, eval_monomial, ih, nat, F.pow_succ,
      F.mul_add, F.add_mul, F.one_mul, F.mul_left_comm x, F.add_comm]

/-- The non-leading coefficients of `X^r - X` for `r ≥ 2`. -/
private def fixedPoly (r : Nat) : List α :=
  F.zero :: F.neg F.one :: List.replicate (r-2) F.zero

private theorem fixed_length (hr : 1 < r) : (fixedPoly F r).length = r := by
  simp only [fixedPoly, List.length_cons, List.length_replicate]
  omega

private theorem fixed_eval (hr : 1 < r) (x : α) :
    F.eval (fixedPoly F r) x = F.zero ↔ F.pow x r = x := by
  have he : F.eval (fixedPoly F r) x = F.sub (F.pow x r) x := by
    rw [fixedPoly, eval, F.zero_add, eval, eval_monomial, F.mul_add, F.mul_neg, F.mul_one,
      F.add_comm, sub, ← F.pow_succ, ← F.pow_succ, show r - 2 + 1 + 1 = r by omega]
  rw [he, F.sub_eq_zero_iff]

private theorem fixed_derivative (hr : 1 < r) (hchar : F.nat r = F.zero) (x : α) :
    F.derivative (fixedPoly F r) x ≠ F.zero := by
  let k := r-2
  have he : k+1+1 = r := by unfold k; omega
  have hd : F.mul x (F.derivative (F.neg F.one :: List.replicate k F.zero) x) =
      F.mul (F.nat (k+1)) (F.pow x (k+1)) := by
    have hh := F.derivative_monomial x (k+1)
    rw [List.replicate_succ] at hh
    exact hh
  have hv : F.derivative (fixedPoly F r) x = F.neg F.one := by
    rw [fixedPoly, derivative, hd, eval, eval_monomial, ← F.pow_succ, F.add_assoc]
    change F.add (F.neg F.one) (F.add (F.pow x (k+1)) _) = _
    have hm : F.mul (F.nat (k+1+1)) (F.pow x (k+1)) =
        F.add (F.mul (F.nat (k+1)) (F.pow x (k+1))) (F.pow x (k+1)) := by
      rw [nat, F.add_mul, F.one_mul]
    rw [F.add_comm (F.pow x (k+1)), ← hm, he, hchar, F.zero_mul, F.add_zero]
  intro hz
  have h := F.add_neg_cancel F.one
  rw [← hv, hz, F.add_zero] at h
  exact F.zero_ne_one h.symm

private theorem fixed_map {F : FieldOps α} {G : FieldOps β} (f : F.Hom G) (r : Nat) :
    (fixedPoly F r).map f.map = fixedPoly G r := by
  simp [fixedPoly, f.zero, f.neg, f.one]

/-- Closure of a list under the operations of the ambient field. -/
structure Subfield (l : List α) : Prop where
  zero : F.zero ∈ l
  one : F.one ∈ l
  add : ∀ a ∈ l, ∀ b ∈ l, F.add a b ∈ l
  neg : ∀ a ∈ l, F.neg a ∈ l
  mul : ∀ a ∈ l, ∀ b ∈ l, F.mul a b ∈ l
  inv : ∀ a ∈ l, F.inv a ∈ l

private theorem index_injective {l : List α} (hl : l.Nodup) {i j : Fin l.length}
    (h : l.get i = l.get j) : i = j := by
  apply Fin.ext
  apply (List.getElem?_inj i.isLt hl).mp
  rw [List.getElem?_eq_getElem i.isLt, List.getElem?_eq_getElem j.isLt]
  exact congrArg some h

/-- Transport the restricted operations to the positions in the list. -/
theorem Subfield.indexed {F : FieldOps α} {l : List α} (h : F.Subfield l) (hn : l.Nodup) :
    Nonempty (FieldOps (Fin l.length)) := by
  let pos := fun a (ha : a ∈ l) => Classical.choose (List.get_of_mem ha)
  have he (a : α) (ha : a ∈ l) : l.get (pos a ha) = a :=
    Classical.choose_spec (List.get_of_mem ha)
  let zero := pos F.zero h.zero
  let one := pos F.one h.one
  let add := fun i j => pos _ (h.add _ (l.get_mem i) _ (l.get_mem j))
  let neg := fun i => pos _ (h.neg _ (l.get_mem i))
  let mul := fun i j => pos _ (h.mul _ (l.get_mem i) _ (l.get_mem j))
  have hz : l.get zero = F.zero := he _ h.zero
  have ho : l.get one = F.one := he _ h.one
  have ha (i j) : l.get (add i j) = F.add (l.get i) (l.get j) :=
    he _ (h.add _ (l.get_mem i) _ (l.get_mem j))
  have hg (i) : l.get (neg i) = F.neg (l.get i) := he _ (h.neg _ (l.get_mem i))
  have hm (i j) : l.get (mul i j) = F.mul (l.get i) (l.get j) :=
    he _ (h.mul _ (l.get_mem i) _ (l.get_mem j))
  refine ⟨⟨zero, one, add, neg, mul, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro a; apply index_injective hn; rw [ha, hz, F.add_zero]
  · intro a b; apply index_injective hn; rw [ha, ha, F.add_comm]
  · intro a b c; apply index_injective hn; simp only [ha, F.add_assoc]
  · intro a; apply index_injective hn; rw [ha, hg, hz, F.add_neg_cancel]
  · intro a; apply index_injective hn; rw [hm, ho, F.mul_one]
  · intro a b; apply index_injective hn; rw [hm, hm, F.mul_comm]
  · intro a b c; apply index_injective hn; simp only [hm, F.mul_assoc]
  · intro a b c; apply index_injective hn; simp only [ha, hm, F.mul_add]
  · intro hne
    exact F.zero_ne_one (hz.symm.trans ((congrArg l.get hne).trans ho))
  · intro a hne
    have hn' : l.get a ≠ F.zero := fun e => hne (index_injective hn (e.trans hz.symm))
    refine ⟨pos _ (h.inv _ (l.get_mem a)), index_injective hn ?_⟩
    rw [hm, he _ (h.inv _ (l.get_mem a)), ho, F.mul_inv_cancel hn']

theorem fixed_subfield (hp : Prime p) (hchar : F.nat p = F.zero) {l : List α}
    (hl : ∀ x, x ∈ l ↔ F.pow x (p^n) = x) : F.Subfield l := by
  have hpos : 0 < p^n := Nat.pow_pos (Nat.lt_trans (by decide) hp.1)
  refine ⟨(hl _).mpr (F.zero_pow hpos), (hl _).mpr (F.one_pow _), ?_, ?_, ?_, ?_⟩
  · intro a ha b hb
    rw [hl, F.frobenius hp hchar, (hl a).mp ha, (hl b).mp hb]
  · intro a ha
    rw [hl]
    have h := F.frobenius hp hchar a (F.neg a) n
    rw [F.add_neg_cancel, F.zero_pow hpos, (hl a).mp ha] at h
    exact F.add_left_cancel (h.symm.trans (F.add_neg_cancel _).symm)
  · intro a ha b hb
    rw [hl, F.mul_pow, (hl a).mp ha, (hl b).mp hb]
  · intro a ha
    rw [hl]
    by_cases hz : a = F.zero
    · rw [hz, F.inv_zero, F.zero_pow hpos]
    have h := F.mul_pow a (F.inv a) (p^n)
    rw [F.mul_inv_cancel hz, F.one_pow, (hl a).mp ha] at h
    exact F.mul_left_cancel hz (h.symm.trans (F.mul_inv_cancel hz).symm)

theorem primePower (hp : Prime p) (hn : 0 < n) :
    Nonempty (FieldOps (Fin (p^n))) := by
  have hr := Nat.one_lt_pow (Nat.ne_of_gt hn) hp.1
  let P := primeField hp
  have hfin : Listed (Fin p) := ⟨List.finRange p, List.mem_finRange⟩
  obtain ⟨β, G, f, roots, _, hs⟩ := P.split hfin (fixedPoly P (p^n))
  rw [fixed_map] at hs
  have hchar : G.nat p = G.zero := by rw [← f.nat, primeField_nat hp, f.zero]
  have hdiv : p ∣ p^n := by
    cases n with
    | zero => omega
    | succ k => rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _
  have hn' := hs.distinct (fun x _ => G.fixed_derivative hr (G.nat_of_dvd hchar hdiv) x)
  have hlen := hs.length.trans (G.fixed_length hr)
  have hfield := G.fixed_subfield hp hchar
    (n := n) (l := roots) (fun x => (hs.mem x).trans (G.fixed_eval hr x))
  rw [← hlen]
  exact hfield.indexed hn'

end FieldOps

/-- Every prime power occurs as the number of elements of a field. -/
theorem finiteField {r p n : Nat} (hp : Prime p) (hn : 0 < n) (hr : r = p^n) :
    Nonempty (FieldOps (Fin r)) := hr.symm ▸ FieldOps.primePower hp hn

end FJ.Combinatorics.PartialHadamards
