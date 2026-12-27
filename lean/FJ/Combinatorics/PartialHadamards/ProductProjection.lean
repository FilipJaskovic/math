import FJ.Combinatorics.PartialHadamards.CodeRowsBasic
import FJ.Combinatorics.PartialHadamards.SignsCongruences

/-!
# Integer projections onto orthogonal signs

Keeping the factor of the width in the projection avoids division in
Bessel's inequality and records the exact squared error.
-/

namespace FJ.Combinatorics.PartialHadamards
open FJ.Lattices.LongShadows

variable {m n : Nat} {E : ModCode m n} {F : List (IntVec n)}

/-- The linear combination of the rows of `F` with integer weights `w`. -/
def rowSum (F : List (IntVec n)) (w : IntVec n → Int) : IntVec n :=
  fun i => sumListInt (F.map fun x => w x * x i)

theorem rowSum_nil (w : IntVec n → Int) : rowSum [] w = zeroInt n := rfl

theorem rowSum_cons (x : IntVec n) (F : List (IntVec n)) (w : IntVec n → Int) :
    rowSum (x :: F) w = addInt (smulInt (w x) x) (rowSum F w) := rfl

theorem rowSum_mem (h : ∀ x ∈ F, x ∈ E) (w : IntVec n → Int) : rowSum F w ∈ E := by
  induction F with
  | nil => exact E.zero_mem
  | cons x F ih =>
    rw [rowSum_cons]
    exact E.add_mem (E.smul_mem _ (h x (by simp))) (ih fun y hy => h y (by simp [hy]))

theorem dotI_rowSum_left (F : List (IntVec n)) (w : IntVec n → Int) (a : IntVec n) :
    dotI (rowSum F w) a = sumListInt (F.map fun x => w x * dotI x a) := by
  induction F with
  | nil => exact dotI_zero_left a
  | cons x F ih => rw [rowSum_cons, dotI_add_left, dotI_smul_left, ih]; rfl

theorem dotI_rowSum_right (a : IntVec n) (F : List (IntVec n)) (w : IntVec n → Int) :
    dotI a (rowSum F w) = sumListInt (F.map fun x => w x * dotI a x) := by
  rw [dotI_comm, dotI_rowSum_left]
  exact sumListInt_map_congr F fun _ _ => by rw [dotI_comm]

/-- The squared length of the list of inner products with the rows. -/
def rowEnergy (F : List (IntVec n)) (a : IntVec n) : Int :=
  sumListInt (F.map fun x => dotI x a * dotI x a)

/-- The product of the entries in column `i`, with the row signs as given. -/
def rowProduct (F : List (IntVec n)) : IntVec n := fun i => (F.map (· i)).prod

def ConstantProduct (F : List (IntVec n)) : Prop :=
  ∀ i j, rowProduct F i = rowProduct F j

namespace RowProduct

theorem sign_prod {v : List Int} (h : ∀ x ∈ v, x = 1 ∨ x = -1) :
    v.prod = 1 ∨ v.prod = -1 := by
  induction v with
  | nil => exact Or.inl rfl
  | cons x v ih =>
    rw [List.prod_cons]
    rcases h x (by simp) with rfl | rfl <;>
      rcases ih (fun y hy => h y (by simp [hy])) with he | he <;> simp [he]

/-- For a column of signs, its product determines its sum modulo four. -/
theorem sum_mod_four {v : List Int} (h : ∀ x ∈ v, x = 1 ∨ x = -1) :
    sumListInt v % 4 = ((v.length : Int) - 1 + v.prod) % 4 := by
  induction v with
  | nil => decide
  | cons x v ih =>
    have hv : ∀ y ∈ v, y = 1 ∨ y = -1 := fun y hy => h y (by simp [hy])
    have := ih hv
    rw [List.prod_cons, sumListInt_cons, List.length_cons]
    rcases h x (by simp) with rfl | rfl <;>
      rcases sign_prod hv with he | he <;> simp only [he] at * <;> omega

theorem prod_mul {α : Type} (l : List α) (f g : α → Int) :
    (l.map fun x => f x * g x).prod = (l.map f).prod * (l.map g).prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    rw [Int.mul_assoc, Int.mul_left_comm (g x), Int.mul_assoc]

theorem sign_mul {x y : Int} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    x*y = 1 ∨ x*y = -1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

theorem sign_sq {x : Int} (hx : x = 1 ∨ x = -1) : x*x = 1 := by
  rcases hx with rfl | rfl <;> decide

theorem sign_weight_prod {w : IntVec n → Int} (hw : ∀ x ∈ F, w x = 1 ∨ w x = -1) :
    (F.map w).prod = 1 ∨ (F.map w).prod = -1 := by
  apply sign_prod
  intro z hz
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
  exact hw x hx

theorem sign (hs : ∀ x ∈ F, IsSign x) : IsSign (rowProduct F) :=
  fun i => sign_weight_prod (w := (· i)) (fun x hx => hs x hx i)

theorem rowSum_mod_four (hs : ∀ x ∈ F, IsSign x) {w : IntVec n → Int}
    (hw : ∀ x ∈ F, w x = 1 ∨ w x = -1) (i : Fin n) :
    rowSum F w i % 4 =
      ((F.length : Int) - 1 + (F.map w).prod * rowProduct F i) % 4 := by
  have h : ∀ z ∈ F.map (fun x => w x * x i), z = 1 ∨ z = -1 := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    exact sign_mul (hw x hx) (hs x hx i)
  simpa only [rowSum, List.length_map, prod_mul F w (· i), rowProduct] using sum_mod_four h

end RowProduct

namespace IsPartialHadamard

variable {a x : IntVec n} {w : IntVec n → Int}

theorem dot_rowSum (hF : IsPartialHadamard F) (hn : 0 < n) (hx : x ∈ F)
    (w : IntVec n → Int) : dotI x (rowSum F w) = n * w x := by
  classical
  rw [dotI_rowSum_right]
  rw [sumListInt_map_congr F (g := fun y => if y = x then n * w y else 0) (fun y hy => by
    by_cases h : y = x
    · subst y; rw [if_pos rfl, (hF.sign _ hx).dot_self, Int.mul_comm]
    · rw [if_neg h, hF.orth_of_ne hx hy (Ne.symm h), Int.mul_zero])]
  rw [sumListInt_map_single F (hF.nodup hn) x (fun y => n * w y), if_pos hx]

theorem rowSum_sq (hF : IsPartialHadamard F) (hn : 0 < n) (w : IntVec n → Int) :
    dotI (rowSum F w) (rowSum F w) = n * sumListInt (F.map fun x => w x * w x) := by
  rw [dotI_rowSum_left, ← sumListInt_map_mul_left]
  apply sumListInt_map_congr
  intro x hx
  rw [hF.dot_rowSum hn hx, Int.mul_left_comm]

theorem rowSum_sign_sq (hF : IsPartialHadamard F) (hn : 0 < n)
    (hw : ∀ x ∈ F, w x = 1 ∨ w x = -1) :
    dotI (rowSum F w) (rowSum F w) = (n : Int) * F.length := by
  rw [hF.rowSum_sq hn]
  congr 1
  clear hF
  induction F with
  | nil => rfl
  | cons x F ih =>
    rw [List.map_cons, sumListInt_cons, RowProduct.sign_sq (hw x (by simp)),
      ih (fun y hy => hw y (by simp [hy])), List.length_cons]
    omega

/-- Bessel's identity with the projection multiplied by the width. -/
theorem projection_error (hF : IsPartialHadamard F) (hn : 0 < n) (a : IntVec n) :
    let z := subInt (smulInt (n : Int) a) (rowSum F fun x => dotI x a)
    dotI z z = n * (n * dotI a a - rowEnergy F a) := by
  dsimp only
  rw [dotI_sub_left, dotI_sub_right, dotI_sub_right, dotI_smul_left, dotI_smul_right,
    dotI_smul_left, dotI_smul_right, dotI_comm a (rowSum _ _), dotI_rowSum_left, hF.rowSum_sq hn]
  unfold rowEnergy
  grind

/-- Ordinary Bessel inequality for integer sign rows. -/
theorem bessel (hF : IsPartialHadamard F) (hn : 0 < n) (a : IntVec n) :
    rowEnergy F a ≤ n * dotI a a := by
  let z := subInt (smulInt (n : Int) a) (rowSum F fun x => dotI x a)
  have hz : 0 ≤ dotI z z := by rw [dotI_std]; exact (IntLattice.stdLattice n).normI_nonneg z
  rw [show dotI z z = _ from hF.projection_error hn a] at hz
  have := Int.le_of_mul_le_mul_left (show (n : Int) * 0 ≤ n * (n * dotI a a - rowEnergy F a) by
    rw [Int.mul_zero]; exact hz)
    (show (0 : Int) < n by omega)
  omega

end IsPartialHadamard

namespace ModCode

/-- Each row pairing of an odd lift is a nonzero odd multiple of the modulus. -/
theorem IsOddLift.odd_pairing {a x : IntVec n} (ha : E.IsOddLift a)
    (hE : E.IsIsotropic) (hx : IsSign x) (hxe : x ∈ E) :
    ∃ k : Int, k % 2 = 1 ∧ dotI x a = m * k := by
  obtain ⟨k, hk⟩ := hE.orth hxe ha.1
  have hp := hx.dot_mod_two a
  rw [hk, ha.2, Int.mul_emod] at hp
  rcases show k % 2 = 0 ∨ k % 2 = 1 by omega with he | he
  · rw [he, Int.mul_zero] at hp; contradiction
  · exact ⟨k, he, hk⟩

theorem IsOddLift.rowEnergy_ge {a : IntVec n} (ha : E.IsOddLift a)
    (hE : E.IsIsotropic) (hs : ∀ x ∈ F, IsSign x) (hmem : ∀ x ∈ F, x ∈ E) :
    (F.length : Int) * (m * (m : Int)) ≤ rowEnergy F a := by
  induction F with
  | nil => simp [rowEnergy]
  | cons x F ih =>
    obtain ⟨k, hk, hpair⟩ := ha.odd_pairing hE (hs x (by simp)) (hmem x (by simp))
    have hsq : (m : Int) * m ≤ dotI x a * dotI x a := by
      have hk1 := int_sq_pos (show k ≠ 0 by omega)
      have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ k*k by omega) (int_sq_nonneg (m : Int))
      rw [hpair]
      grind
    have hrest := ih (fun y hy => hs y (by simp [hy])) (fun y hy => hmem y (by simp [hy]))
    change _ ≤ dotI x a * dotI x a + rowEnergy F a
    rw [List.length_cons, Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
    omega

end ModCode

/-- Inequality (2.2), valid for every chosen family of orthogonal signs
in an isotropic code, without an all-ones hypothesis. -/
theorem IsPartialHadamard.bessel_odd (hF : IsPartialHadamard F) (hn : 0 < n)
    (hE : E.IsIsotropic) (hmem : ∀ x ∈ F, x ∈ E) {a : IntVec n} (ha : E.IsOddLift a) :
    (F.length : Int) * (m * (m : Int)) ≤ rowEnergy F a ∧ rowEnergy F a ≤ n * dotI a a :=
  ⟨ha.rowEnergy_ge hE hF.sign hmem, hF.bessel hn a⟩

end FJ.Combinatorics.PartialHadamards
