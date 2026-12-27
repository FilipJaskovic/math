import FJ.Combinatorics.PartialHadamards.PaleyBasic

/-!
# Three coordinates of the relative quotient

The first three replacement rows will distinguish the cosets of the
Paley code modulo the five-line code.
-/

namespace FJ.Combinatorics.PartialHadamards.Paley

open FJ.Lattices.LongShadows

/-- Least nonnegative representative, as an element of `Fin 7`. -/
def mod7 (a : Int) : Fin 7 := ⟨(a % 7).toNat, by omega⟩

theorem mod7_val (a : Int) : ((mod7 a).val : Int) = a % 7 := by
  unfold mod7; simp only; omega

theorem mod7_eq {a b : Int} : mod7 a = mod7 b ↔ (a - b) % 7 = 0 := by
  rw [Fin.ext_iff, ← Int.ofNat_inj, mod7_val, mod7_val,
    Int.emod_eq_emod_iff_emod_sub_eq_zero]

theorem mod7_zero {a : Int} : mod7 a = 0 ↔ a % 7 = 0 := by
  rw [Fin.ext_iff, ← Int.ofNat_inj, mod7_val]; rfl

theorem mod7_add (a b : Int) : mod7 (a + b) = mod7 a + mod7 b := by
  rw [Fin.ext_iff, ← Int.ofNat_inj, mod7_val, Fin.val_add, Int.natCast_emod,
    Int.natCast_add, mod7_val, mod7_val]
  exact Int.add_emod _ _ _

theorem mod7_mul (a b : Int) : mod7 (a * b) = mod7 a * mod7 b := by
  rw [Fin.ext_iff, ← Int.ofNat_inj, mod7_val, Fin.val_mul, Int.natCast_emod,
    Int.natCast_mul, mod7_val, mod7_val]
  exact Int.mul_emod _ _ _

theorem mod7_cast (a : Int) : mod7 a = (Fin.intCast a : Fin 7) := by
  unfold Fin.intCast; rw [Fin.ext_iff]
  split <;> simp [mod7, Fin.ofNat, Fin.neg_def] <;> omega

/-- The first three entries of `Rx` modulo seven. -/
def Ω (x : IntVec 28) (i : Fin 3) : Fin 7 :=
  mod7 (dotI x (R ⟨i.val, by omega⟩))

theorem Ω_add (x y : IntVec 28) : Ω (addInt x y) = fun i => Ω x i + Ω y i := by
  funext i; rw [Ω, dotI_add_left, mod7_add]; rfl

theorem Ω_smul (t : Int) (x : IntVec 28) : Ω (smulInt t x) = fun i => (Fin.intCast t : Fin 7) * Ω x i := by
  funext i; rw [Ω, dotI_smul_left, mod7_mul, mod7_cast t]; rfl

theorem Ω_zero : Ω (zeroInt 28) = fun _ => 0 := by
  funext i; rw [Ω, dotI_zero_left]; rfl

theorem Ω_eq_zero_iff (x y : IntVec 28) :
    Ω x = Ω y ↔ Ω (subInt x y) = fun _ => 0 := by
  rw [funext_iff, funext_iff (f := Ω (subInt x y))]
  simp only [Ω, mod7_eq, mod7_zero, dotI_sub_left]

end FJ.Combinatorics.PartialHadamards.Paley
