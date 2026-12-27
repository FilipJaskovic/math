import FJ.Combinatorics.PartialHadamards.AffineBasic
import FJ.Combinatorics.PartialHadamards.PairedCode
import FJ.Combinatorics.PartialHadamards.PathsChoices
import FJ.Combinatorics.PartialHadamards.ProductBound
import FJ.Combinatorics.PartialHadamards.RecoveryBasic

/-!
# Width twenty: coordinates and initial code

Coordinate zero in each half is infinity. The other nine coordinates
are three labelled triples. Choosing one marked point in each triple
sets up a local numbering starting at that point. All sums below keep
the original coordinate labels.
-/

namespace FJ.Combinatorics.PartialHadamards.Twenty

open FJ.Lattices.LongShadows

abbrev Row := IntVec 20
abbrev Code := ModCode 5 20
abbrev Mark := Fin 3 → Fin 3

theorem prime : Prime 5 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have := Nat.le_of_dvd (by decide : 0 < 5) hd
  have := Nat.pos_of_dvd_of_pos hd (by decide)
  rcases show d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 by omega with h | h | h | h | h <;>
    subst d <;> omega

theorem params : Affine.Params 5 3 10 := ⟨by decide, by decide, by decide, by decide⟩

def group (i : Fin 10) : Fin 3 := ⟨(i.val - 1) / 3, by omega⟩

def offset (i : Fin 10) : Fin 3 := ⟨(i.val - 1) % 3, by omega⟩

def slot (g j : Fin 3) : Fin 10 := ⟨1 + 3*g.val + j.val, by omega⟩

def triples : Affine.Parallel 3 10 where
  idx := group
  size := by decide

/-- The paired code from one complete class of triples. -/
def initial : Code := Paired.E 3 (Affine.full 5 [triples])

/-- The balanced row already in the initial code. -/
def old : Row := Paired.join (ones 10) (negInt (ones 10))

/-- The unmarked numbering, used when a coordinate shift is unnecessary. -/
def origin : Mark := fun _ => 0

def pos (T : Mark) (g j : Fin 3) := slot g (T g + j)

theorem pos_ne_zero (T : Mark) (g j : Fin 3) : (pos T g j).val ≠ 0 := by
  unfold pos slot
  simp

theorem group_slot (g j : Fin 3) : group (slot g j) = g := by
  apply Fin.ext
  unfold group slot
  simp only
  omega

theorem offset_slot (g j : Fin 3) : offset (slot g j) = j := by
  apply Fin.ext
  unfold offset slot
  simp only
  omega

theorem slot_group {i : Fin 10} (hi : i.val ≠ 0) : slot (group i) (offset i) = i := by
  apply Fin.ext
  unfold slot group offset
  simp only
  omega

theorem group_pos (T : Mark) (g j : Fin 3) : group (pos T g j) = g := group_slot _ _

theorem offset_pos (T : Mark) (g j : Fin 3) : offset (pos T g j) = T g + j := offset_slot _ _

theorem pos_group (T : Mark) {i : Fin 10} (hi : i.val ≠ 0) :
    pos T (group i) (offset i - T (group i)) = i := by
  unfold pos
  rw [show ∀ x y : Fin 3, x + (y - x) = y by decide, slot_group hi]

theorem cases3 (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

theorem cases10 (T : Mark) (i : Fin 10) : i = 0 ∨ ∃ g j, i = pos T g j := by
  by_cases h : i.val = 0
  · exact Or.inl (Fin.ext h)
  · exact Or.inr ⟨_, _, (pos_group T h).symm⟩

/-- Assembling a half-word from its infinity entry and three triples. -/
def fill {α : Type} (T : Mark) (h : α) (f : Fin 3 → Fin 3 → α) (i : Fin 10) : α :=
  if i.val = 0 then h else f (group i) (offset i - T (group i))

theorem fill_zero {α : Type} (T : Mark) (h : α) (f : Fin 3 → Fin 3 → α) :
    fill T h f 0 = h := rfl

theorem fill_pos {α : Type} (T : Mark) (h : α) (f : Fin 3 → Fin 3 → α) (g j : Fin 3) :
    fill T h f (pos T g j) = f g j := by
  rw [fill, if_neg (pos_ne_zero T g j), group_pos, offset_pos,
    show ∀ x y : Fin 3, x + y - x = y by decide]

theorem sum3 (x : IntVec 3) : sumFinInt x = x 0 + x 1 + x 2 := by
  change x 0 + (x 1 + (x 2 + 0)) = _
  omega

theorem sum3_rot (x : IntVec 3) (g : Fin 3) :
    sumFinInt (fun j => x (g + j)) = sumFinInt x := by
  rw [sum3, sum3]
  rcases cases3 g with h | h | h <;> subst g
  · change x 0 + x 1 + x 2 = _
    rfl
  · change x 1 + x 2 + x 0 = _
    omega
  · change x 2 + x 0 + x 1 = _
    omega

def block (x : IntVec 10) (g : Fin 3) := sumFinInt (fun j => x (slot g j))

theorem block_pos (T : Mark) (x : IntVec 10) (g : Fin 3) :
    block x g = sumFinInt (fun j => x (pos T g j)) :=
  (sum3_rot (fun j => x (slot g j)) (T g)).symm

theorem sum10 (x : IntVec 10) : sumFinInt x = x 0 + sumFinInt (block x) := by
  rw [sum3 (block x)]
  simp only [block, sum3]
  change x 0 + (x 1 + (x 2 + (x 3 + (x 4 + (x 5 + (x 6 + (x 7 + (x 8 + (x 9 + 0))))))))) =
    x 0 + (x 1 + x 2 + x 3 + (x 4 + x 5 + x 6) + (x 7 + x 8 + x 9))
  omega

theorem sum10_pos (T : Mark) (x : IntVec 10) :
    sumFinInt x = x 0 + sumFinInt (fun g => sumFinInt (fun j => x (pos T g j))) := by
  rw [sum10]
  exact congrArg (x 0 + ·) (sumFinInt_congr (fun g => block_pos T x g))

/-- The two linear forms of Appendix C on arbitrary integral lifts. -/
def u (x : Row) : IntVec 10 := fun i =>
  2 * Paired.left (ν := 10) x i - Paired.right (ν := 10) x i

def v (x : Row) : IntVec 10 := fun i =>
  2 * Paired.right (ν := 10) x i - Paired.left (ν := 10) x i

theorem u_sub_smul (x y : Row) (k : Int) (i : Fin 10) :
    u (subInt y (smulInt k x)) i = u y i - k * u x i := by
  simp only [u, Paired.left, Paired.right, subInt, smulInt]
  grind

theorem v_sub_smul (x y : Row) (k : Int) (i : Fin 10) :
    v (subInt y (smulInt k x)) i = v y i - k * v x i := by
  simp only [v, Paired.left, Paired.right, subInt, smulInt]
  grind

theorem sum_uv (x : Row) : sumFinInt (u x) + sumFinInt (v x) = sumFinInt x := by
  rw [Paired.sum_split (ν := 10)]
  unfold u v
  rw [sumFinInt_sub, sumFinInt_sub, sumFinInt_mul_left, sumFinInt_mul_left]
  omega

end FJ.Combinatorics.PartialHadamards.Twenty
