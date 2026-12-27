import FJ.Combinatorics.PartialHadamards.CodeBasic

/-!
# Paired coordinates over an odd modulus

For a square root of `-1` modulo `m`, use the two integral linear maps
`x - r y` and `x + r y`. They are unit multiples of the paper's coordinates
`u = A + r B` and `v = A - r B`, respectively. This keeps the code linear on
all integer lifts, including lifts of unequal parity.
-/

namespace FJ.Combinatorics.PartialHadamards.Paired

open FJ.Lattices.LongShadows

variable {m r ν : Nat}

structure Root (m r : Nat) : Prop where
  odd : m % 2 = 1
  sq : (m : Int) ∣ (r : Int) * r + 1

theorem Root.pos (h : Root m r) : 0 < m := by have := h.odd; omega

theorem root_of_square (ho : r % 2 = 1) (hm : m + m = r * r + 1) : Root m r := by
  constructor
  · have hs : (r * r) % 4 = 1 := by
      rw [Nat.mul_mod]
      rcases show r % 4 = 1 ∨ r % 4 = 3 by omega with h | h <;> rw [h] <;> decide
    omega
  · refine ⟨2, ?_⟩
    have h := congrArg (fun k : Nat => (k : Int)) hm
    simp only [Int.natCast_add, Int.natCast_mul, Int.cast_ofNat_Int] at h
    omega

theorem modulus_ge_three (hr : 3 ≤ r) (hm : m + m = r * r + 1) : 3 ≤ m := by
  have := Nat.mul_le_mul hr hr
  omega

/-- Concatenation of the two halves, in their original order. -/
def join (x y : IntVec ν) : IntVec (ν + ν) := Fin.addCases x y

def left (p : IntVec (ν + ν)) : IntVec ν := fun i => p (i.castAdd ν)

def right (p : IntVec (ν + ν)) : IntVec ν := fun i => p (Fin.natAdd ν i)

@[simp] theorem left_join (x y : IntVec ν) : left (join x y) = x :=
  funext fun _ => Fin.addCases_left (motive := fun _ => Int) (left := x) (right := y) _

@[simp] theorem right_join (x y : IntVec ν) : right (join x y) = y :=
  funext fun _ => Fin.addCases_right (motive := fun _ => Int) (left := x) (right := y) _

@[simp] theorem join_left_right (p : IntVec (ν + ν)) : join (left p) (right p) = p := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact Fin.addCases_left _
  · exact Fin.addCases_right _

theorem join_inj {x y x' y' : IntVec ν} (h : join x y = join x' y') : x = x' ∧ y = y' := by
  have hl := congrArg left h
  have hr := congrArg right h
  simpa only [left_join, right_join] using And.intro hl hr

theorem dot_split (p q : IntVec (ν + ν)) :
    dotI p q = dotI (left p) (left q) + dotI (right p) (right q) :=
  IntLattice.sumFinInt_split _

theorem dot_join (x y x' y' : IntVec ν) :
    dotI (join x y) (join x' y') = dotI x x' + dotI y y' := by
  rw [dot_split, left_join, left_join, right_join, right_join]

theorem sum_split (p : IntVec (ν + ν)) :
    sumFinInt p = sumFinInt (left p) + sumFinInt (right p) :=
  IntLattice.sumFinInt_split _

theorem sum_join (x y : IntVec ν) :
    sumFinInt (join x y) = sumFinInt x + sumFinInt y := by
  rw [sum_split, left_join, right_join]

def readU (r : Nat) (p : IntVec (ν + ν)) : IntVec ν :=
  subInt (left p) (smulInt r (right p))

def readV (r : Nat) (p : IntVec (ν + ν)) : IntVec ν :=
  addInt (left p) (smulInt r (right p))

theorem readU_add (p q : IntVec (ν + ν)) :
    readU r (addInt p q) = addInt (readU r p) (readU r q) := by
  funext i
  simp only [readU, left, right, addInt, subInt, smulInt, Int.mul_add]
  omega

theorem readV_add (p q : IntVec (ν + ν)) :
    readV r (addInt p q) = addInt (readV r p) (readV r q) := by
  funext i
  simp only [readV, left, right, addInt, smulInt, Int.mul_add]
  omega

theorem readU_neg (p : IntVec (ν + ν)) : readU r (negInt p) = negInt (readU r p) := by
  funext i
  simp only [readU, left, right, negInt, subInt, smulInt, Int.mul_neg]
  omega

theorem readV_neg (p : IntVec (ν + ν)) : readV r (negInt p) = negInt (readV r p) := by
  funext i
  simp only [readV, left, right, negInt, addInt, smulInt, Int.mul_neg]
  omega

theorem readU_sub (p q : IntVec (ν + ν)) :
    readU r (subInt p q) = subInt (readU r p) (readU r q) := by
  funext i
  simp only [readU, left, right, subInt, smulInt, Int.mul_sub]
  omega

theorem readV_sub (p q : IntVec (ν + ν)) :
    readV r (subInt p q) = subInt (readV r p) (readV r q) := by
  funext i
  simp only [readV, left, right, addInt, subInt, smulInt, Int.mul_sub]
  omega

theorem readU_smul (a : Int) (p : IntVec (ν + ν)) :
    readU r (smulInt a p) = smulInt a (readU r p) := by
  funext i
  simp only [readU, left, right, smulInt, subInt]
  grind

theorem readV_smul (a : Int) (p : IntVec (ν + ν)) :
    readV r (smulInt a p) = smulInt a (readV r p) := by
  funext i
  simp only [readV, left, right, smulInt, addInt]
  grind

/-- For any half-code `U`, pair `U` with its orthogonal complement. -/
def E (r : Nat) (U : ModCode m ν) : ModCode m (ν + ν) where
  carrier p := readU r p ∈ U ∧ readV r p ∈ U.perp
  subgroup := {
    zero_mem := by
      have hu : readU r (zeroInt (ν + ν)) = zeroInt ν := by
        funext i; simp [readU, left, right, smulInt, subInt, zeroInt]
      have hv : readV r (zeroInt (ν + ν)) = zeroInt ν := by
        funext i; simp [readV, left, right, smulInt, addInt, zeroInt]
      rw [hu, hv]
      exact ⟨U.zero_mem, U.perp.zero_mem⟩
    add_mem := by
      intro p q hp hq
      rw [readU_add, readV_add]
      exact ⟨U.add_mem hp.1 hq.1, U.perp.add_mem hp.2 hq.2⟩
    neg_mem := by
      intro p hp
      rw [readU_neg, readV_neg]
      exact ⟨U.neg_mem hp.1, U.perp.neg_mem hp.2⟩ }
  multiple_mem p := by
    rw [readU_smul, readV_smul]
    exact ⟨U.multiple_mem _, U.perp.multiple_mem _⟩

theorem mem_E {U : ModCode m ν} {p : IntVec (ν + ν)} :
    p ∈ E r U ↔ readU r p ∈ U ∧ readV r p ∈ U.perp := Iff.rfl

/-- Real and imaginary coordinates of one fourth root of unity. -/
def Letter (a b : Int) : Prop :=
  (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = -1)

def u (r : Nat) (z : IntVec ν × IntVec ν) : IntVec ν := addInt z.1 (smulInt r z.2)

def v (r : Nat) (z : IntVec ν × IntVec ν) : IntVec ν := subInt z.1 (smulInt r z.2)

/-- A nonconstant word, normalized at the zeroth coordinate. -/
structure Word (r : Nat) (U : ModCode m ν) (z : IntVec ν × IntVec ν) : Prop where
  letter : ∀ i, Letter (z.1 i) (z.2 i)
  norm : ∀ i, i.val = 0 → z.1 i = 1 ∧ z.2 i = 0
  sumA : sumFinInt z.1 = 0
  sumB : sumFinInt z.2 = 0
  memU : u r z ∈ U
  memV : v r z ∈ U.perp

/-- The two real signs at a coordinate are `A+B` and `A-B`. -/
def realRow (z : IntVec ν × IntVec ν) : IntVec (ν + ν) :=
  join (addInt z.1 z.2) (subInt z.1 z.2)

/-- Multiplication of the word by `i`. -/
def turn (z : IntVec ν × IntVec ν) : IntVec ν × IntVec ν := (negInt z.2, z.1)

end FJ.Combinatorics.PartialHadamards.Paired
