import FJ.Combinatorics.PartialHadamards.TwentyCode

/-!
# Four letters for normalized sign pairs

We label the four letters by the nonzero residues of `u = 2x - y`.
In order these are `1, -i, i, -1`. The two integer components recover
the real signs and the conjugate letter gives the residue of `v`.
-/

namespace FJ.Combinatorics.PartialHadamards.Twenty

open FJ.Lattices.LongShadows

abbrev Word := Fin 10 → Nat
abbrev Tri := Nat × Nat × Nat

def letters : List Nat := [1, 2, 3, 4]
def all5 : List Nat := [0, 1, 2, 3, 4]

theorem mem_letters {s : Nat} : s ∈ letters ↔ 0 < s ∧ s < 5 := by
  simp [letters]; omega

theorem mem_all5 {s : Nat} : s ∈ all5 ↔ s < 5 := by
  simp [all5]; omega

def Legal (z : Word) : Prop := ∀ i, z i ∈ letters

def A (s : Nat) : Int := if s = 1 then 1 else if s = 4 then -1 else 0
def B (s : Nat) : Int := if s = 3 then 1 else if s = 2 then -1 else 0
def conj (s : Nat) : Nat := if s = 2 then 3 else if s = 3 then 2 else s

def decode (z : Word) : Row := Paired.join (fun i => A (z i) + B (z i))
  (fun i => A (z i) - B (z i))

def read (x : Row) : Word := fun i => (u x i % 5).toNat

theorem decode_left (z : Word) : Paired.left (ν := 10) (decode z) =
    (fun i => A (z i) + B (z i)) := Paired.left_join _ _

theorem decode_right (z : Word) : Paired.right (ν := 10) (decode z) =
    (fun i => A (z i) - B (z i)) := Paired.right_join _ _

theorem decode_u (z : Word) (i : Fin 10) : u (decode z) i = A (z i) + 3*B (z i) := by
  rw [u, decode_left, decode_right]
  dsimp only
  omega

theorem decode_v (z : Word) (i : Fin 10) : v (decode z) i = A (z i) - 3*B (z i) := by
  rw [v, decode_left, decode_right]
  dsimp only
  omega

theorem left_right_sign {x : Row} (hx : IsSign x) (i : Fin 10) :
    (Paired.left (ν := 10) x i = 1 ∨ Paired.left (ν := 10) x i = -1) ∧
    (Paired.right (ν := 10) x i = 1 ∨ Paired.right (ν := 10) x i = -1) :=
  ⟨hx _, hx _⟩

theorem read_legal {x : Row} (hx : IsSign x) : Legal (read x) := by
  intro i
  have := left_right_sign hx i
  rw [mem_letters, read, u]
  omega

theorem decode_read {x : Row} (hx : IsSign x) : decode (read x) = x := by
  apply Eq.trans _ (Paired.join_left_right (ν := 10) x)
  unfold decode
  congr 1 <;> funext i <;> obtain ⟨hl, hr⟩ := left_right_sign hx i <;>
    rcases hl with h | h <;> rcases hr with k | k <;> rw [read, u, h, k] <;> decide

theorem read_decode {z : Word} (hz : Legal z) : read (decode z) = z := by
  funext i
  rw [read, decode_u]
  have hi := hz i
  simp [letters] at hi
  rcases hi with h | h | h | h <;> rw [h] <;> decide

theorem decode_sign {z : Word} (hz : Legal z) : IsSign (decode z) := by
  intro i
  change Fin (10 + 10) at i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · change Paired.left (ν := 10) (decode z) j = 1 ∨ Paired.left (ν := 10) (decode z) j = -1
    rw [decode_left]
    dsimp only
    have hj := hz j
    simp [letters] at hj
    rcases hj with h | h | h | h <;> rw [h] <;> decide
  · change Paired.right (ν := 10) (decode z) j = 1 ∨ Paired.right (ν := 10) (decode z) j = -1
    rw [decode_right]
    dsimp only
    have hj := hz j
    simp [letters] at hj
    rcases hj with h | h | h | h <;> rw [h] <;> decide

theorem decode_inj {x y : Word} (hx : Legal x) (hy : Legal y) (h : decode x = decode y) :
    x = y := by rw [← read_decode hx, ← read_decode hy, h]

theorem decode_u_mod {z : Word} (hz : Legal z) (i : Fin 10) :
    5 ∣ u (decode z) i - (z i : Int) := by
  have hi := congrFun (read_decode hz) i
  unfold read at hi
  omega

theorem decode_v_mod {z : Word} (hz : Legal z) (i : Fin 10) :
    5 ∣ v (decode z) i - (conj (z i) : Int) := by
  rw [decode_v]
  have hi := hz i
  simp [letters] at hi
  rcases hi with h | h | h | h <;> rw [h] <;> decide

theorem decode_sum (z : Word) : sumFinInt (decode z) = 2 * sumFinInt (fun i => A (z i)) := by
  rw [Paired.sum_split (ν := 10), decode_left, decode_right, sumFinInt_add, sumFinInt_sub]
  omega

theorem decode_old (z : Word) : dotI old (decode z) = 2 * sumFinInt (fun i => B (z i)) := by
  rw [old_dot, decode_left, decode_right, sumFinInt_add, sumFinInt_sub]
  omega

theorem decode_dot (z w : Word) :
    dotI (decode z) (decode w) =
    2 * sumFinInt (fun i => A (z i)*A (w i) + B (z i)*B (w i)) := by
  rw [Paired.dot_split (ν := 10), decode_left, decode_left, decode_right, decode_right,
    dotI, dotI, ← sumFinInt_add, ← sumFinInt_mul_left]
  apply sumFinInt_congr
  intro i
  grind

/-- All balanced rows with first entry positive, including the old balanced row. -/
structure Balanced (x : Row) : Prop where
  sign : IsSign x
  norm : Normalized x
  sum : sumFinInt x = 0

/-- A word of a normalized balanced row. -/
structure Valid (z : Word) : Prop where
  legal : Legal z
  head : z 0 = 1 ∨ z 0 = 3
  sum : sumFinInt (fun i => A (z i)) = 0

theorem balanced_iff {z : Word} (hz : Legal z) : Balanced (decode z) ↔ Valid z := by
  have hn : Normalized (decode z) ↔ z 0 = 1 ∨ z 0 = 3 := by
    have hh := hz 0
    simp [letters] at hh
    have he : decode z 0 = A (z 0) + B (z 0) := congrFun (decode_left z) 0
    constructor
    · intro h
      rw [h _ rfl] at he
      rcases hh with hh | hh | hh | hh <;> rw [hh] at he ⊢ <;> try decide
      all_goals contradiction
    · intro h i hi
      rw [show i = 0 from Fin.ext hi, he]
      rcases h with h | h <;> rw [h] <;> decide
  constructor
  · rintro ⟨_, h, hs⟩
    rw [decode_sum] at hs
    exact ⟨hz, hn.mp h, by omega⟩
  · rintro ⟨_, h, hs⟩
    exact ⟨decode_sign hz, hn.mpr h, by rw [decode_sum, hs, Int.mul_zero]⟩

theorem Balanced.valid {x : Row} (hx : Balanced x) : Valid (read x) :=
  (balanced_iff (read_legal hx.sign)).mp (by rwa [decode_read hx.sign])

theorem Valid.balanced {z : Word} (hz : Valid z) : Balanced (decode z) :=
  (balanced_iff hz.legal).mpr hz

theorem Balanced.mem_rows_iff {x : Row} {E : Code} (hx : Balanced x) :
    x ∈ rows E ↔ x ∈ E :=
  ⟨ModCode.mem_of_mem_rows, fun he => mem_rows.mpr ⟨⟨he, hx.sign, .inl hx.sum⟩, hx.norm⟩⟩

def trip (z : Word) (g : Fin 3) : Tri := (z (slot g 0), z (slot g 1), z (slot g 2))

def triSum (t : Tri) (f : Nat → Nat) := f t.1 + f t.2.1 + f t.2.2

theorem block_v_mod {z : Word} (hz : Legal z) (g : Fin 3) :
    5 ∣ block (v (decode z)) g - (triSum (trip z g) conj : Int) := by
  rw [block, sum3]
  simp only [triSum, trip, Int.natCast_add]
  have := decode_v_mod hz (slot g 0)
  have := decode_v_mod hz (slot g 1)
  have := decode_v_mod hz (slot g 2)
  omega

/-- Offset the component by one for the small natural-number tables. -/
def countA (s : Nat) := if s = 1 then 2 else if s = 4 then 0 else 1

def countB (s : Nat) := if s = 3 then 2 else if s = 2 then 0 else 1

theorem countA_eq (s : Nat) : (countA s : Int) = A s + 1 := by
  unfold countA A
  split <;> first | decide | split <;> decide

theorem countB_eq (s : Nat) : (countB s : Int) = B s + 1 := by
  unfold countB B
  split <;> first | decide | split <;> decide

theorem sum_component (z : Word) (f : Nat → Int) (g : Nat → Nat)
    (h : ∀ s, (g s : Int) = f s + 1) :
    sumFinInt (fun i => f (z i)) = 0 ↔
      g (z 0) + triSum (trip z 0) g + triSum (trip z 1) g + triSum (trip z 2) g = 10 := by
  rw [sum10, sum3]
  simp only [block, sum3, triSum, trip]
  have ht : ∀ t : Tri, (triSum t g : Int) = f t.1 + f t.2.1 + f t.2.2 + 3 := by
    intro t; simp only [triSum, Int.natCast_add, h]; omega
  have := ht (trip z 0)
  have := ht (trip z 1)
  have := ht (trip z 2)
  have := h (z 0)
  simp only [triSum, trip, Int.natCast_add] at *
  omega

end FJ.Combinatorics.PartialHadamards.Twenty
