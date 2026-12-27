import FJ.Combinatorics.PartialHadamards.CodeDuality
import FJ.Lattices.LongShadows.Modular

/-!
Extension of an arbitrary isotropic submodule. The construction works with
any self-dual auxiliary module. For odd moduli and length divisible by four
we construct one by sums of the two-generator graph on four coordinates.
-/

namespace FJ.Combinatorics.PartialHadamards.ModCode
open FJ.Lattices.LongShadows

variable {m n k : Nat}

theorem mem_of_dvd (C : ModCode m n) {x : IntVec n} (h : ∀ i, (m : Int) ∣ x i) :
    x ∈ C := by
  have he : smulInt (m : Int) (fun i => x i / (m : Int)) = x :=
    funext fun i => Int.mul_ediv_cancel' (h i)
  rw [← he]
  exact C.multiple_mem _

theorem mem_iff_of_dvd_sub (C : ModCode m n) {x y : IntVec n}
    (h : ∀ i, (m : Int) ∣ x i - y i) : x ∈ C ↔ y ∈ C := by
  have hs : subInt x y ∈ C := C.mem_of_dvd h
  have hx : addInt (subInt x y) y = x := funext fun _ => Int.sub_add_cancel _ _
  have hy : subInt x (subInt x y) = y := by funext i; simp only [subInt]; omega
  exact ⟨fun h => hy ▸ C.sub_mem h hs, fun h => hx ▸ C.add_mem hs h⟩

/-- At even length every self-dual submodule has the prescribed size. -/
theorem IsSelfDual.card_eq {C : ModCode m n} (hC : C.IsSelfDual)
    (hm : 0 < m) (hn : 2 ∣ n) : C.card = m^(n/2) := by
  have h := C.card_mul_card_perp hm
  rw [show C.perp = C from hC] at h
  apply Nat.mul_self_inj.mp
  rw [h, ← Nat.pow_two, ← Nat.pow_mul, Nat.div_mul_cancel hn]

/-- Double perpendicularity and the modular law give self-duality of
`C + (B ∩ Cᗮ)`. In particular no freeness assumption on `C` is needed. -/
theorem extend_selfDual (B : ModCode m n) {C : ModCode m n} (hm : 0 < m)
    (hB : B.IsSelfDual) (hC : C.IsIsotropic) : (B.extend C).IsSelfDual := by
  unfold IsSelfDual extend
  rw [perp_add, perp_inter B C.perp hm, show B.perp = B from hB, C.perp_perp hm]
  apply ext
  intro x
  constructor
  · rintro ⟨hx, b, hb, c, hc, he⟩
    have hc' : c ∈ C.perp := hC hc
    have hb' : b ∈ C.perp := by
      have hh : subInt x c ∈ C.perp := C.perp.sub_mem hx hc'
      rw [← he, show subInt (addInt b c) c = b from funext fun _ => Int.add_sub_cancel _ _] at hh
      exact @hh
    exact ⟨c, hc, b, ⟨hb, hb'⟩, (funext fun _ => Int.add_comm _ _).trans he⟩
  · rintro ⟨c, hc, b, ⟨hb, hb'⟩, rfl⟩
    exact ⟨C.perp.add_mem (hC hc) hb', b, hb, c, hc, funext fun _ => Int.add_comm _ _⟩

section Blocks

private def left (x : IntVec (n+k)) : IntVec n := fun i => x (Fin.castAdd k i)
private def right (x : IntVec (n+k)) : IntVec k := fun i => x (Fin.natAdd n i)
private def join (x : IntVec n) (y : IntVec k) : IntVec (n+k) :=
  Fin.addCases (motive := fun _ => Int) x y

private theorem left_join (x : IntVec n) (y : IntVec k) : left (join x y) = x :=
  funext fun i => Fin.addCases_left (motive := fun _ => Int) (left := x) (right := y) i

private theorem right_join (x : IntVec n) (y : IntVec k) : right (join x y) = y :=
  funext fun i => Fin.addCases_right (motive := fun _ => Int) (left := x) (right := y) i

private theorem dotI_split (x y : IntVec (n+k)) :
    dotI x y = dotI (left x) (left y) + dotI (right x) (right y) :=
  IntLattice.sumFinInt_split (m₁ := n) (m₂ := k) fun i => x i * y i

/-- Concatenation of independently chosen words. -/
def directSum (C : ModCode m n) (D : ModCode m k) : ModCode m (n+k) where
  carrier x := left x ∈ C ∧ right x ∈ D
  subgroup := {
    zero_mem := ⟨C.zero_mem, D.zero_mem⟩
    add_mem := fun hx hy => ⟨C.add_mem hx.1 hy.1, D.add_mem hx.2 hy.2⟩
    neg_mem := fun hx => ⟨C.neg_mem hx.1, D.neg_mem hx.2⟩ }
  multiple_mem x := ⟨C.multiple_mem (left x), D.multiple_mem (right x)⟩

theorem perp_directSum (C : ModCode m n) (D : ModCode m k) :
    (C.directSum D).perp = C.perp.directSum D.perp := by
  apply ext
  intro x
  constructor
  · intro hx
    constructor
    · intro y hy
      have hz : join y (zeroInt k) ∈ C.directSum D :=
        ⟨by rw [left_join]; exact hy, by rw [right_join]; exact D.zero_mem⟩
      have hh := hx hz
      rwa [dotI_split, left_join, right_join, dotI_zero_right, Int.add_zero] at hh
    · intro y hy
      have hz : join (zeroInt n) y ∈ C.directSum D :=
        ⟨by rw [left_join]; exact C.zero_mem, by rw [right_join]; exact hy⟩
      have hh := hx hz
      rwa [dotI_split, left_join, right_join, dotI_zero_right, Int.zero_add] at hh
  · rintro ⟨hx, hx'⟩ y ⟨hy, hy'⟩
    rw [dotI_split]
    exact Int.dvd_add (hx hy) (hx' hy')

theorem IsSelfDual.directSum {C : ModCode m n} {D : ModCode m k}
    (hC : C.IsSelfDual) (hD : D.IsSelfDual) : (C.directSum D).IsSelfDual := by
  unfold IsSelfDual at *
  rw [perp_directSum, hC, hD]

end Blocks

section Four

private def vec4 (a b c d : Int) : IntVec 4 := fun i =>
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

private theorem dotI_four (x y : IntVec 4) :
    dotI x y = x 0 * y 0 + (x 1 * y 1 + (x 2 * y 2 + x 3 * y 3)) := by
  unfold dotI
  rw [sumFinInt_succ, sumFinInt_succ, sumFinInt_succ, sumFinInt_succ]
  change _ + (_ + (_ + (_ + (0 : Int)))) = _
  rw [Int.add_zero]
  rfl

/-- The first two rows generate the graph. The last two test its defining
congruences. They belong to the same module by the sum-of-squares identity. -/
private theorem four_selfDual {u v : Int} (huv : (m : Int) ∣ u*u + v*v + 1) :
    ∃ B : ModCode m 4, B.IsSelfDual := by
  let g := vec4 1 0 u v
  let h := vec4 0 1 (-v) u
  let r := vec4 (-u) v 1 0
  let s := vec4 (-v) (-u) 0 1
  let P (x : IntVec 4) := x = g ∨ x = h ∨ x = r ∨ x = s
  let B := span m P
  have hiso : B.IsIsotropic := by
    apply span_isIsotropic
    intro x y hx hy
    have test (t : Int) (ht : t = u*u + v*v + 1 ∨ t = 0) : (m : Int) ∣ t := by
      rcases ht with rfl | rfl
      · exact huv
      · exact Int.dvd_zero _
    apply test
    rw [dotI_four]
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      simp [g, h, r, s, vec4] <;> grind
  refine ⟨B, le_antisymm ?_ hiso⟩
  intro x hx
  have hr := hx (mem_span m (P := P) (x := r) (Or.inr (Or.inr (Or.inl rfl))))
  have hs := hx (mem_span m (P := P) (x := s) (Or.inr (Or.inr (Or.inr rfl))))
  rw [dotI_four] at hr hs
  have hg : g ∈ B := mem_span m (P := P) (Or.inl rfl)
  have hh : h ∈ B := mem_span m (P := P) (Or.inr (Or.inl rfl))
  let y := addInt (smulInt (x 0) g) (smulInt (x 1) h)
  have hy : y ∈ B := B.add_mem (B.smul_mem _ hg) (B.smul_mem _ hh)
  refine (B.mem_iff_of_dvd_sub (x := x) (y := y) ?_).mpr hy
  intro i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl <;>
    simp [y, addInt, smulInt, g, h, r, s, vec4] at * <;> grind

/-- A self-dual auxiliary module exists at every length divisible by four
and every odd modulus, including composite moduli. -/
theorem exists_selfDual_multiple_four (m k : Nat) (hodd : m%2 = 1) :
    ∃ B : ModCode m (4*k), B.IsSelfDual := by
  obtain ⟨u, v, huv⟩ := exists_two_squares_neg_one hodd
  obtain ⟨A, hA⟩ := four_selfDual huv
  induction k with
  | zero =>
    refine ⟨full m 0, ?_⟩
    apply ext
    intro x
    have he : x = zeroInt 0 := funext fun i => Fin.elim0 i
    rw [he]
    exact ⟨fun _ => trivial, fun _ => (full m 0).perp.zero_mem⟩
  | succ k ih =>
    rw [Nat.mul_succ]
    obtain ⟨B, hB⟩ := ih
    exact ⟨B.directSum A, hB.directSum hA⟩

theorem exists_selfDual (hn : n = 4*m) (hodd : m%2 = 1) :
    ∃ B : ModCode m n, B.IsSelfDual := by
  subst n
  exact exists_selfDual_multiple_four m m hodd

/-- Extend a prescribed isotropic module containing the all-ones vector. -/
theorem IsIsotropic.exists_isCode {C : ModCode m n} (hC : C.IsIsotropic)
    (hn : n = 4*m) (hodd : m%2 = 1) (hone : ones n ∈ C) :
    ∃ E : ModCode m n, E.IsCode ∧ C ≤ E := by
  obtain ⟨B, hB⟩ := exists_selfDual hn hodd
  exact ⟨B.extend C, ⟨B.extend_selfDual (by omega) hB hC, B.le_extend C hone⟩, B.le_extend C⟩

end Four

end FJ.Combinatorics.PartialHadamards.ModCode
