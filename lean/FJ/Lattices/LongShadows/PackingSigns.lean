import FJ.Lattices.LongShadows.PackingChar
import FJ.Lattices.LongShadows.LayerMoment

/-!
# Signs on bit lifts

The product at the positions where a functional is positive cancels
exactly those bits in the parity of the original lift. We also record
the degree of this product and its behavior on a zero coordinate.
-/

namespace FJ.Lattices.LongShadows.IntLattice.LeadingList.Bulk

open Classical FJ.BinaryShadows Circuits

variable {m n : Nat} {L : IntLattice n} {a b w : IntVec n}
  {T : L.LeadingList a b w m} {P : List (Fin m)}

variable {d c : Word m} {u : RatVec n}

theorem size_cast (s : Fin m → Prop) [DecidablePred s] :
    sumFinRat (fun i => if s i then 1 else 0) = (size s : Rat) := by
  unfold sumFinRat
  rw [← layer_filter_sum (List.finRange m) s (fun _ => 1), sumListRat_map_const, Rat.mul_one]
  simp only [size, indices]
  congr 3
  funext i
  exact Bool.eq_iff_iff.mpr (by simp)

theorem weight_cast (x : Word m) :
    sumFinRat (fun i => (bits x i : Rat)) = (weight x : Rat) := by
  rw [weight, ← size_cast]
  apply sumFinRat_congr
  intro i
  cases h : x i <;> simp [bits, h]

theorem F_square (ho : Ortho T) (x : Word m) :
    L.dotQ (T.F (bits x)) (T.F (bits x)) = (weight x : Rat) := by
  rw [T.F_dot, ← weight_cast]
  apply sumFinRat_congr
  intro i
  rw [ho.coord]
  rcases bit_cases x i with h | h <;> simp [h]

theorem flag_dot_bits (ho : Ortho T) (hx : On P d) :
    L.dotQ (T.F (bits d)) (T.F (bits (flag P))) = (weight d : Rat) := by
  rw [T.F_dot, ← weight_cast]
  apply sumFinRat_congr
  intro i
  rw [ho.coord]
  cases h : d i with
  | false => simp [bits, h]
  | true => simp [bits, flag, hx i h, h]

/-- Positions where the sign character is positive. -/
def positives (P : List (Fin m)) (c : Word m) := P.filter fun i => !c i

theorem positives_mem {i : Fin m} : i ∈ positives P c ↔ i ∈ P ∧ c i = false := by
  simp [positives]

theorem positives_length (hp : P.Nodup) (hc : On P c) :
    (positives P c).length + weight c = P.length := by
  rw [← size_of_list (positives P c) (hp.filter _), weight, ← size_of_list P hp]
  apply Eq.symm
  apply size_split
  · intro i
    change i ∈ P ↔ i ∈ positives P c ∨ c i = true
    rw [positives_mem]
    have := hc i
    cases h : c i <;> simp [h] at * <;> assumption
  · intro i hi
    have := (positives_mem.mp hi).2
    simp [this]

/-- The factor retained after omitting the negative positions. -/
def retain (T : L.LeadingList a b w m) (P : List (Fin m)) (c : Word m)
    (u : RatVec n) : Rat :=
  ((positives P c).map fun i => L.dotQ (T.f i) u).prod

theorem retain_poly (T : L.LeadingList a b w m) (P : List (Fin m)) (c : Word m) :
    PolyFun n (positives P c).length (retain T P c) := by
  unfold retain
  simp only [List.prod_eq_foldr, List.foldr_map]
  apply PolyFun.listProd (positives P c) (fun i u => L.dotQ (T.f i) u)
  intro i _
  rw [show (fun u => L.dotQ (T.f i) u) = (fun u => L.dotQ u (T.f i)) from
    funext fun _ => L.dotQ_comm _ _]
  exact PolyFun.dot_form _ _

theorem product_zero {α : Type} {l : List α} {i : α} (hi : i ∈ l)
    (f : α → Rat) (hf : f i = 0) : (l.map f).prod = 0 := by
  induction l with
  | nil => cases hi
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp hi with rfl | hi
    · rw [hf, Rat.zero_mul]
    · rw [ih hi, Rat.mul_zero]

theorem retain_zero {i : Fin m} (hi : i ∈ P) (hc : c i = false)
    (hu : L.dotQ (T.f i) u = 0) : retain T P c u = 0 :=
  product_zero (positives_mem.mpr ⟨hi, hc⟩) (fun j => L.dotQ (T.f j) u) hu

private theorem flag_cons {i : Fin m} (hi : i ∉ P) : flag (i :: P) = unit i ⊞ flag P := by
  funext j
  by_cases h : j = i
  · simp [flag, unit, h, hi]
  · simp [flag, unit, h, Ne.symm h]

private theorem product_sign (hp : P.Nodup) (d : Word m) :
    (P.map fun i => (bsign (d i) : Rat)).prod = (bsign (dot (flag P) d) : Rat) := by
  induction P with
  | nil =>
    have h : flag ([] : List (Fin m)) = zero m := by funext i; simp [flag, zero]
    simp [h, bsign]
  | cons i P ih =>
    obtain ⟨hi, hn⟩ := List.nodup_cons.mp hp
    rw [List.map_cons, List.prod_cons, ih hn, flag_cons hi, dot_add, dot_unit, bsign_xor,
      Rat.intCast_mul]

private theorem weight_sign (d : Word m) :
    (-1 : Rat) ^ weight d = (bsign (decide (weight d % 2 = 1)) : Rat) := by
  generalize weight d = k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Rat.pow_succ, ih]
    by_cases h : k % 2 = 1
    · simp [h, show (k + 1) % 2 ≠ 1 from by omega, bsign]
      <;> grind
    · simp [h, show (k + 1) % 2 = 1 from by omega, bsign]

theorem retain_sign (hp : P.Nodup) (hc : On P c) (hd : On P d)
    (hu : ∀ i ∈ P, L.dotQ (T.f i) u = (bsign (d i) : Rat)) :
    (-1 : Rat) ^ weight d * retain T P c u = (bsign (dot c d) : Rat) := by
  have he : retain T P c u = (bsign (dot (flag (positives P c)) d) : Rat) := by
    rw [← product_sign (show (positives P c).Nodup from hp.filter _) d]
    exact congrArg List.prod (List.map_congr_left (fun i hi => hu i (positives_mem.mp hi).1))
  have hs : dot (flag P) d = decide (weight d % 2 = 1) := by
    have hn : size (fun i => flag P i = true ∧ d i = true) = weight d := by
      apply size_eq
      intro i
      exact ⟨And.right, fun h => ⟨by simp [flag, hd i h], h⟩⟩
    rw [dot, hn]
  have hf : flag P ⊞ flag (positives P c) = c := by
    funext i
    by_cases h : i ∈ P
    · cases e : c i <;> simp [flag, positives_mem, h, e]
    · simp [flag, positives_mem, h, bit_false hc h]
  rw [he, weight_sign, ← hs, ← Rat.intCast_mul, ← bsign_xor, ← dot_add, hf]

end FJ.Lattices.LongShadows.IntLattice.LeadingList.Bulk
