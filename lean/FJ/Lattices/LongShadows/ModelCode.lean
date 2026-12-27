import FJ.Lattices.LongShadows.ModelBasic

/-!
# The rank-23 model in doubled coordinates

The columns are the five-bit integers 1 through 23, ordered in groups
of 7, 8 and 8.  `Kernel` is the integer lattice M of §7.  The scaled
lattice `Block` consists of vectors t for which t/2 pairs integrally
with M and with the five half-coordinate generators.  We prove these
tests give precisely the span of those generators over M, and hence
the resulting lattice is self-dual.
-/

namespace FJ.Lattices.LongShadows.IntLattice.Model

variable {n m : Nat}

/-- The ordinary coordinate pairing, before division by the scale factor. -/
def ip (x y : IntVec n) : Int := sumFinInt fun j => x j * y j

theorem ip_comm (x y : IntVec n) : ip x y = ip y x :=
  sumFinInt_congr fun _ => Int.mul_comm _ _

theorem ip_zero (x : IntVec n) : ip x (zeroInt n) = 0 :=
  sumFinInt_zero _ fun _ => Int.mul_zero _

theorem ip_unit (x : IntVec n) (i : Fin n) : ip x (unitInt i) = x i := by
  unfold ip
  rw [sumFinInt_congr (g := fun j => if j = i then x j else 0)
    (fun j => by by_cases h : j = i <;> simp [unitInt, h])]
  exact sumFinInt_single i x

theorem ip_add (x y z : IntVec n) : ip x (addInt y z) = ip x y + ip x z := by
  unfold ip addInt
  rw [← sumFinInt_add]
  exact sumFinInt_congr fun _ => Int.mul_add _ _ _

theorem ip_sub (x y z : IntVec n) : ip x (subInt y z) = ip x y - ip x z := by
  unfold ip subInt
  rw [← sumFinInt_sub]
  exact sumFinInt_congr fun _ => Int.mul_sub _ _ _

theorem ip_neg (x y : IntVec n) : ip x (negInt y) = -ip x y := by
  unfold ip negInt
  rw [← sumFinInt_neg]
  exact sumFinInt_congr fun _ => Int.mul_neg _ _

theorem ip_smul (x : IntVec n) (c : Int) (y : IntVec n) :
    ip x (smulInt c y) = c * ip x y := by
  unfold ip smulInt
  rw [← sumFinInt_mul_left]
  exact sumFinInt_congr fun _ => Int.mul_left_comm _ _ _

theorem ip_comb (x : IntVec n) (c : IntVec m) (b : Fin m → IntVec n) :
    ip x (linCombInt c b) = sumFinInt (fun i => c i * ip x (b i)) := by
  unfold ip linCombInt
  simp only [← sumFinInt_mul_left]
  rw [sumFinInt_swap]
  exact sumFinInt_congr fun _ => sumFinInt_congr fun _ => Int.mul_left_comm _ _ _

theorem sum_mod_congr {f g : Fin n → Int} {d : Int}
    (h : ∀ i, f i % d = g i % d) : sumFinInt f % d = sumFinInt g % d := by
  unfold sumFinInt
  induction List.finRange n with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, sumListInt_cons]
    rw [Int.add_emod, h, ih, ← Int.add_emod]

theorem sum_mod_zero {f : Fin n → Int} {d : Int}
    (h : ∀ i, f i % d = 0) : sumFinInt f % d = 0 := by
  rw [sum_mod_congr (g := fun _ => 0) (fun i => by rw [h, Int.zero_emod]),
      sumFinInt_zero _ (fun _ => rfl), Int.zero_emod]

theorem mul_mod_congr {a b c d m : Int}
    (h : a % m = c % m) (h' : b % m = d % m) : (a * b) % m = (c * d) % m := by
  rw [Int.mul_emod, h, h', ← Int.mul_emod]

theorem mul_mod_zero {a m : Int} (b : Int) (h : a % m = 0) : b * a % m = 0 := by
  rw [Int.mul_emod, h, Int.mul_zero, Int.zero_emod]

theorem ip_mod_congr {x y : IntVec n} {d : Int} (z : IntVec n)
    (h : ∀ i, x i % d = y i % d) : ip z x % d = ip z y % d :=
  sum_mod_congr fun i => mul_mod_congr rfl (h i)

theorem sub_is_double {x y : IntVec n} (h : ∀ i, x i % 2 = y i % 2) :
    ∃ z, x = addInt y (smulInt 2 z) := by
  refine ⟨fun i => (x i - y i) / 2, ?_⟩
  funext i
  simp only [addInt, smulInt]
  have := h i
  omega

theorem is_double {x : IntVec n} (h : ∀ i, x i % 2 = 0) :
    ∃ z, x = smulInt 2 z := by
  refine ⟨fun i => x i / 2, ?_⟩
  funext i
  simp only [smulInt]
  have := h i
  omega

/-- The five parity checks. -/
def row (i : Fin 5) (j : Fin 23) : Int :=
  if (j.val + 1).testBit i.val then 1 else 0

/-- The coordinate where the column is the i-th standard basis vector. -/
def pivot (i : Fin 5) : Fin 23 :=
  ⟨2 ^ i.val - 1, (by decide : ∀ j : Fin 5, 2 ^ j.val - 1 < 23) i⟩

theorem row_pivot : ∀ i j, row i (pivot j) = unitInt i j := by decide

/-- The subtracted coordinate of each half-coordinate generator. -/
def mark (i : Fin 5) : Fin 23 :=
  match i.val with
  | 0 => 0
  | 1 => 2
  | 2 => 6
  | 3 => 15
  | _ => 7

/-- Twice the five generators of (7.4). -/
def gen (i : Fin 5) : IntVec 23 :=
  subInt (row i) (smulInt 2 (unitInt (mark i)))

/-- The characteristic vector W₀ in the original coordinates. -/
def W (j : Fin 23) : Int :=
  if j.val < 7 then 1 else if j.val = 7 ∨ j.val = 15 then 2 else 0

theorem gen_mod (i : Fin 5) (j : Fin 23) : gen i j % 2 = row i j % 2 := by
  unfold gen subInt smulInt
  omega

theorem ip_gen_mod (x : IntVec 23) (i : Fin 5) :
    ip (gen i) x % 2 = ip (row i) x % 2 := by
  rw [ip_comm, ip_comm (row i)]
  exact ip_mod_congr x (gen_mod i)

def Kernel (y : IntVec 23) : Prop :=
  ∀ i, ip (row i) y % 2 = 0

theorem kernel_subgroup : IsIntSubgroup Kernel := by
  constructor
  · intro i
    rw [ip_zero, Int.zero_emod]
  · intro x y hx hy i
    rw [ip_add]
    have := hx i
    have := hy i
    omega
  · intro x hx i
    rw [ip_neg]
    have := hx i
    omega

theorem kernel_double (y : IntVec 23) : Kernel (smulInt 2 y) := by
  intro i
  rw [ip_smul]
  omega

theorem kernel_W : Kernel W := by unfold Kernel; decide

theorem W_norm : ip W W = 15 := by decide

theorem gen_norm : ∀ i, ip (gen i) (gen i) = 12 := by decide

theorem gen_integral : ∀ i j, ip (gen i) (gen j) % 4 = 0 := by decide

theorem gen_kernel (i : Fin 5) : Kernel (gen i) := by
  intro j
  rw [← ip_gen_mod]
  have := gen_integral j i
  omega

/-- The parity of t is orthogonal to the integer kernel. -/
def Mask (t : IntVec 23) : Prop := ∀ y, Kernel y → ip y t % 2 = 0

theorem gen_mask (i : Fin 5) : Mask (gen i) := by
  intro y hy
  rw [ip_comm, ip_gen_mod]
  exact hy i

/-- Every mask is read off at the five pivot columns. -/
theorem mask_formula {t : IntVec 23} (ht : Mask t) (j : Fin 23) :
    t j % 2 = linCombInt (fun i => t (pivot i)) row j % 2 := by
  let c : IntVec 5 := fun i => row i j
  let u := linCombInt c (fun i => unitInt (pivot i))
  have hk : Kernel (subInt (unitInt j) u) := by
    intro i
    rw [ip_sub, ip_unit, ip_comb]
    have he : sumFinInt (fun k => c k * ip (row i) (unitInt (pivot k))) = c i := by
      rw [sumFinInt_congr (g := fun k => c k * unitInt i k)
        (fun k => by rw [ip_unit, row_pivot])]
      exact ip_unit c i
    rw [he, show c i = row i j from rfl, Int.sub_self, Int.zero_emod]
  have h := ht _ hk
  rw [ip_comm, ip_sub, ip_unit, ip_comb] at h
  have he : sumFinInt (fun k => c k * ip t (unitInt (pivot k))) =
      linCombInt (fun i => t (pivot i)) row j := by
    exact sumFinInt_congr fun k => by dsimp only [c]; rw [ip_unit, Int.mul_comm]
  rw [he] at h
  omega

/-- Doubled coordinates of the rank-23 block. -/
def Block (t : IntVec 23) : Prop :=
  Mask t ∧ ∀ i, ip (gen i) t % 4 = 0

theorem block_subgroup : IsIntSubgroup Block := by
  constructor
  · exact ⟨fun _ _ => by rw [ip_zero, Int.zero_emod], fun _ => by rw [ip_zero, Int.zero_emod]⟩
  · intro t u ht hu
    constructor
    · intro y hy
      rw [ip_add]
      have := ht.1 y hy
      have := hu.1 y hy
      omega
    · intro i
      rw [ip_add]
      have := ht.2 i
      have := hu.2 i
      omega
  · intro t ht
    constructor
    · intro y hy
      rw [ip_neg]
      have := ht.1 y hy
      omega
    · intro i
      rw [ip_neg]
      have := ht.2 i
      omega

theorem gen_block (i : Fin 5) : Block (gen i) :=
  ⟨gen_mask i, fun j => gen_integral j i⟩

theorem block_double_iff (y : IntVec 23) : Block (smulInt 2 y) ↔ Kernel y := by
  constructor
  · intro h i
    have hi := h.2 i
    rw [ip_smul] at hi
    rw [← ip_gen_mod]
    omega
  · intro h
    constructor
    · intro x _
      rw [ip_smul]
      omega
    · intro i
      rw [ip_smul]
      have := h i
      rw [← ip_gen_mod] at this
      omega

theorem block_four (x : IntVec 23) : Block (smulInt 4 x) := by
  rw [show smulInt 4 x = smulInt 2 (smulInt 2 x) by funext j; simp only [smulInt]; omega]
  exact (block_double_iff _).mpr (kernel_double _)

theorem block_decompose {t : IntVec 23} (ht : Block t) :
    ∃ c : IntVec 5, ∃ y, Kernel y ∧ t = addInt (linCombInt c gen) (smulInt 2 y) := by
  let c : IntVec 5 := fun i => t (pivot i)
  have he : ∀ j, t j % 2 = linCombInt c gen j % 2 := by
    intro j
    rw [mask_formula ht.1]
    exact sum_mod_congr fun i => mul_mod_congr rfl (gen_mod i j).symm
  obtain ⟨y, hy⟩ := sub_is_double he
  refine ⟨c, y, (block_double_iff _).mp ?_, hy⟩
  have h := block_subgroup.sub_mem ht (block_subgroup.linComb_mem c gen gen_block)
  rw [hy, show subInt (addInt (linCombInt c gen) (smulInt 2 y)) (linCombInt c gen) =
      smulInt 2 y by funext j; simp only [subInt, addInt]; omega] at h
  exact h

theorem block_generated {S : IntVec 23 → Prop} (hS : IsIntSubgroup S)
    (hk : ∀ y, Kernel y → S (smulInt 2 y)) (hg : ∀ i, S (gen i)) :
    ∀ t, Block t → S t := by
  intro t ht
  obtain ⟨c, y, hy, rfl⟩ := block_decompose ht
  exact hS.add_mem (hS.linComb_mem c gen hg) (hk y hy)

theorem block_integral {t u : IntVec 23} (ht : Block t) (hu : Block u) :
    ip t u % 4 = 0 := by
  obtain ⟨c, y, hy, rfl⟩ := block_decompose hu
  rw [ip_add, ip_comb, ip_smul, ip_comm t y, Int.add_emod]
  have ha := ht.1 y hy
  have hb : sumFinInt (fun i => c i * ip t (gen i)) % 4 = 0 := by
    apply sum_mod_zero
    intro i
    rw [ip_comm]
    exact mul_mod_zero _ (ht.2 i)
  rw [hb]
  omega

theorem block_self_dual (t : IntVec 23) :
    Block t ↔ ∀ u, Block u → ip u t % 4 = 0 := by
  constructor
  · exact fun ht _ hu => block_integral hu ht
  · intro h
    refine ⟨fun y hy => ?_, fun i => h _ (gen_block i)⟩
    have hm := h _ ((block_double_iff y).mpr hy)
    rw [ip_comm, ip_smul, ip_comm] at hm
    omega

end FJ.Lattices.LongShadows.IntLattice.Model
