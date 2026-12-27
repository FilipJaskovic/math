import FJ.Combinatorics.PartialHadamards.RecognizeBasic
import FJ.Combinatorics.PartialHadamards.SignsRows
import FJ.Combinatorics.PartialHadamards.CodeRowsBasic

/-!
# Characteristic frames and their codes

The columns are lattice vectors expressed in any integral basis. This
retains the Gram matrix and the normalizing unit without choosing real
orthonormal coordinates. Taking all column pairings gives the map
`Mᵀ` of Lemma 3.3, and forming the linear combination gives `M`.
-/

namespace FJ.Combinatorics.PartialHadamards

open FJ.Lattices.LongShadows

variable {m n : Nat} {U : IntLattice n}

/-- A characteristic frame with a specified normalizing unit. -/
structure CharacteristicFrame (U : IntLattice n) where
  unimodular : U.IsUnimodular
  col : Fin n → IntVec n
  orth : ∀ i j, U.dotI (col i) (col j) = if i = j then (n : Int) else 0
  char : ∀ i, U.IsCharCovector (ofInt (col i))
  e : IntVec n
  unit : U.IsUnit e
  normalized : ∀ i, U.dotI e (col i) = 1

namespace CharacteristicFrame

variable (M : CharacteristicFrame U)

/-- Coordinates in the scaled integer space, given by `Mᵀx`. -/
def coordinates (x : IntVec n) : IntVec n := fun i => U.dotI x (M.col i)

/-- Form the linear combination of columns with coefficients `a`. -/
def combine (a : IntVec n) : IntVec n := linCombInt a M.col

def image (a : IntVec n) : Prop := ∃ x, M.coordinates x = a

def code (m : Nat) : ModCode m n := ModCode.span m M.image

theorem coordinates_e : M.coordinates M.e = ones n := funext M.normalized

theorem coordinates_col (i : Fin n) :
    M.coordinates (M.col i) = smulInt (n : Int) (unitInt i) := by
  funext j
  unfold coordinates smulInt unitInt
  rw [M.orth]
  by_cases h : i = j <;> simp [h, Ne.symm]

theorem coordinates_add (x y : IntVec n) :
    M.coordinates (addInt x y) = addInt (M.coordinates x) (M.coordinates y) :=
  funext fun _ => U.dotI_add_left _ _ _

theorem coordinates_smul (k : Int) (x : IntVec n) :
    M.coordinates (smulInt k x) = smulInt k (M.coordinates x) :=
  funext fun _ => U.dotI_smul_left _ _ _

theorem coordinates_combine (a : IntVec n) :
    M.coordinates (M.combine a) = smulInt (n : Int) a := by
  funext i
  unfold coordinates combine smulInt
  rw [U.dotI_linComb_left, sumFinInt_congr
    (g := fun j => if j = i then a j * n else 0)
    (fun j => by rw [M.orth]; by_cases h : j = i <;> simp [h]), sumFinInt_single,
    Int.mul_comm]

theorem combine_inj (hn : 0 < n) : Function.Injective M.combine := by
  intro x y he
  have h := congrArg M.coordinates he
  rw [M.coordinates_combine, M.coordinates_combine] at h
  exact funext fun i => Int.eq_of_mul_eq_mul_left (show (n : Int) ≠ 0 by omega) (congrFun h i)

/-- The columns exhaust the space, giving the inverse identity `MMᵀ = nI`. -/
theorem combine_coordinates (hn : 0 < n) (x : IntVec n) :
    M.combine (M.coordinates x) = smulInt (n : Int) x := by
  have hz : subInt (M.combine (M.coordinates x)) (smulInt (n : Int) x) = zeroInt n := by
    apply orthogonal_basis_zero U M.col
    · intro c hc
      apply M.combine_inj hn
      rw [combine, hc]
      funext i
      exact (sumFinInt_zero _ (fun j => Int.zero_mul (M.col j i))).symm
    · intro i
      rw [U.dotI_sub_left, U.dotI_smul_left]
      have h := congrFun (M.coordinates_combine (M.coordinates x)) i
      change U.dotI (M.combine (M.coordinates x)) (M.col i) = (n : Int) * U.dotI x (M.col i) at h
      rw [h, Int.sub_self]
  funext i
  have := congrFun hz i
  simp only [subInt, zeroInt] at this
  omega

theorem coordinates_dot (hn : 0 < n) (x y : IntVec n) :
    dotI (M.coordinates x) (M.coordinates y) = (n : Int) * U.dotI x y := by
  have h := congrArg (fun z => U.dotI y z) (M.combine_coordinates hn x)
  change U.dotI y (linCombInt (M.coordinates x) M.col) =
    U.dotI y (smulInt (n : Int) x) at h
  rw [U.dotI_linComb_right, U.dotI_smul_right, U.dotI_comm y x] at h
  exact h

theorem coordinates_inj (hn : 0 < n) : Function.Injective M.coordinates := by
  intro x y he
  have h := congrArg M.combine he
  rw [M.combine_coordinates hn, M.combine_coordinates hn] at h
  exact funext fun i => Int.eq_of_mul_eq_mul_left (show (n : Int) ≠ 0 by omega) (congrFun h i)

theorem coordinates_parity (x : IntVec n) (i : Fin n) :
    M.coordinates x i % 2 = U.normI x % 2 := by
  obtain ⟨k, hk⟩ := (M.char i).2 x
  rw [U.dotQ_ofInt, U.dotI_comm] at hk
  have h : M.coordinates x i - U.normI x = 2 * k := by
    apply Rat.intCast_inj.mp
    rw [Rat.intCast_sub, Rat.intCast_mul]
    exact hk
  omega

def imageModel (hn : 0 < n) : ScaledModel M.image U where
  vec := M.coordinates
  add := M.coordinates_add
  smul := M.coordinates_smul
  mem x := ⟨x, rfl⟩
  onto h := h
  inj h := M.coordinates_inj hn h
  dot := M.coordinates_dot hn

/-- Recognition of the image of a normalized characteristic frame. -/
theorem recognize (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) :
    (M.code m).IsCode ∧ (M.code m).L = M.image := by
  apply (M.imageModel (by omega)).recognize M.unimodular hn hm hodd ⟨M.e, M.coordinates_e⟩
  rintro _ ⟨x, rfl⟩ i j
  rw [M.coordinates_parity, M.coordinates_parity]

theorem isCode (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) : (M.code m).IsCode :=
  (M.recognize hn hm hodd).1

theorem mem_L_iff (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) (a : IntVec n) :
    (M.code m).L a ↔ ∃ x, M.coordinates x = a := by
  rw [(M.recognize hn hm hodd).2]
  rfl

/-- The isometry to the scaled space has the prescribed coordinate map. -/
def model (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) : ScaledModel (M.code m).L U where
  vec := M.coordinates
  add := M.coordinates_add
  smul := M.coordinates_smul
  mem x := (M.mem_L_iff hn hm hodd _).mpr ⟨x, rfl⟩
  onto h := (M.mem_L_iff hn hm hodd _).mp h
  inj h := M.coordinates_inj (by omega) h
  dot := M.coordinates_dot (by omega)

theorem row_iff (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) (x : IntVec n) :
    IsRow (M.code m) (M.coordinates x) ↔ U.IsUnit x :=
  (M.model hn hm hodd).row_iff (M.isCode hn hm hodd) hn hm hodd x

theorem reducedRank (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) :
    U.reducedRank = (M.code m).r :=
  (M.model hn hm hodd).reducedRank (M.isCode hn hm hodd) hn hm hodd

/-- Divisibility in the lattice may be tested in the scaled coordinates. -/
theorem combine_dvd_iff (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1)
    {p q : Int} (hpq : p*q = n) (x : IntVec n) :
    (∃ y, M.combine x = smulInt p y) ↔ (M.code m).L (smulInt q x) := by
  rw [M.mem_L_iff hn hm hodd]
  have hp : p ≠ 0 := by intro h; rw [h, Int.zero_mul] at hpq; omega
  have he : smulInt (n : Int) x = smulInt p (smulInt q x) := by
    funext j; simp only [smulInt, ← Int.mul_assoc, hpq]
  constructor
  · rintro ⟨y, hy⟩
    have h := congrArg M.coordinates hy
    rw [M.coordinates_combine, M.coordinates_smul, he] at h
    exact ⟨y, funext fun i => Int.eq_of_mul_eq_mul_left hp (congrFun h.symm i)⟩
  · rintro ⟨y, hy⟩
    refine ⟨y, M.coordinates_inj (by omega) ?_⟩
    rw [M.coordinates_combine, M.coordinates_smul, hy, he]

/-- The full residue preimage is exactly the set with `Mx ∈ mU`. -/
theorem combine_mem_iff (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) (x : IntVec n) :
    (∃ y, M.combine x = smulInt (m : Int) y) ↔ x ∈ M.code m := by
  rw [M.combine_dvd_iff hn hm hodd (show (m : Int) * 4 = n by omega)]
  constructor
  · intro hx
    apply (M.code m).cancel_two hodd
    apply (M.code m).cancel_two hodd
    rw [show smulInt 2 (smulInt 2 x) = smulInt 4 x by
      funext i; simp only [smulInt]; omega]
    exact hx.1
  · exact (M.isCode hn hm hodd).four_mem_L hn

/-- The even-sum part of the preimage corresponds to `Mx ∈ 2mU`. -/
theorem combine_even_iff (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) (x : IntVec n) :
    (∃ y, M.combine x = smulInt (2*m : Int) y) ↔ (M.code m).D x := by
  rw [M.combine_dvd_iff hn hm hodd (show (2*m : Int) * 2 = n by omega)]
  constructor
  · rintro ⟨hx, ⟨k, hk⟩, _⟩
    refine ⟨(M.code m).cancel_two hodd hx, ?_⟩
    unfold smulInt at hk
    rw [sumFinInt_mul_left, show (n : Int) = 4*m by omega, Int.mul_assoc] at hk
    omega
  · intro hx
    apply ((M.isCode hn hm hodd).L_iff hn hm hodd).mpr
    exact ⟨0, x, hx, funext fun i => by simp [addInt, smulInt]⟩

/-- The sharp version of (3.5) holds for every constant-parity integer vector
whose sum is a multiple of four. -/
theorem combine_four_iff (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) (x : IntVec n) :
    (∃ y, M.combine x = smulInt 4 y) ↔ (4 : Int) ∣ sumFinInt x ∧ ConstParity x := by
  rw [M.combine_dvd_iff hn hm hodd (show (4 : Int) * m = n by omega)]
  have he : (n : Int) = m * 4 := by omega
  have hpar (i : Fin n) : smulInt (m : Int) x i % 2 = x i % 2 :=
    odd_mul_mod_two (by omega) _
  constructor
  · rintro ⟨_, ⟨k, hk⟩, hp⟩
    unfold smulInt at hk
    rw [sumFinInt_mul_left, he, Int.mul_assoc] at hk
    exact ⟨⟨k, Int.eq_of_mul_eq_mul_left (show (m : Int) ≠ 0 by omega) hk⟩,
      fun i j => by rw [← hpar i, ← hpar j]; exact hp i j⟩
  · rintro ⟨⟨k, hk⟩, hp⟩
    refine ⟨(M.code m).multiple_mem x, ⟨k, ?_⟩, fun i j => by rw [hpar, hpar, hp i j]⟩
    unfold smulInt
    rw [sumFinInt_mul_left, he, hk, Int.mul_assoc]

/-- In particular the sign need not be a word of the code. -/
theorem combine_balanced (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1)
    {x : IntVec n} (hx : IsSign x) (hb : sumFinInt x = 0) :
    ∃ y, M.combine x = smulInt 4 y :=
  (M.combine_four_iff hn hm hodd x).mpr ⟨by rw [hb]; exact Int.dvd_zero _, hx.constParity⟩

/-- For an integral frame in a lattice between `2ℤⁿ` and `(1/2)ℤⁿ`, the code
is the span of the matrix rows. The map `d` records twice the ambient
coordinates of a lattice vector, so all hypotheses use only integers. -/
theorem code_eq_rowSpan (hodd : m%2 = 1) (A : Fin n → IntVec n)
    (d : IntVec n → IntVec n) (hd : ∀ x y, dotI (d x) (d y) = 4 * U.dotI x y)
    (hcontains : ∀ i, ∃ x, d x = smulInt 4 (unitInt i))
    (hcol : ∀ j, d (M.col j) = smulInt 2 (fun i => A i j)) :
    M.code m = rowSpan m ((List.finRange n).map A) := by
  have hcoords (x : IntVec n) : smulInt 2 (M.coordinates x) = linCombInt (d x) A := by
    funext j
    have h := hd x (M.col j)
    rw [hcol, dotI_smul_right] at h
    change 2 * U.dotI x (M.col j) = dotI (d x) (fun i => A i j)
    omega
  apply ModCode.le_antisymm
  · apply ModCode.span_le
    rintro _ ⟨x, rfl⟩
    apply ModCode.cancel_two _ hodd
    rw [hcoords]
    exact ModCode.linComb_mem _ _ _ (fun i =>
      mem_rowSpan m (List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩))
  · apply rowSpan_le
    intro y hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
    obtain ⟨x, hx⟩ := hcontains i
    have h : M.coordinates x = smulInt 2 (A i) := by
      funext j
      have h := hd x (M.col j)
      rw [hx, hcol, dotI_smul_left, dotI_smul_right, dotI_unit_left] at h
      change U.dotI x (M.col j) = 2 * A i j
      omega
    apply (M.code m).cancel_two hodd
    exact ModCode.mem_span m (P := M.image) ⟨x, h⟩

end CharacteristicFrame
end FJ.Combinatorics.PartialHadamards
