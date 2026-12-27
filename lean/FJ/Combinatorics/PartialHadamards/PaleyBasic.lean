import FJ.Combinatorics.PartialHadamards.CodeBasic

/-!
# Width 28: the two integral matrices

The row tables use the same encoding as the printed certificate. Read
28 decimal digits from left to right and subtract two from each one.
The first table is the normalized Paley matrix in lexicographic order
on the ternary coefficient triples. The second replaces its last 23
rows. All subsequent identities are checked on these data.
-/

namespace FJ.Combinatorics.PartialHadamards.Paley

open FJ.Lattices.LongShadows

private def decode (r : Nat) (j : Fin 28) : Int :=
  ((r / 10 ^ (27 - j.val) % 10 : Nat) : Int) - 2

private def paleyTable : Vector Nat 28 :=
  #v[3333_3333_3333_3333_3333_3333_3333,
     3113_3131_1313_3311_1113_1133_3133,
     3311_3313_1131_3131_1111_3133_3313,
     3131_1331_3133_1113_1111_1333_3331,
     3113_1133_1311_1133_3111_3331_1333,
     3311_3113_3111_1313_1313_1313_1333,
     3131_1311_3311_1331_1133_3111_3333,
     3313_1131_1331_1111_1333_3313_3311,
     3331_3113_1113_1111_3133_3331_3131,
     3133_1311_3111_3111_3313_3333_1113,
     3311_3331_3311_3313_1131_3331_1111,
     3131_3333_1331_1331_3113_1313_1111,
     3113_3333_3113_1133_1313_3111_3111,
     3133_3113_3311_3113_3131_1113_3311,
     3313_1313_3331_1311_3311_1131_3131,
     3331_1133_3313_1131_1331_1133_1113,
     3333_1333_1131_3113_1133_1111_1133,
     3333_3131_3133_1311_3111_3111_1313,
     3333_3311_1313_3131_1311_1311_1331,
     3133_3111_1131_1333_1331_1331_3113,
     3313_1311_1113_1333_3133_1133_1311,
     3331_1131_1111_3333_3311_3113_3131,
     3111_1333_1113_3311_3331_1311_3313,
     3111_3131_3131_3131_3333_1131_1331,
     3111_3311_1333_1113_3331_3113_1133,
     3311_1111_3333_3133_3113_1311_3113,
     3131_1113_1333_3313_1313_3131_1311,
     3113_1113_3133_3331_1131_3313_1131]

private def replacement : Vector Nat 23 :=
  #v[1211_3221_1221_1225_1332_2231_4123,
     1021_3222_4330_2341_1222_1232_1232,
     1121_1114_2222_4213_3221_2334_2022,
     2032_3132_3013_3222_2321_2221_2304,
     0134_1222_1141_3312_2122_3121_3332,
     2340_1243_2210_2212_2214_2122_2223,
     2242_3111_0342_2122_2213_1422_1213,
     2213_3311_3010_2212_3213_2413_2233,
     2333_3221_3122_2122_3212_3151_1021,
     4123_1222_2231_3022_1522_2112_2132,
     2221_3112_2123_3134_3123_1012_1342,
     3112_1312_3332_2323_4203_1121_3202,
     3232_3004_3222_0211_2222_2221_4232,
     1202_1223_2133_1111_2334_1242_1323,
     3120_1311_2223_3221_2133_4320_2133,
     1221_1121_1123_1341_3402_3223_3232,
     3121_3231_1231_1211_5241_2123_2222,
     1311_3232_2322_4111_3311_1320_3331,
     3211_3122_2232_2403_1312_4222_0321,
     0122_3322_3423_1012_2212_4113_2223,
     2222_3434_1133_1322_2211_1211_1033,
     2032_3413_0202_2222_2323_2232_2320,
     2332_1301_2312_2312_2320_1132_1334]

/-- The order-28 matrix before replacement. -/
def H₀ (i : Fin 28) : IntVec 28 := decode (paleyTable.get i)

/-- The retained five rows. -/
def A (i : Fin 5) : IntVec 28 := H₀ ⟨i.val, by omega⟩

/-- The remaining Paley rows. -/
def F (i : Fin 23) : IntVec 28 := H₀ ⟨5 + i.val, by omega⟩

/-- The integral replacement for the last 23 rows. -/
def R (i : Fin 23) : IntVec 28 := decode (replacement.get i)

/-- The modified frame in orthonormal coordinates. -/
def M (i : Fin 28) : IntVec 28 :=
  if i.val < 5 then H₀ i else R ⟨i.val - 5, by omega⟩

theorem M_first (i : Fin 5) : M ⟨i.val, by omega⟩ = A i := if_pos i.isLt

theorem M_last (i : Fin 23) : M ⟨5+i.val, by omega⟩ = R i := by
  simp [M, show ¬5+i.val < 5 by omega, Nat.add_sub_cancel_left]

/-- At modulus seven we use the kernels of the two matrices. Self-duality
will identify each with its row span. -/
def C : ModCode 7 28 := (ModCode.span 7 fun x => ∃ i, M i = x).perp

def H : ModCode 7 28 := (ModCode.span 7 fun x => ∃ i, H₀ i = x).perp

private theorem mem_kernel {x : IntVec 28} (U : Fin 28 → IntVec 28) :
    x ∈ (ModCode.span 7 fun y => ∃ i, U i = y).perp ↔ ∀ i, dotI x (U i) % 7 = 0 := by
  rw [ModCode.mem_perp_span]
  constructor
  · intro h i; exact Int.emod_eq_zero_of_dvd (h ⟨i, rfl⟩)
  · rintro h _ ⟨i, rfl⟩
    exact Int.dvd_of_emod_eq_zero (h i)

theorem mem_C {x : IntVec 28} : x ∈ C ↔ ∀ i, dotI x (M i) % 7 = 0 := mem_kernel M

theorem mem_H {x : IntVec 28} : x ∈ H ↔ ∀ i, dotI x (H₀ i) % 7 = 0 := mem_kernel H₀

end FJ.Combinatorics.PartialHadamards.Paley
