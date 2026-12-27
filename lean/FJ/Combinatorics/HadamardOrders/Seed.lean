import FJ.Combinatorics.HadamardOrders.Matrix
namespace Skew
abbrev F := Fin 16
def Sign (n : Int) := n = 1 ∨ n = -1
instance (n : Int) : Decidable (Sign n) := inferInstanceAs (Decidable (n = 1 ∨ n = -1))
/-- A row's bit j encodes a positive entry in column j. -/
def table (rows : Vector Nat 16) : Mat F :=
  ⟨fun i j => if (rows[i.val] >>> j.val) % 2 = 1 then 1 else -1⟩
def Kraw := table #v[ 57842, 11688, 46235, 34609, 8706, 61076, 34878, 47960, 13428, 44359, 2257, 24861, 28283, 50248, 2014, 23826 ]
def K : Mat F := ⟨fun i j => if i = j then 0 else Kraw i j⟩
def C := table #v[ 65535, 43605, 52275, 26265, 61455, 23205, 50115, 38505, 32190, 10260, 36210, 10200, 45390, 7140, 16770, 5160 ]
def R := table #v[ 36291, 58473, 5360, 32090, 55244, 48742, 20223, 10069, 48793, 60400, 45567, 7017, 36156, 10154, 33370, 55091 ]
def M := table #v[ 15501, 27108, 61655, 23105, 52244, 26242, 78, 21799, 39298, 61480, 177, 26907, 50061, 43559, 23230, 13076 ]

def test (P : F → F → Prop) [∀ i j, Decidable (P i j)] : Bool :=
  (List.finRange 16).all fun i => (List.finRange 16).all fun j => decide (P i j)

theorem check {P : F → F → Prop} [∀ i j, Decidable (P i j)] (h : test P = true) :
    ∀ i j, P i j := by simpa [test,List.all_eq_true,List.mem_finRange] using h

theorem matrix_check {X Y : Mat F} (h : test (fun i j => X i j = Y i j) = true) :
    X = Y := Mat.ext (check h)

set_option maxRecDepth 5000
set_option maxHeartbeats 10000000
theorem K_sq : K * K = (-15) •ₘ 1 := by apply matrix_check; decide +kernel
theorem K_tr : Kᵀ = -K := by apply matrix_check; decide +kernel
theorem M_tr : Mᵀ = M := by apply matrix_check; decide +kernel
theorem R_tr : Rᵀ = R := by apply matrix_check; decide +kernel
theorem M_sq : M * M = 16 •ₘ 1 := by apply matrix_check; decide +kernel
theorem R_sq : R * R = 16 •ₘ 1 := by apply matrix_check; decide +kernel
theorem C_sq : C * C = 0 := by apply matrix_check; decide +kernel
theorem C_norm : C * Cᵀ + Cᵀ * C = 32 •ₘ 1 := by apply matrix_check; decide +kernel
theorem KR : K * R = -(R * K) := by apply matrix_check; decide +kernel
theorem KM : K * M = -(M * K) := by apply matrix_check; decide +kernel
theorem KC : K * C = -(C * K) := by apply matrix_check; decide +kernel
theorem RM : R * M = M * R := by apply matrix_check; decide +kernel
theorem RC : R * C = C * R := by apply matrix_check; decide +kernel
theorem MC : M * C = -(C * M) := by apply matrix_check; decide +kernel
theorem KCt : K * Cᵀ = -(Cᵀ * K) := by apply matrix_check; decide +kernel
theorem RCt : R * Cᵀ = Cᵀ * R := by apply matrix_check; decide +kernel
theorem MCt : M * Cᵀ = -(Cᵀ * M) := by apply matrix_check; decide +kernel
theorem signs (rows : Vector Nat 16) (i j : F) : Sign (table rows i j) := by
  unfold table Sign; dsimp; split <;> simp
theorem signR (i j : F) : Sign (R i j) := signs _ i j
theorem signM (i j : F) : Sign (M i j) := signs _ i j
theorem signC (i j : F) : Sign (C i j) := signs _ i j
theorem signK (i j : F) (h : i ≠ j) : Sign (K i j) := by
  change Sign (if i = j then 0 else Kraw i j)
  rw [if_neg h]; exact signs _ i j
theorem diagK (i : F) : K i i = 0 := by simp [K]

end Skew
