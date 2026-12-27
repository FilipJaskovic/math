import FJ.Combinatorics.HadamardOrders.Support

/-! The two disjoint parts of the seed used to join the two frames. -/
namespace Skew.Split

def P : Mat F := ⟨fun i j => (R i j + M i j) / 2⟩
def Q : Mat F := ⟨fun i j => (R i j - M i j) / 2⟩

set_option maxRecDepth 5000
set_option maxHeartbeats 10000000

theorem pq (i j : F) :
    (Sign (P i j) ∧ Q i j = 0) ∨ (P i j = 0 ∧ Sign (Q i j)) := by
  revert i j; apply check; decide +kernel

theorem P_tr : Pᵀ = P := by apply matrix_check; decide +kernel
theorem Q_tr : Qᵀ = Q := by apply matrix_check; decide +kernel
theorem norm : P * P + Q * Q = 16 •ₘ 1 := by apply matrix_check; decide +kernel
theorem pq0 : P * Q = 0 := by apply matrix_check; decide +kernel
theorem qp0 : Q * P = 0 := by apply matrix_check; decide +kernel
theorem qc : Q * C = 0 := by apply matrix_check; decide +kernel
theorem cp : C * P = 0 := by apply matrix_check; decide +kernel
theorem pc : P * C = C * Q := by apply matrix_check; decide +kernel
theorem KP : K * P = -(P * K) := by apply matrix_check; decide +kernel
theorem KQ : K * Q = -(Q * K) := by apply matrix_check; decide +kernel

end Skew.Split
