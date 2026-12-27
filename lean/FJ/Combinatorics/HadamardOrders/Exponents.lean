import FJ.Combinatorics.HadamardOrders.NamedPieces
import FJ.Combinatorics.HadamardOrders.Doubling

/-! Orders in powers of two. Here B is the full log-width,
including the colour bit. -/
namespace Skew
open Index Poly Band Extension
open scoped Classical
private local instance (n : Nat) : Index (Bits n) := bitsIndex n
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

theorem SymmetricHadamard.ordinary {n : Nat} (h : SymmetricHadamard n) : Hadamard n := by
  obtain ⟨A,p⟩ := h
  exact ⟨A,fun i j => ⟨(p i j).1,(p i j).2.2⟩⟩

theorem SymmetricHadamard.expand {n : Nat} (h : SymmetricHadamard n) (a : Nat) :
    SymmetricHadamard (2^a*n) := by
  obtain ⟨A,p⟩ := h
  let V : Mat (Fin n) := ⟨A⟩
  have t : Vᵀ = V := Mat.ext fun i j => (p j i).2.1
  have g : Norm V n := by
    apply norm_of_rows
    ext i j
    have q : (V*Vᵀ) i j = if i = j then (n:Int) else 0 := (p i j).2.2
    rw [q]
    by_cases e : i = j <;> simp [e]
  obtain ⟨W,d,z,f⟩ := Sym.walsh_exists a
  have u : (W ⊗ V)ᵀ = W ⊗ V := by rw [tr_tensor,d,t]
  have v := tensor_norm (norm_of_rows (show W*Wᵀ = (2^a:Int) •ₘ 1 by rw [d,z])) g
  have b : size (Bits a × Fin n) = 2^a*n := by rw [size_prod,bit_count,size_fin]
  rw [← b]
  apply symmetric_extract _ u _ (signs_tensor f (show Full V from fun i j => (p i j).1))
  have k := v.rows
  rw [u] at k
  unfold Square
  rw [b,Int.natCast_mul,Int.natCast_pow]
  exact k

theorem SymmetricHadamard.weaken {m s t : Nat} (h : SymmetricHadamard (2^s*m)) (e : s ≤ t) :
    SymmetricHadamard (2^t*m) := by
  have f := h.expand (t-s)
  rwa [← Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel e] at f

variable {β : Type} [Index β] [DecidableEq β]
  {D : β → Type} [∀ b, Index (D b)] [∀ b, DecidableEq (D b)]
  {m v k B j t : Nat} {E : ∀ b, D b → D b → Prop}

theorem Band.orders_at {σ : Type} [Index σ] [DecidableEq σ]
    {f : ∀ b, Embedding (D b) σ} (m0 : 0 < m) (b0 : 1 ≤ B)
    (c : size σ = 2^k * (2^j*m))
    (d : Fitting.partition (fun _ _ => True) f E)
    (a : ∀ i, Ports (2^j*m) (B-1) (E i)) (e : B+2*k+j+8 ≤ t) :
    SymmetricHadamard (2^t*m) ∧ Hadamard (2^t*m) := by
  have q := (Band.from_partition c (Nat.mul_pos (Nat.pow_pos (by decide)) m0) d a).1
  have g : 512*2^(B-1)*(2^k*2^k)*(2^j*m) = 2^(B+2*k+j+8)*m := by
    rw [← Nat.mul_assoc,show 512 = 2^9 from rfl,← Nat.pow_add,← Nat.pow_add,
      ← Nat.pow_add,← Nat.pow_add,show 9+(B-1)+(k+k)+j = B+2*k+j+8 by omega]
  rw [g] at q
  exact ⟨q.weaken e,(q.weaken e).ordinary⟩

theorem Fitting.pairs_at {f : ∀ b, Embedding (D b) (Fitting.Site (Bits k) v)}
    (odd : v % 2 = 1) (v0 : 1 < v) (b0 : 1 ≤ B)
    (d : Fitting.partition Fitting.unequal f E)
    (a : ∀ i, Quartic.Roster v (B-1) (E i)) (e : 4*B+10*k+35 ≤ t) :
    Amicable (2^t*v) := by
  have q := Fitting.from_roster odd v0 d a
  rw [show 16 = 2^4 from rfl,← Nat.pow_add,← Nat.pow_add,
      show 4+(10*(k+3)+(4*(B-1+1)+1)) = 4*B+10*k+35 by omega] at q
  exact q.raise e

end Skew
