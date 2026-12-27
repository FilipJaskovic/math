import FJ.Combinatorics.HadamardOrders.BinaryLines
import FJ.Combinatorics.HadamardOrders.QuarticLines
import FJ.Combinatorics.HadamardOrders.Exponents
/-! Reduction from the arithmetic and incidence data in the two
constructions. No matrices or characters are required as input. -/
namespace Skew
open Index Poly Band Extension
open scoped Classical
private local instance (n : Nat) : Index (Bits n) := bitsIndex n
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

variable {α : Type} [Index α] [DecidableEq α] {n B v : Nat} {R : α → α → Prop}

def Band.PrimePort (n B : Nat) (R : α → α → Prop) :=
  ∃ (L r : Nat) (p : Bool), Singer.Prime (2*L-1) ∧ (2*L-1)%4 = 3 ∧
    r ≤ L ∧ L+r = n ∧ Derives p B r ∧
    (showsMask R (area (L:=L) r) ∨ showsMask R (twinMask (L:=L) r))

theorem Band.PrimePort.port (b : 1 ≤ B) (d : PrimePort n B R) : Ports n (B-1) R := by
  obtain ⟨L,r,p,h,q,l,a,u,e⟩ := d
  obtain ⟨C,c⟩ := Singer.binary_lines (L:=L) h q (by omega)
  exact ⟨L,r,C,p,by omega,l,a,c,by rwa [Nat.sub_add_cancel b],e⟩

namespace Quartic

def PrimePiece (v B : Nat) (R : α → α → Prop) :=
  ∃ (d L r : Nat) (p : Bool), Singer.Prime (L-1) ∧ (L-1)%8 = 5 ∧
    (2*d+1)*L+r = v ∧ r ≤ L ∧ Derives p B r ∧
    (layoutIs R (covers (Cube.neighbours d) r (next (L:=L))) ∨
     layoutIs R (across (covers (Cube.neighbours d) r (next (L:=L)))))

theorem PrimePiece.piece (b : 1 ≤ B) (h : PrimePiece v B R) : Roster v (B-1) R := by
  obtain ⟨d,L,r,p,t,q,a,l,u,e⟩ := h
  exact ⟨d,L,r,p,a,l,Singer.quartic_lines t q (by omega),by rwa [Nat.sub_add_cancel b],e⟩

end Quartic

variable {β : Type} [Index β] [DecidableEq β]
  {D : β → Type} [∀ b, Index (D b)] [∀ b, DecidableEq (D b)]
  {m k j t : Nat} {E : ∀ b, D b → D b → Prop}

theorem Band.prime_orders {σ : Type} [Index σ] [DecidableEq σ]
    {f : ∀ b, Embedding (D b) σ} (m0 : 0 < m) (b0 : 1 ≤ B)
    (c : size σ = 2^k * (2^j*m))
    (d : Fitting.partition (fun _ _ => True) f E)
    (a : ∀ i, PrimePort (2^j*m) B (E i)) (e : B+2*k+j+8 ≤ t) :
    SymmetricHadamard (2^t*m) ∧ Hadamard (2^t*m) :=
  orders_at m0 b0 c d (fun i => (a i).port b0) e

theorem Fitting.prime_pairs {f : ∀ b, Embedding (D b) (Fitting.Site (Bits k) v)}
    (odd : v % 2 = 1) (v0 : 1 < v) (b0 : 1 ≤ B)
    (d : Fitting.partition Fitting.unequal f E)
    (a : ∀ i, Quartic.PrimePiece v B (E i)) (e : 4*B+10*k+35 ≤ t) :
    Amicable (2^t*v) :=
  pairs_at odd v0 b0 d (fun i => (a i).piece b0) e

end Skew
