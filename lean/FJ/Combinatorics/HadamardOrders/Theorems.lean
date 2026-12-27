import FJ.Combinatorics.HadamardOrders.Recovery
import FJ.Combinatorics.HadamardOrders.Binary
import FJ.Combinatorics.HadamardOrders.Symmetric
import FJ.Combinatorics.HadamardOrders.TriTransfer
import FJ.Combinatorics.HadamardOrders.BandLabel
import FJ.Combinatorics.HadamardOrders.BandBasis
import FJ.Combinatorics.HadamardOrders.BandWindows
import FJ.Combinatorics.HadamardOrders.Uneven
import FJ.Combinatorics.HadamardOrders.Seven
import FJ.Combinatorics.HadamardOrders.Partition
import FJ.Combinatorics.HadamardOrders.PrimePorts

/-! Public consequences in the parameters used in the paper. -/
namespace Skew

/-- B is the log-width. The parameter of Packet counts bits after the colour. -/
theorem packet_bound (B h : Nat) (hb : 1 ≤ B) (hh : 1 ≤ h) (P : Packet (B-1) h) :
    0 < 2^B*h ∧ Hadamard (2^B*h) ∧
    ∀ t, 5*B+4 ≤ t → Amicable (2^t*(2*h+1)) := by
  have a := P.ordinary
  have p := P.amicable
  rw [Nat.sub_add_cancel hb] at a p
  exact ⟨Nat.mul_pos (Nat.pow_pos (by decide)) hh, a, fun _ e => p.raise e⟩

/-- Soundness of the packet rules, including all three matrix conclusions. -/
theorem Derives.matrices {p : Bool} {B h : Nat} (D : Derives p B h) :
    0 < 2^B*h ∧ Hadamard (2^B*h) ∧
    SymmetricHadamard (2^(B+3)*(2*h+1)) ∧
    ∀ t, min (5*B+4) (4*B+6) ≤ t → Amicable (2^t*(2*h+1)) := by
  obtain ⟨P,_⟩ := D.packet
  obtain ⟨hpos,H,_⟩ := packet_bound B h D.positive.1 D.positive.2 P
  exact ⟨hpos,H,D.symmetric,fun _ e => D.amicable e⟩

theorem odd_binary (v t : Nat) (hv : v % 2 = 1)
    (ht : 8*popcount ((v-1)/2) - 4*(((v-1)/2)%2) ≤ t) :
    Amicable (2^t*v) := by
  have g := binary_bound _ _ ht
  rwa [show 2*((v-1)/2)+1 = v by omega] at g

#print axioms Singer.binary_lines
#print axioms Singer.quartic_lines
#print axioms Band.prime_orders
#print axioms Fitting.prime_pairs
#print axioms Band.from_projective
#print axioms Band.from_partition
#print axioms Band.orders_at
#print axioms Fitting.from_roster
#print axioms Fitting.pairs_at
#print axioms Band.Uneven.alternating_squares
#print axioms Seven.balance
#print axioms Cube.slots
#print axioms Quartic.from_rules
#print axioms Opposite.amicable
#print axioms Fitting.from_partition
#print axioms Band.diagonal_label
#print axioms Band.signed_block
#print axioms Band.four_squares
#print axioms Band.window_balance
#print axioms LocalFrames.gram
#print axioms packet_bound
#print axioms Derives.matrices
#print axioms odd_binary
end Skew
