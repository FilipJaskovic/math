import FJ.Combinatorics.HadamardOrders.Transfer
import FJ.Combinatorics.HadamardOrders.Walsh

/-! A packet needs only the column conditions for this application.
We use positive powers of the cyclic shift on the transposed coefficients. -/
namespace Skew
open scoped Classical
variable {b h v q : Nat}

/-- Width 2^(b+1), length h. The Laurent identity V* V = 2h I is given
by testing its coefficients against every function φ on integer exponents. -/
structure Packet (b h : Nat) where
  V : Bits (b+1) → Bits (b+1) → Fin h → Int
  column : ∀ i c j, ∃ t : Bits b, ∀ u, On (u = t) (V (c,u) i j)
  gram : ∀ i j (φ : Int → Int),
    isum (b+1) (fun u => correlation (V u i) (V u j) φ) =
    if i = j then 2*(h:Int)*φ 0 else 0

namespace Packet
variable (P : Packet b h)

def eval (e : h+q ≤ v) : Blocks (b+1) (Fin v) :=
  fun i j => cyclic e (P.V j i)

theorem rows_eval (e : h+q ≤ v) : Rows (P.eval e) (2*(h:Int)) := by
  intro i j
  ext x y
  rw [bsum_at]
  simp only [eval,cyclic_mul]
  rw [P.gram,residue_zero]
  split <;> simp only [scale_at,one_at,zero_at]

theorem rows_full (e : h+q ≤ v) : Rows (expand (P.eval e)) (2^(b+1)*(h:Int)) := by
  rw [Int.pow_succ,Int.mul_assoc]
  exact expanded_rows (P.rows_eval e)

theorem support (e : h+q ≤ v) (i j : Bits (b+1)) (x y : Fin v) :
    On (q ≤ delta x y ∧ delta x y < h+q) (expand (P.eval e) i j x y) := by
  constructor
  · intro d
    let r : Fin h := ⟨delta x y - q, by omega⟩
    have dr : delta x y = r.val + q := by exact (Nat.sub_add_cancel d.1).symm
    obtain ⟨t,ht⟩ := P.column i j.1 r
    apply walsh_sign b (fun u => cyclic e (P.V (j.1,u) i)) x y t
    intro u
    rw [cyclic_in e _ x y r dr]
    exact ht u
  · intro d
    exact walsh_zero b _ x y (fun u => cyclic_out e _ x y d) j.2

theorem tournament (e : v = 2*h+1) :
    Tournament (expand (P.eval (q:=1) (v:=v) (by omega))) := by
  intro i j x y
  have a := P.support (q:=1) (v:=v) (by omega) i j x y
  have b := P.support (q:=1) (v:=v) (by omega) i j y x
  constructor
  · intro ne
    have d := delta_flip x y ne
    have r := delta_bounds x y
    have s := delta_bounds y x
    by_cases f : delta x y ≤ h
    · exact .inl ⟨a.1 (by omega), b.2 (by omega)⟩
    · exact .inr ⟨a.2 (by omega), b.1 (by omega)⟩
  · intro eq
    have r := delta_bounds x y
    have s := delta_bounds y x
    exact ⟨a.2 (by omega), b.2 (by omega)⟩

/-- An exact packet of width 2^(b+1) suffices for the improved exponent. -/
theorem amicable (P : Packet b h) : Amicable (2^(5*(b+1)+4)*(2*h+1)) :=
  tournament_transfer _ rfl (P.tournament rfl) (P.rows_full _)

end Packet

#print axioms Packet.amicable
end Skew
