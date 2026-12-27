import FJ.Combinatorics.HadamardOrders.SymmetricSquare
import FJ.Combinatorics.HadamardOrders.Rules

/-! A symmetric Hadamard matrix at eight times the packet width
times the odd part. Both colour support conditions are used here. -/
namespace Skew
open Sym Colour Poly
open scoped Classical

def SymmetricHadamard (N : Nat) : Prop :=
  ∃ A : Fin N → Fin N → Int, ∀ i j, Sign (A i j) ∧ A i j = A j i ∧
    ((List.finRange N).map (fun k => A i k * A j k)).sum =
      (if i = j then (N:Int) else 0)

theorem symmetric_extract {α : Type} [Index α] [DecidableEq α] (M : Mat α)
    (ht : Mᵀ = M) (he : Square M (size α:Int)) (sg : ∀ i j, Sign (M i j)) :
    SymmetricHadamard (size α) := by
  refine ⟨fun i j => M (label i) (label j), fun i j => ⟨sg _ _,?_,?_⟩⟩
  · exact congrArg (fun A : Mat α => A (label j) (label i)) ht
  · rw [dot,ht,he]
    simp [label_inj]
    split <;> simp

variable {b h B v : Nat}
private local instance (n : Nat) : Index (Bits n) := bitsIndex n

theorem Sym.both_support {P : Packet b h} (H : P.Full) (e : h+1 ≤ v)
    {T : Mat (Bits b)} (sg : ∀ i j, Sign (T i j))
    (p q : F × Bits b × Fin v) :
    let V := block (evalV P e)
    let S := T ⊗ (1 : Mat (Fin v))
    On (1 ≤ delta p.2.2 q.2.2 ∧ delta p.2.2 q.2.2 < h+1)
      (both (after V S) (before V S) p q) := by
  obtain ⟨i,x,r⟩ := p
  obtain ⟨j,y,s⟩ := q
  dsimp only
  rw [position]
  apply On.scale _ (signed i j)
  have f := filled P H e T sg (key i j).2.1 (key i j).2.2 x y r s
  split
  · exact f.2
  · exact f.1

theorem Packet.Full.symmetric {P : Packet b h} (H : P.Full) :
    SymmetricHadamard (2^(b+1+3)*(2*h+1)) := by
  let v := 2*h+1
  let α := Bits b × Fin v
  have e : h+1 ≤ v := by omega
  obtain ⟨T,ht,hg,sg⟩ := walsh_exists b
  let V := block (evalV P e)
  let S := T ⊗ (1 : Mat (Fin v))
  have st : Sᵀ = S := by rw [show S = _ from rfl,tr_tensor,ht,tr_one]
  have sq : S * S = (2^b:Int) •ₘ 1 := by
    have q : Square S ((2:Int)^b*1) := Square.tensor hg sq_one
    rwa [Int.mul_one] at q
  let B := both (after V S) (before V S)
  have c := joined st sq (balanced (eval_gram P e))
  have n : size (F × α) = 2^(b+1+3)*(2*h+1) := by
    simp only [α,v,size_prod,size_fin,bit_count,Nat.pow_succ]
    grind
  rw [← n]
  apply symmetric_extract (D ⊗ S + (B+Bᵀ)) c.1
  · have m : (size (F × α):Int) = 16*2^b + 16*(2^b*(2*(h:Int))) := by
      simp [α,v,bit_count]
      grind
    rw [m]; exact c.2
  · intro p q
    have a := both_support H e sg p q
    have z := both_support H e sg q p
    have u := delta_bounds p.2.2 q.2.2
    have w := delta_bounds q.2.2 p.2.2
    have r := delta_flip p.2.2 q.2.2
    have k : On (p.2.2 = q.2.2) ((D ⊗ S) p q) :=
      ((on_one p.2.2 q.2.2).scale (sg _ _)).scale (pm_sign _)
    change On _ (B p q) at a
    change On _ (Bᵀ p q) at z
    have t := a.add z (by dsimp [v] at *; grind)
    exact (k.add t (by grind)).1 (by dsimp [v] at *; grind)

theorem Derives.symmetric {p : Bool} (D : Derives p B h) :
    SymmetricHadamard (2^(B+3)*(2*h+1)) := by
  obtain ⟨P,H⟩ := D.packet
  simpa only [Nat.sub_add_cancel D.positive.1] using H.symmetric

#print axioms Packet.Full.symmetric
#print axioms Derives.symmetric

end Skew
