import FJ.Combinatorics.MaximalDeterminants.HadamardSum
import FJ.Combinatorics.MaximalDeterminants.FixedSeeds

/-!
Short Hadamard sums for orders 4 and 28. Each order-28 summand is
invariant under a simultaneous translation of seven row and column
groups. It suffices to check 112 row correlations per summand.
-/

namespace FJ.MaxDet.Fixed

def mask4 (k : Fin 3) : Nat := [0xc993,0x1248,0x2424].getD k.val 0

def part4 (k : Fin 3) (i j : Cell) : Rat :=
  if (mask4 k).testBit (8*i.1.val + 4*i.2.val + 2*j.1.val + j.2.val)
  then -W4 i j else W4 i j

theorem parts4 (k : Fin 3) : Hadamard cells4 cells4 (part4 k) := by
  have g : ∀ t a b c d, gram cells4 (part4 t) (a,b) (c,d) = 4*δ (a,b) (c,d) := by
    decide +kernel
  refine ⟨?_,fun i _ j _ => g k i.1 i.2 j.1 j.2⟩
  intro i hi j hj
  have t := signs4.1 i hi j hj
  unfold part4 Sign at *; grind

theorem three_terms : HSum cells4 cells4 W4 3 := by
  refine ⟨(idx 3).map part4,by decide,fun H h => ?_,?_⟩
  · obtain ⟨k,_,rfl⟩ := List.mem_map.mp h; exact parts4 k
  intro i _ j _
  have g : ∀ a b c d, msum (idx 3) part4 (a,b) (c,d) = W4 (a,b) (c,d) := by decide +kernel
  simp only [msum,total_map,id]
  exact g i.1 i.2 j.1 j.2

abbrev Cell28 := Fin 7 × Fin 4

def masks28 : List (List Nat) :=
  [[0xd1a3477, 0xb0813ac, 0xee6b2f4, 0x9d45058],
   [0xdb53006, 0xbd139e9, 0x3182d12, 0xe5f36d0],
   [0x24acf98, 0x4a24603, 0xc13c8ad, 0x0c0f56d],
   [0x0258b23, 0xd1f8b5c, 0x16d25fd, 0x172dfac],
   [0xfda74dc, 0x47eec72, 0xe92da02, 0xe8d2053],
   [0x177e2c6, 0x16e7bb9, 0x10d344b, 0x1789d04],
   [0xe881d39, 0xe918446, 0xde5d768, 0xe8762fb],
   [0x168138d, 0x02e5772, 0x1676c08, 0x63a082e],
   [0xe97ec72, 0xfd1a88d, 0xe9893f7, 0x3abafa3]]

def bit28 (k : Fin 9) (i j : Cell28) : Bool :=
  ((masks28.getD k.val []).getD i.2.val 0).testBit (7*j.2.val+(i.1-j.1).val)

def part28 (k : Fin 9) (i j : Cell28) : Rat := if bit28 k i j then -1 else 1

def trans7 (a : Fin 7) (i : Cell28) : Cell28 := (i.1-a,i.2)

theorem shift_eq (k : Fin 9) (a : Fin 7) (i j : Cell28) :
    part28 k (trans7 a i) (trans7 a j) = part28 k i j := by
  have e : ∀ x y z : Fin 7, (x-z)-(y-z) = x-y := by decide +kernel
  simp only [part28,bit28,trans7,e]; rfl

theorem shift_perm (a : Fin 7) : (cells28.map (trans7 a)).Perm cells28 := by
  have f : ∀ x y z : Fin 7, x-z = y-z → x = y := by decide +kernel
  have d : cells28.Nodup := pairs_nodup (List.nodup_finRange _) (List.nodup_finRange _)
  refine perm_of_len (nodup_map (f := trans7 a) (fun i j e => Prod.ext (f _ _ a (congrArg Prod.fst e))
    (by have h := congrArg Prod.snd e; exact h)) d) ?_ (List.length_map _)
  exact fun _ _ => mem_pairs.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩

set_option maxHeartbeats 5000000 in
theorem cyclic_check : ∀ k b c d, gram cells28 (part28 k) (0,b) (c,d) = 28*δ (0,b) (c,d) := by
  decide +kernel

theorem parts28 (k : Fin 9) : Hadamard cells28 cells28 (part28 k) := by
  refine ⟨fun i _ j _ => by unfold part28 Sign; split <;> simp,?_⟩
  rintro ⟨a,b⟩ _ ⟨c,d⟩ _
  have z : a-a = 0 := by simp
  have e := cyclic_check k b (c-a) d
  have m : (0,b) = trans7 a (a,b) := by simp [trans7,z]
  rw [m] at e
  change gram cells28 (part28 k) (trans7 a (a,b)) (trans7 a (c,d)) =
    28*δ (trans7 a (a,b)) (trans7 a (c,d)) at e
  unfold gram mm transpose at e
  rw [← total_perm (shift_perm a),total_map] at e
  simp only [shift_eq] at e
  have t : ∀ u v : Fin 7, δ (u-u) (v-u) = δ u v := by decide +kernel
  rw [δ_pair,trans7,trans7] at e
  simp only [t] at e
  rw [δ_pair]
  exact e

theorem nine_terms : HSum cells28 cells28 W28 9 := by
  refine ⟨(idx 9).map part28,by decide,fun H h => ?_,?_⟩
  · obtain ⟨k,_,rfl⟩ := List.mem_map.mp h; exact parts28 k
  intro i _ j _
  have g : ∀ a b c d, msum (idx 9) part28 (a,b) (c,d) = W28 (a,b) (c,d) := by decide +kernel
  simp only [msum,total_map,id]
  exact g i.1 i.2 j.1 j.2

end FJ.MaxDet.Fixed
