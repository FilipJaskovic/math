import FJ.Combinatorics.MaximalDeterminants.SmallFields
import FJ.Combinatorics.MaximalDeterminants.Iterate
import FJ.Combinatorics.MaximalDeterminants.Certificates

/-!
Repeated lifts at every dyadic scale. A final step of order 8, 16 or 32
suffices after an arbitrary number of steps of order 8.
-/

namespace FJ.MaxDet

namespace Seed

open BinaryField

variable {m d r q : Nat} {c : Rat}

theorem over_field (h : Seed m d r c) (α : Type) [BinaryField α] (l : (listing α).length = q)
    (n : 0 < q) (e : q%2 = 0) (o : r%2 = 1) (t : r ≤ q+1) :
    Seed (q^2*m) d (q+1) c := by
  classical
  have hp := h.pad (show 0 < r by omega) t (by omega)
  have size : (points α).length = q^2 := by rw [points,length_pairs,l,Nat.pow_two]
  have z : (slopes α).length = q+1 := by rw [slopes,length_tagged,l]; simp [Nat.add_comm]
  rw [← size]
  exact hp.lift (plane α) (points_unique _) (by rw [size]; exact Nat.pow_pos n) z (by omega)

theorem at_eight (h : Seed m d 9 c) : Seed (8^2*m) d 9 c :=
  @over_field m d 9 8 c h (Fin 8) binary8 (by decide) (by decide) (by decide)
    (by decide) (by decide)

theorem iterate_eight (h : Seed m d 9 c) (k : Nat) :
    Seed ((2^(3*k))^2*m) d 9 c := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [Nat.mul_succ,Nat.pow_add,Nat.mul_pow,Nat.mul_comm _ ((2^3)^2),Nat.mul_assoc]
    exact ih.at_eight

theorem dyadic (h : Seed m d r c) (o : r%2 = 1) (u : r ≤ 9)
    (n : Nat) (p : 3 ≤ n) : ∃ t, Seed ((2^n)^2*m) d t c := by
  let k := (n-3)/3
  have g := (h.pad (by omega) u (by omega)).iterate_eight k
  have e : n = 3*k+3 ∨ n = 3*k+4 ∨ n = 3*k+5 := by unfold k; omega
  rcases e with b|b|b
  · rw [b,Nat.pow_add,Nat.mul_pow,Nat.mul_comm _ ((2^3)^2),Nat.mul_assoc]
    exact ⟨_,g.at_eight⟩
  · rw [b,Nat.pow_add,Nat.mul_pow,Nat.mul_comm _ ((2^4)^2),Nat.mul_assoc]
    exact ⟨17,@over_field _ _ 9 16 _ g (Fin 16) binary16 (by decide) (by decide)
      (by decide) (by decide) (by decide)⟩
  · rw [b,Nat.pow_add,Nat.mul_pow,Nat.mul_comm _ ((2^5)^2),Nat.mul_assoc]
    exact ⟨33,@over_field _ _ 9 32 _ g (Fin 32) binary32 (by decide) (by decide)
      (by decide) (by decide) (by decide)⟩

end Seed

namespace Fixed

theorem seed4 : Seed 4 2 3 4 := by
  have d := List.nodup_finRange 2
  have e := uniform_blocks d d (a := 4) (by decide) 2 0 (C' := C4)
    (fun _ _ _ _ => by rw [C4,Rat.add_zero]) (by decide +kernel)
  refine Seed.mk (pairs_nodup d d) d (by decide) signs4.1 signs4.2 signs4.2 gram4 three_terms ?_
  exact e.trans (by decide +kernel)

theorem seed28 : Seed 28 3 9 (4*11^6/7^7) := by
  have d := List.nodup_finRange 7
  have e := List.nodup_finRange 4
  have p := List.nodup_finRange 3
  have a : ∀ i, total (idx 4) (regularFour i) = 2 := by decide +kernel
  have x : Signs X28 cells28 (idx 3) :=
    fun i hi j hj => balanced_four.signs i.2 (mem_pairs.mp hi).2 j hj
  have g := skew_border paley_core regular_four (t := 2) (fun i _ => a i) balanced_four d
  refine Seed.mk (pairs_nodup d e) p (by decide) signs28 x x ?_ nine_terms ?_
      (C := seedKernel 4)
  · simpa only [X28,W28,idx,length_pairs,Rat.natCast_mul,List.length_finRange,Rat.natCast_ofNat] using g
  · have u := uniform_blocks d e (a := 28) (by decide) 4 (-1) (C' := seedKernel 4)
      (fun _ _ _ _ => by rw [seedKernel,Rat.sub_eq_add_neg]) (by decide +kernel)
    exact u.trans (by decide +kernel)

theorem family_two (n : Nat) :
    let m := (2^n)^2*4
    Realized (2+m) ((m : Rat)^(2+m)*4) := by
  dsimp only
  by_cases a : n = 0
  · subst n; exact seed4.realize
  by_cases b : n = 1
  · subst n
    exact (@Seed.over_field _ _ 3 2 _ seed4 (Fin 2) BinaryField.binary2 (by decide)
      (by decide) (by decide) (by decide) (by decide)).realize
  by_cases e : n = 2
  · subst n
    exact (@Seed.over_field _ _ 3 4 _ seed4 (Fin 4) BinaryField.binary4 (by decide)
      (by decide) (by decide) (by decide) (by decide)).realize
  obtain ⟨_,g⟩ := seed4.dyadic (by decide) (by decide) n (by omega)
  exact g.realize

theorem family_three (n : Nat) (h : 3 ≤ n) :
    let m := (2^n)^2*28
    Realized (3+m) ((m : Rat)^(3+m)*(4*11^6/7^7)) := by
  obtain ⟨_,g⟩ := seed28.dyadic (by decide) (by decide) n h
  exact g.realize

end Fixed

end FJ.MaxDet
