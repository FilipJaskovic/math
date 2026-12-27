import FJ.Combinatorics.MaximalDeterminants.SkewSeed

/-! The two fixed inputs. We verify the small factors by kernel reduction
and use the block determinant identity to avoid large determinant evaluations. -/

namespace FJ.MaxDet.Fixed

abbrev idx (n : Nat) := List.finRange n

def paley (i j : Fin 7) : Rat :=
  let a := (i.val+7-j.val)%7
  if a = 0 then 0 else if a=1 ∨ a=2 ∨ a=4 then 1 else -1

def regularFour (i j : Fin 4) : Rat := 1-2*δ i j

def balancedFour (i : Fin 4) (j : Fin 3) : Rat :=
  if ((i.val &&& (j.val+1)) = 1 ∨ (i.val &&& (j.val+1)) = 2) then -1 else 1

theorem paley_core : SkewCore (idx 7) paley := by
  refine ⟨?_,?_,?_,?_⟩
  · have h : ∀ i j, paley i j = -paley j i := by decide +kernel
    exact fun i _ j _ => h i j
  · have h : ∀ i j, i ≠ j → paley i j = 1 ∨ paley i j = -1 := by decide +kernel
    exact fun i _ j _ => h i j
  · have h : ∀ i, total (idx 7) (paley i) = 0 := by decide +kernel
    exact fun i _ => h i
  · have h : ∀ i j, gram (idx 7) paley i j = (idx 7).length * δ i j - 1 := by decide +kernel
    exact fun i _ j _ => h i j

theorem regular_four : Hadamard (idx 4) (idx 4) regularFour := by
  have s : ∀ i j, regularFour i j = 1 ∨ regularFour i j = -1 := by decide +kernel
  have g : ∀ i j, gram (idx 4) regularFour i j = (idx 4).length * δ i j := by decide +kernel
  exact ⟨fun i _ j _ => s i j,fun i _ j _ => g i j⟩

theorem balanced_four : Balanced (idx 4) (idx 3) balancedFour := by
  have s : ∀ i j, balancedFour i j = 1 ∨ balancedFour i j = -1 := by decide +kernel
  have g : ∀ i j, gram (idx 4) (transpose balancedFour) i j =
      (idx 4).length * δ i j := by decide +kernel
  have k : ∀ i j, gram (idx 3) balancedFour i j =
      (idx 4).length * δ i j - 1 := by decide +kernel
  have z : ∀ b, total (idx 4) (fun i => balancedFour i b) = 0 := by decide +kernel
  exact ⟨fun i _ j _ => s i j,fun i _ j _ => g i j,fun i _ j _ => k i j,fun i _ => z i⟩

def W28 := skewSquare paley regularFour
def X28 := repeatFrame (Fin 7) balancedFour
def cells28 := pairs (idx 7) (idx 4)
def M31 := border W28 X28 X28
def labels31 := tagged (idx 3) cells28

theorem signs28 : Signs W28 cells28 cells28 := skew_signs paley_core regular_four

theorem parity28 : (∀ i, rowSign cells28 W28 i = 1) ∧
    (∀ i, rowSign cells28 (transpose W28) i = 1) := by
  have r : ∀ a b, rowSign cells28 W28 (a,b) = 1 := by decide +kernel
  have c : ∀ a b, rowSign cells28 (transpose W28) (a,b) = 1 := by decide +kernel
  exact ⟨fun i => r i.1 i.2,fun i => c i.1 i.2⟩

theorem seed_three :
    det M31 labels31 * det M31 labels31 = 28^31 * (4*11^6/7^7) := by
  have a : ∀ i, total (idx 4) (regularFour i) = 2 := by decide +kernel
  have h := skew_determinant paley_core regular_four (t := 2) (fun i _ => a i) balanced_four
    (List.nodup_finRange _) (List.nodup_finRange _) (List.nodup_finRange _) (by decide) (by decide)
  refine h.trans ?_
  dsimp only [idx,length_tagged,length_pairs,List.length_finRange]
  decide +kernel

abbrev Cell := Fin 2 × Fin 2

def W4 (i j : Cell) : Rat := if i.1 = 0 ∧ j.1 = 1 then -1 else 1

def X4 (i : Cell) (j : Fin 2) : Rat :=
  if (i.2.val + i.1.val*j.val) % 2 = 0 then 1 else -1

def cells4 := pairs (idx 2) (idx 2)
def M6 := border W4 X4 X4
def labels6 := tagged (idx 2) cells4
def C4 (i j : Cell) : Rat := 2*δ i.1 j.1

theorem signs4 : Signs W4 cells4 cells4 ∧ Signs X4 cells4 (idx 2) := by
  have s : ∀ a b c d, W4 (a,b) (c,d) = 1 ∨ W4 (a,b) (c,d) = -1 := by decide +kernel
  have t : ∀ a b c, X4 (a,b) c = 1 ∨ X4 (a,b) c = -1 := by decide +kernel
  exact ⟨fun i _ j _ => s i.1 i.2 j.1 j.2,fun i _ j _ => t i.1 i.2 j⟩

theorem parity4 : (∀ i, rowSign cells4 W4 i = 1) ∧
    (∀ i, rowSign cells4 (transpose W4) i = 1) := by
  have r : ∀ a b, rowSign cells4 W4 (a,b) = 1 := by decide +kernel
  have c : ∀ a b, rowSign cells4 (transpose W4) (a,b) = 1 := by decide +kernel
  exact ⟨fun i => r i.1 i.2,fun i => c i.1 i.2⟩

theorem gram4 : BorderGram cells4 (idx 2) W4 X4 X4 4 C4 := by
  have r : ∀ i j, gram cells4 (transpose X4) i j = 4*δ i j := by decide +kernel
  have c : ∀ a b i, mm cells4 W4 X4 (a,b) i = 0 := by decide +kernel
  have g : ∀ a b c d, gram cells4 W4 (a,b) (c,d) + gram (idx 2) X4 (a,b) (c,d) =
      4*δ (a,b) (c,d) + C4 (a,b) (c,d) := by decide +kernel
  exact ⟨fun i _ j _ => r i j,fun i _ j _ => c i.1 i.2 j,
    fun i _ j _ => g i.1 i.2 j.1 j.2⟩

theorem seed_two : det M6 labels6 * det M6 labels6 = 4^6 * 4 := by
  have d := List.nodup_finRange 2
  have h := gram4.det_sq (by decide) (pairs_nodup d d) d
  have e := uniform_blocks d d (a := 4) (by decide) 2 0 (C' := C4)
    (fun _ _ _ _ => by rw [C4,Rat.add_zero]) (by decide +kernel)
  unfold cells4 idx at h
  rw [e] at h
  exact h.trans (by decide +kernel)

end FJ.MaxDet.Fixed
