import FJ.Combinatorics.HadamardOrders.DiagonalSigns

/-! Every nonzero band block uses the same packet coefficient in
the two orientations. Clock powers contribute just one sign. -/
namespace Skew.Quartic
open Band Poly Block Evaluation Index
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2000000

variable {α β κ : Type} [Index α] [DecidableEq α] [Index β] [DecidableEq β]
  [Index κ] [DecidableEq κ] {r : Nat}

theorem step_column : ∀ s w (x : Colour), ∃ y : Colour,
    ∀ z, On (y = z) ((stepBlock s w)ᵀ x z) := by
  unfold On Sign
  decide +kernel

def walk (f : α → α) : Nat → α → α
  | 0, i => i
  | n+1, i => walk f n (f i)

def next {L : Nat} (i : Fin L) : Fin L :=
  ⟨if i.val+1 = L then 0 else i.val+1,by split <;> omega⟩

theorem on_cycle {L : Nat} (n : Nat) (h : n < L) (i j : Fin L) :
    walk next n i = j ↔ delta i j = n := by
  induction n generalizing i with
  | zero => exact (delta_bounds i j).2.symm
  | succ n ih =>
    rw [walk,ih (by omega)]
    unfold delta next
    simp only
    split <;> split <;> split <;> omega

def path (s : Bool) (f : α → α) (w : α → Bool) (n : Nat) :=
  power (clock s f w)ᵀ n * (1 ⊗ D)

theorem path_on (s : Bool) (f : α → α) (w : α → Bool) (n : Nat)
    (i j : α) (x y : Colour) :
    On (walk f n i = j) (path s f w n (i,x) (j,y)) := by
  change On _ (atSite (path s f w n) i j x y)
  induction n generalizing i x with
  | zero =>
    rw [path,power,one_mul,site_diag,walk]
    by_cases h : i = j
    · simpa [On,h] using (show Sign (D x y) from signsD x y)
    · simp [On,h]
  | succ n ih =>
    have e : path s f w (n+1) = (clock s f w)ᵀ * path s f w n := by
      rw [path,path,power,assoc]
    rw [e,site_mul,total_at_one (f i)]
    · simp only [site_tr,clock,site_pack,if_true,walk,mul_at]
      obtain ⟨z,g⟩ := step_column s (w i) x
      rw [sum_single elems nodup z (mem z)]
      · exact (ih (f i) z).scale ((g z).1 rfl)
      · intro t ne
        rw [(g t).2 (Ne.symm ne),Int.zero_mul]
    · intro k ne; simp [clock,ne]

theorem power_tensor (A : Mat α) (B : Mat β) (n : Nat) :
    power (A ⊗ B) n = power A n ⊗ power B n := by
  induction n with
  | zero => simp [power]
  | succ n ih => rw [power,ih,tensor_mul,power,power]

theorem power_one (α : Type) [Index α] [DecidableEq α] (n : Nat) :
    power (1 : Mat α) n = 1 := by
  induction n <;> simp [power, *]

def crossBand (β : Type) [Index β] [DecidableEq β] (s : Bool) (f : α → α)
    (w : α → Bool) (V : Fin r → Mat κ) :=
  evaluate (sh β s f w) V * liftBlock κ (colour β α)

def crossing (β : Type) [Index β] [DecidableEq β] (s : Bool) (f : α → α)
    (w : α → Bool) (V : Fin r → Mat κ) (n : Fin r) :=
  ((1 : Mat β) ⊗ path s f w n.val) ⊗ (1 : Mat Bool) ⊗ V n

theorem band_expand (s : Bool) (f : α → α) (w : α → Bool) (V : Fin r → Mat κ) :
    crossBand β s f w V = total (crossing β s f w V) := by
  simp only [crossBand,evaluate,← total_mul,sh,power_tensor,power_one,liftBlock,colour,
    tensor_mul,mul_one]
  rfl

def hits (r : Nat) (f : α → α) (z z' : β × α) :=
  z.1 = z'.1 ∧ ∃ n : Fin r, walk f n.val z.2 = z'.2

def singleTime (r : Nat) (f : α → α) :=
  ∀ (i : α) (n m : Fin r), walk f n.val i = walk f m.val i → n = m

theorem cycle_simple {L : Nat} (h : r ≤ L) : singleTime r (next (L:=L)) := by
  intro i n m e
  have a := (on_cycle n.val (by omega) i _).mp e
  have b := (on_cycle m.val (by omega) i (walk next m.val i)).mp rfl
  exact Fin.ext (a.symm.trans b)

theorem cycle_band {L : Nat} (h : r ≤ L) (z z' : β × Fin L) :
    hits r next z z' ↔ z.1 = z'.1 ∧ delta z.2 z'.2 < r := by
  unfold hits
  constructor
  · rintro ⟨a,n,e⟩
    exact ⟨a, (on_cycle n.val (by omega) _ _).mp e ▸ n.isLt⟩
  · rintro ⟨a,b⟩
    exact ⟨a,⟨_,b⟩,(on_cycle _ (by omega) _ _).mpr rfl⟩

end Skew.Quartic
