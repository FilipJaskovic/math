import FJ.Combinatorics.HadamardOrders.Reversal

/-! A signed one-step rotation evaluates dense coefficients on
exactly the cyclic band. The boundary sign is arbitrary. -/
namespace Skew.Band
open Index Poly Evaluation Quartic
set_option linter.unusedSectionVars false

variable {α β : Type} [Index α] [DecidableEq α] [Index β] [DecidableEq β]
  {q : Int} {L r : Nat} {U : Mat (Fin L)} {A : Mat (Bool × Fin L)}

def Step (U : Mat (Fin L)) : Prop :=
  ∀ i j, On (Quartic.next i = j) (U i j)

theorem next_unique : Numbering.Unique (Quartic.next (L:=L)) := by
  intro i
  refine ⟨⟨if i.val = 0 then L-1 else i.val-1,by split <;> omega⟩,fun j => ?_⟩
  simp only [Quartic.next,Fin.ext_iff]
  split <;> split <;> omega

theorem Step.normal (h : Step U) : Norm U 1 := by
  apply norm_of_rows
  ext i j
  rw [mul_at,sum_single elems nodup (Quartic.next i) (mem _)]
  · by_cases e : i = j
    · subst j
      rcases (h i _).1 rfl with f|f <;> simp [f]
    · have n : Quartic.next j ≠ Quartic.next i := fun t => e ((next_unique.eq _ _).mp t).symm
      simp [e,(h j _).2 n]
  · intro l ne; simp [(h i _).2 (Ne.symm ne)]

theorem Step.visit (h : Step U) (n : Nat) (i j : Fin L) :
    On (walk Quartic.next n i = j) (power U n i j) := by
  induction n generalizing i with
  | zero => exact on_one i j
  | succ n ih =>
    rw [power,mul_at,sum_single elems nodup (Quartic.next i) (mem _)]
    · exact (ih _).scale ((h i _).1 rfl)
    · intro l ne; simp [(h i _).2 (Ne.symm ne)]

theorem Step.rotated (h : Step U) (d : Full A) (n : Nat) :
    Full ((1 ⊗ (power U n)ᵀ) * A) := by
  induction n with
  | zero => simpa [power] using d
  | succ n ih =>
    have e : power U (n+1) = power U n * U := by
      rw [power_add,show power U 1 = U by simp [power]]
    rw [e,tr_mul,show (1 : Mat Bool) ⊗ (Uᵀ * (power U n)ᵀ) =
        (1 ⊗ Uᵀ) * (1 ⊗ (power U n)ᵀ) by rw [tensor_mul,one_mul],assoc]
    rintro ⟨i,x⟩ j
    obtain ⟨k,g⟩ := next_unique x
    rw [mul_at,sum_single elems nodup (i,k) (mem _)]
    · simp only [tensor_at,one_at,if_true,Int.one_mul,tr_at]
      exact LocalFrames.Sign.prod ((h k _).1 ((g k).mpr rfl)) (ih _ _)
    · rintro ⟨l,y⟩ ne
      by_cases a : l = i
      · subst l
        have b : y ≠ k := fun b => ne (by rw [b])
        simp [(h y x).2 (fun t => b ((g y).mp t))]
      · simp [Ne.symm a]

abbrev Core (α β : Type) := (α × Eight) × β

def visible (r : Nat) (i j : Core (Fin L) β) := decide (delta i.1.1 j.1.1 < r)

def ribbon (U : Mat α) (F' : Fin r → Mat β) : Mat (Core α β) :=
  total fun i => (power U i.val ⊗ F) ⊗ F' i

theorem band_mask (s : Step U) (a : r ≤ L) (V : Fin r → Mat β)
    (v : ∀ i, Full (V i)) : OnMask (ribbon U V) (visible r) := by
  intro i j
  have E (t : Fin r) : On (delta i.1.1 j.1.1 = t.val)
      (power U t.val i.1.1 j.1.1) :=
    (s.visit t.val _ _).change (on_cycle t.val (by omega) _ _)
  rw [ribbon,total_at]
  by_cases e : delta i.1.1 j.1.1 < r
  · have g : visible r i j = true := by simp [visible,e]
    let k : Fin r := ⟨_,e⟩
    rw [if_pos g,sum_single elems nodup k (mem k)]
    · exact LocalFrames.Sign.prod
        (LocalFrames.Sign.prod ((E k).1 rfl) (F_signs _ _)) (v k _ _)
    · intro t ne
      have u : delta i.1.1 j.1.1 ≠ t.val := fun f => ne (Fin.ext f.symm)
      simp [(E t).2 u]
  · rw [if_neg (by simp [visible,e])]
    apply sum_vanish
    intro t; simp [(E t).2 (by omega)]

theorem ribbon_norm {S : Mat α} (s : Norm S 1) {V : Fin r → Mat β}
    (v : Normal V q) : Norm (ribbon S V) (8*q) := by
  have p := evaluate_norm (norm_left (β:=Eight) s) v
  have f := (norm_left (β:=β) (baseF_norm (α:=α))).prod p
  simp only [baseF,evaluate,← mul_total,power_tensor,power_one,tensor_mul,
    one_mul,mul_one] at f
  exact f

end Skew.Band
