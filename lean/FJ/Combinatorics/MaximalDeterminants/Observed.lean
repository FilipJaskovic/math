import FJ.Combinatorics.MaximalDeterminants.Guess

/-! The prediction depends only on the sampled original rows and selected
original columns. The successful payload extends each sampled row by zero. -/

namespace FJ.MaxDet.Recovery

variable {α β γ : Type} {I R : List α} {J C : List β} {G : List γ} {f : β → γ}
  {y : Guess α β γ} {S T : Matrix α β} {B : Rat}

variable [DecidableEq γ]

theorem Guess.locality (y : Guess α β γ) (J : List β) (f : β → γ) (n : Rat) (a : Nat)
    (rows : ∀ i ∈ y.sampled, ∀ j ∈ J, S i j = T i j)
    (cols : ∀ i ∈ I, ∀ j ∈ y.columns J f, S i j = T i j)
    {i : α} (hi : i ∈ I) {j : β} (hj : j ∈ J) :
    y.predict J f n a S i j = y.predict J f n a T i j := by
  apply decoded_congr
  intro u hu
  have t : mm J S (transpose (keep f y.test y.changes)) i u =
      mm J T (transpose (keep f y.test y.changes)) i u := by
    apply total_congr
    intro w hw
    by_cases v : y.test (f w) = true
    · rw [cols i hi w (List.mem_filter.mpr ⟨hw,v⟩)]
    simp [transpose,keep,Coin.bit,v]
  unfold signal
  rw [t,rows _ hu _ hj]

def pack (R : List α) (C : List β) (G : List γ) (D : List (List α)) (x : γ → Bool)
    (F : Matrix α β) (M : Nat) : Guess α β γ :=
  ⟨R.length,G.filter x,D,sparseList (pairs D.flatten C) (flat F) M⟩

theorem pack_test (R : List α) (C : List β) (D : List (List α)) (x : γ → Bool)
    (F : Matrix α β) (M : Nat) {g : γ} (t : g ∈ G) :
    (pack R C G D x F M).test g = x g := by simp [pack,Guess.test,t]

theorem pack_columns (R : List α) (C : List β) (D : List (List α)) (x : γ → Bool)
    (F : Matrix α β) (M : Nat) (q : Groups J G f B) :
    (pack R C G D x F M).columns J f = J.filter (fun j => x (f j)) := by
  exact List.filter_congr fun j hj => pack_test R C D x F M (q.all j hj)

variable [DecidableEq α] [DecidableEq β]

omit [DecidableEq γ] in
theorem pack_data (R : List α) (C : List β) {D : List (List α)} (x : γ → Bool) (F : Matrix α β)
    (M : Nat) {i : α} (hi : i ∈ D.flatten) (j : β) :
    (pack R C G D x F M).changes i j = if j ∈ C then F i j else 0 := by
  unfold Guess.changes pack
  simp [read_sparse,hi,flat]

theorem pack_predict (d : J.Nodup) (e : C.Nodup) (t : C ⊆ J) (q : Groups J G f B)
    (R : List α) (D : List (List α)) (x : γ → Bool) (F : Matrix α β) (M : Nat)
    (n : Rat) (a : Nat) (S : Matrix α β) (i : α) (j : β) :
    (pack R C G D x F M).predict J f n a S i j =
      decoded (a*n) D (signal C S F f x R.length i j) := by
  let y := pack R C G D x F M
  apply decoded_congr
  intro u hu
  have z : mm J S (transpose (keep f y.test y.changes)) i u =
      mm C S (transpose (keep f x F)) i u := by
    unfold mm
    rw [← subset_total d e t]
    apply total_congr
    intro l hl
    unfold transpose keep y Coin.bit
    rw [pack_data (D := D) R C x F M hu,pack_test R C D x F M (q.all l hl)]
    split <;> grind
  unfold signal
  rw [z]; rfl

end FJ.MaxDet.Recovery
