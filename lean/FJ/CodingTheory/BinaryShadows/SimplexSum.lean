import FJ.CodingTheory.BinaryShadows.Balanced
import FJ.CodingTheory.BinaryShadows.Fourier

/-!
## Signed simplex sums

A list of linear subspaces is in direct sum when its dimensions add.
Their nonzero vectors form the support of a simplex sum. Twisting the
coefficients by a common character preserves the minimum.
-/
namespace FJ.BinaryShadows

open Classical
noncomputable section

/-- Subspace sum. Directness is the equality of dimensions in `sumSubList_dim_le`. -/
def sumSubList {r : Nat} : List (Code r) → Code r
  | [] => fun x => x = zero r
  | U :: Us => addSub U (sumSubList Us)

theorem linear_sumSubList {r : Nat} {Us : List (Code r)} (h : ∀ U ∈ Us, Linear U) :
    Linear (sumSubList Us) := by
  induction Us with
  | nil => exact ⟨rfl, by rintro _ _ rfl rfl; exact plus_self _⟩
  | cons U Us ih =>
    exact (h U List.mem_cons_self).addSub (ih fun W hW => h W (List.mem_cons_of_mem U hW))

theorem sumSubList_dim_le {r : Nat} (Us : List (Code r)) (hL : ∀ U ∈ Us, Linear U) :
    dim (sumSubList Us) ≤ (Us.map dim).sum := by
  induction Us with
  | nil => simp [sumSubList, dim_zero_code]
  | cons U Us ih =>
    have hU := hL U List.mem_cons_self
    have hUs : ∀ W ∈ Us, Linear W := fun W hW => hL W (List.mem_cons_of_mem U hW)
    have hSUs := linear_sumSubList hUs
    have hg := dim_addSub_add_dim_interSub hU hSUs
    have hih := ih hUs
    simp only [sumSubList, List.map_cons, List.sum_cons] at hg ⊢
    omega

theorem sumSubList_direct_head {r : Nat} (U : Code r) (Us : List (Code r))
    (hU : Linear U) (hUs : ∀ W ∈ Us, Linear W)
    (hdim : dim (sumSubList (U :: Us)) = dim U + (Us.map dim).sum) :
    (∀ u, U u → sumSubList Us u → u = zero r) ∧
    dim (sumSubList Us) = (Us.map dim).sum := by
  have hSUs := linear_sumSubList hUs
  have hg := dim_addSub_add_dim_interSub hU hSUs
  have hle := sumSubList_dim_le Us hUs
  simp only [sumSubList] at hdim hg
  have hinter0 : dim (interSub U (sumSubList Us)) = 0 := by omega
  have hdisj : ∀ u, U u → sumSubList Us u → u = zero r := fun u hu hsu =>
    (dim_eq_zero_iff (hU.interSub hSUs)).mp hinter0 u ⟨hu, hsu⟩
  exact ⟨hdisj, by omega⟩

variable {n : Nat}

theorem mem_sumSubList {Us : List (Code n)} (hL : ∀ U ∈ Us, Linear U) {U : Code n}
    (hU : U ∈ Us) {u : Word n} (hu : U u) : sumSubList Us u := by
  induction Us with
  | nil => exact (List.not_mem_nil hU).elim
  | cons W Us ih =>
    have hUs : ∀ X ∈ Us, Linear X := fun X hX => hL X (List.mem_cons_of_mem W hX)
    rcases List.mem_cons.mp hU with rfl | h
    · exact ⟨u, zero n, hu, (linear_sumSubList hUs).zero_mem, by simp⟩
    · exact ⟨zero n, u, (hL W List.mem_cons_self).zero_mem, ih hUs h, by simp⟩

theorem dim_direct {U W : Code n} (hU : Linear U) (hW : Linear W)
    (hdisj : ∀ u, U u → W u → u = zero n) :
    dim (addSub U W) = dim U + dim W := by
  have h := dim_addSub_add_dim_interSub hU hW
  have hzero := (dim_eq_zero_iff (hU.interSub hW)).mpr fun x hx => hdisj x hx.1 hx.2
  rwa [hzero, Nat.add_zero] at h

theorem card_nonzero {U : Code n} (hU : Linear U) :
    card (fun u => U u ∧ u ≠ zero n) = 2 ^ dim U - 1 := by
  have h : card U = card (fun u => u = zero n) + card (fun u => U u ∧ u ≠ zero n) := by
    apply card_split
    · intro u
      by_cases hu : u = zero n
      · subst hu; simp [hU.zero_mem]
      · simp [hu]
    · exact fun _ h h' => h'.2 h
  rw [card_single, card_eq_pow_dim hU] at h
  omega

/-- Nonzero points in the blocks. -/
def simplexSupport (Us : List (Code n)) : Code n :=
  fun u => ∃ U ∈ Us, U u ∧ u ≠ zero n

theorem simplexSupport_cons (U : Code n) (Us : List (Code n)) (u : Word n) :
    simplexSupport (U :: Us) u ↔ (U u ∧ u ≠ zero n) ∨ simplexSupport Us u := by
  simp [simplexSupport]

theorem simplexSupport_sub {Us : List (Code n)} (hL : ∀ U ∈ Us, Linear U) :
    ∀ x, simplexSupport Us x → sumSubList Us x := by
  rintro x ⟨U, hU, hx, _⟩
  exact mem_sumSubList hL hU hx

theorem span_simplexSupport {Us : List (Code n)} (hL : ∀ U ∈ Us, Linear U) :
    span (simplexSupport Us) = sumSubList Us := by
  funext u
  apply propext
  refine ⟨span_le (linear_sumSubList hL) (simplexSupport_sub hL) u, ?_⟩
  induction Us generalizing u with
  | nil => rintro rfl; exact .zero
  | cons U Us ih =>
    rintro ⟨x, y, hx, hy, rfl⟩
    apply span.add
    · by_cases hx0 : x = zero n
      · subst hx0; exact .zero
      · exact .mem ((simplexSupport_cons U Us x).mpr (.inl ⟨hx, hx0⟩))
    · exact span_mono (fun z hz => (simplexSupport_cons U Us z).mpr (.inr hz)) y
        (ih (fun W hW => hL W (List.mem_cons_of_mem U hW)) y hy)

theorem card_simplexSupport {Us : List (Code n)} (hL : ∀ U ∈ Us, Linear U)
    (hd : dim (sumSubList Us) = (Us.map dim).sum) :
    card (simplexSupport Us) = ((Us.map dim).map fun d => 2 ^ d - 1).sum := by
  induction Us with
  | nil => exact card_empty (fun _ => by simp [simplexSupport])
  | cons U Us ih =>
    have hU := hL U List.mem_cons_self
    have hUs : ∀ W ∈ Us, Linear W := fun W hW => hL W (List.mem_cons_of_mem U hW)
    obtain ⟨hdisj, htail⟩ := sumSubList_direct_head U Us hU hUs (by simpa using hd)
    have h := card_split (simplexSupport_cons U Us)
      (fun x hx hy => hx.2 (hdisj x hx.1 (simplexSupport_sub hUs x hy)))
    rw [h, card_nonzero hU, ih hUs htail]
    rfl

/-- Coefficients on the union of punctured subspaces, twisted by `mu`. -/
def simplexSigns (Us : List (Code n)) (mu u : Word n) : Int :=
  if simplexSupport Us u then bsign (dot mu u) else 0

@[simp] theorem simplexSigns_zero (Us : List (Code n)) (mu : Word n) :
    simplexSigns Us mu (zero n) = 0 := by
  simp [simplexSigns, simplexSupport]

@[simp] theorem simplexSigns_ne_zero (Us : List (Code n)) (mu u : Word n) :
    simplexSigns Us mu u ≠ 0 ↔ simplexSupport Us u := by
  unfold simplexSigns
  split
  · exact iff_of_true (bsign_ne_zero _) ‹_›
  · simp [*]

theorem simplexSigns_iff {a : Word n → Int} {Us : List (Code n)} {mu : Word n} :
    a = simplexSigns Us mu ↔
      (∀ u, a u ≠ 0 ↔ simplexSupport Us u) ∧
      (∀ u, a u ≠ 0 → a u = bsign (dot mu u)) := by
  constructor
  · rintro rfl
    refine ⟨simplexSigns_ne_zero Us mu, ?_⟩
    intro u hu
    exact if_pos ((simplexSigns_ne_zero Us mu u).mp hu)
  · rintro ⟨hs, hc⟩
    funext u
    by_cases h : a u = 0
    · have hnot := mt (hs u).mpr (not_not.mpr h)
      simp [simplexSigns, hnot, h]
    · exact (hc u h).trans (if_pos ((hs u).mp h)).symm

theorem simplexSigns_single {U : Code n} (hU : Linear U) (mu lam : Word n) :
    charSum (simplexSigns [U] mu) lam + 1 =
      if perp U (mu ⊞ lam) then (card U : Int) else 0 := by
  rw [← sum_bsign_subspace hU, ← sumInt_single (zero n) 1]
  unfold charSum
  rw [← sumInt_add]
  apply sumInt_congr
  intro u
  by_cases hu0 : u = zero n
  · subst hu0; simp [hU.zero_mem, bsign]
  · simp [simplexSigns, simplexSupport, hu0, dot_add, bsign_xor]
    split <;> simp [*]

theorem simplexSigns_cons {U : Code n} {Us : List (Code n)}
    (hL : ∀ W ∈ Us, Linear W)
    (hdisj : ∀ u, U u → sumSubList Us u → u = zero n) (mu u : Word n) :
    simplexSigns (U :: Us) mu u = simplexSigns [U] mu u + simplexSigns Us mu u := by
  unfold simplexSigns
  rw [simplexSupport_cons, simplexSupport_cons U []]
  have hn : ¬simplexSupport ([] : List (Code n)) u := by simp [simplexSupport]
  by_cases hu : U u ∧ u ≠ zero n
  · have hnot : ¬simplexSupport Us u := fun h =>
      hu.2 (hdisj u hu.1 (simplexSupport_sub hL u h))
    simp [hu, hnot]
  · simp [hu, hn]

/-- Every twist attains the same minimum. Only positive-dimensional
summands are counted toward the excess. -/
theorem simplexSigns_min {Us : List (Code n)} (hL : ∀ U ∈ Us, Linear U)
    (hd : dim (sumSubList Us) = (Us.map dim).sum)
    (hpos : ∀ U ∈ Us, 0 < dim U) (mu : Word n) :
    (∀ lam, -(Us.length : Int) ≤ charSum (simplexSigns Us mu) lam) ∧
    (∃ lam, charSum (simplexSigns Us mu) lam = -(Us.length : Int)) := by
  induction Us with
  | nil =>
    have h (lam : Word n) : charSum (simplexSigns [] mu) lam = 0 :=
      sumInt_of_eq_zero fun _ => by simp [simplexSigns, simplexSupport]
    exact ⟨fun lam => by simp [h], zero n, by simp [h]⟩
  | cons U Us ih =>
    have hU := hL U List.mem_cons_self
    have hUs : ∀ W ∈ Us, Linear W := fun W hW => hL W (List.mem_cons_of_mem U hW)
    obtain ⟨hdisj, htail⟩ := sumSubList_direct_head U Us hU hUs (by simpa using hd)
    obtain ⟨hl, lam, he⟩ := ih hUs htail (fun W hW => hpos W (List.mem_cons_of_mem U hW))
    have hadd := simplexSigns_cons hUs hdisj mu
    have hb (x : Word n) : -1 ≤ charSum (simplexSigns [U] mu) x := by
      have := simplexSigns_single hU mu x
      split at this <;> omega
    constructor
    · intro x
      rw [charSum_add hadd]
      have := hl x
      have := hb x
      simp only [List.length_cons]; omega
    · obtain ⟨v, hv, hv0⟩ : ∃ v, U v ∧ v ≠ zero n := by
        apply card_pos.mp
        rw [card_nonzero hU]
        have : 2 ^ 1 ≤ 2 ^ dim U := Nat.pow_le_pow_right (by decide) (hpos U List.mem_cons_self)
        omega
      have hv' : simplexSigns [U] mu v ≠ 0 :=
        (simplexSigns_ne_zero _ _ _).mpr ⟨U, List.mem_cons_self, hv, hv0⟩
      obtain ⟨x, hx⟩ := charSum_neg (simplexSigns_zero [U] mu) hv'
      obtain ⟨theta, ht⟩ := charSum_glue hU (linear_sumSubList hUs) hdisj hadd
        (fun u hu => by simp [simplexSupport] at hu; exact hu.1)
        (fun u hu => simplexSupport_sub hUs u ((simplexSigns_ne_zero _ _ _).mp hu)) x lam
      exact ⟨theta, by rw [ht, he, List.length_cons]; have := hb x; omega⟩

end
end FJ.BinaryShadows
