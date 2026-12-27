import FJ.CodingTheory.BinaryShadows.Equality

/-!
Corollary 6.1: unimodular integral lattices with a frame of `n` mutually orthogonal roots.

In orthonormal coordinates where the `n` mutually orthogonal roots are `√2 · e_j`,
integrality forces `√2 · Z^n ⊆ L ⊆ 2^{-1/2} · Z^n`. Scaling by `√2` identifies `L`
faithfully with a subset `L : IntVec n → Prop` where the Euclidean inner product is
`(dotInt u v) / 2`, so unimodularity with the root frame is `∀ u, L u ↔ ∀ v, L v → 2 ∣ dotInt u v`.
-/
namespace FJ.BinaryShadows

open Classical
noncomputable section

variable {n : Nat}

abbrev IntVec (n : Nat) := Fin n → Int

def addInt (u v : IntVec n) : IntVec n := fun i => u i + v i
def subInt (u v : IntVec n) : IntVec n := fun i => u i - v i
def scaleInt (c : Int) (u : IntVec n) : IntVec n := fun i => c * u i
def zeroInt (n : Nat) : IntVec n := fun _ => 0
def unitInt (i : Fin n) : IntVec n := fun j => if i = j then 1 else 0

/-- Twice the Euclidean inner product of rescaled lattice vectors `u / √2` and `v / √2`. -/
def dotInt (u v : IntVec n) : Int :=
  listSumInt ((List.finRange n).map fun i => u i * v i)

/-- Coordinatewise reduction modulo 2. -/
def mod2 (u : IntVec n) : Word n := fun i => decide (u i % 2 ≠ 0)

/-- Lift a binary word to `{0, 1}^n ⊂ Z^n`. -/
def lift01 (c : Word n) : IntVec n := fun i => if c i then 1 else 0

/-- Construction A lattice (scaled by `√2`) of a binary code `C`. -/
def ConstructionA (C : Code n) : IntVec n → Prop := fun z => C (mod2 z)

/-- A positive definite integral unimodular lattice of rank `n` with `n` mutually orthogonal
roots (placed at `√2 · e_j`, rescaled by `√2`). -/
def RootFrameLattice (L : IntVec n → Prop) : Prop :=
  ∀ u : IntVec n, L u ↔ ∀ v : IntVec n, L v → 2 ∣ dotInt u v

/-- A characteristic covector `y ∈ L*` (`y · v ≡ v^2 mod 2` for all `v ∈ L`, in scaled coords). -/
def Characteristic (L : IntVec n → Prop) (y : IntVec n) : Prop :=
  L y ∧ ∀ v : IntVec n, L v → 4 ∣ (dotInt y v - dotInt v v)

/-- A unit vector in `L` (squared Euclidean norm `1`, i.e., `dotInt u u = 2`). -/
def LatticeUnit (L : IntVec n → Prop) (u : IntVec n) : Prop :=
  L u ∧ dotInt u u = 2

/-- The binary code `L mod 2` associated with a root-frame lattice `L`. -/
def codeOf (L : IntVec n → Prop) : Code n := fun c => L (lift01 c)

/-- Coordinates not supported by any unit vector of `L`. -/
def nonUnitIdx (L : IntVec n → Prop) : List (Fin n) :=
  indices (fun i : Fin n => ∀ u, LatticeUnit L u → u i = 0)

/-- The rank of the reduced lattice `L_red` obtained by removing all unit lines. -/
def reducedLatticeRank (L : IntVec n → Prop) : Nat :=
  size (fun i : Fin n => ∀ u, LatticeUnit L u → u i = 0)

/-- Embed a vector on the non-unit coordinates into `IntVec n` (zero on unit coordinates). -/
def embedNonUnit (L : IntVec n → Prop) (z : IntVec (reducedLatticeRank L)) : IntVec n :=
  fun i =>
    if hm : i ∈ nonUnitIdx L then
      z ⟨(nonUnitIdx L).idxOf i, List.idxOf_lt_length_of_mem hm⟩
    else 0

/-- The reduced lattice `L_red` on the orthogonal complement of all unit lines. -/
def reducedLattice (L : IntVec n → Prop) : IntVec (reducedLatticeRank L) → Prop :=
  fun z => L (embedNonUnit L z)

/-- Orthogonal sum of `k` copies of the Construction A lattice of `Golay22`. -/
def GolayLatticeSum (k : Nat) : IntVec (22 * k) → Prop :=
  ConstructionA (GolaySum k)

/-- Isometry (additive inner-product-preserving bijection) between two rescaled lattices. -/
def LatticeEquiv {n m : Nat} (L₁ : IntVec n → Prop) (L₂ : IntVec m → Prop) : Prop :=
  ∃ (φ : IntVec n → IntVec m) (ψ : IntVec m → IntVec n),
    (∀ u, L₁ u → L₂ (φ u)) ∧
    (∀ v, L₂ v → L₁ (ψ v)) ∧
    (∀ u, L₁ u → ψ (φ u) = u) ∧
    (∀ v, L₂ v → φ (ψ v) = v) ∧
    (∀ u₁ u₂, L₁ u₁ → L₁ u₂ → φ (addInt u₁ u₂) = addInt (φ u₁) (φ u₂)) ∧
    (∀ u₁ u₂, L₁ u₁ → L₁ u₂ → dotInt (φ u₁) (φ u₂) = dotInt u₁ u₂)

/-! ### Basic `dotInt`, `mod2`, and Construction A lemmas -/

theorem dotInt_comm (u v : IntVec n) : dotInt u v = dotInt v u := by
  unfold dotInt
  congr 1
  apply List.map_congr_left
  intro i _; exact Int.mul_comm _ _

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -a := by omega
    have := Int.mul_nonneg hneg hneg
    have heq : (-a) * (-a) = a * a := Int.neg_mul_neg _ _
    omega

private theorem int_sq_ge_one {a : Int} (h : a ≠ 0) : 1 ≤ a * a := by
  by_cases h1 : 1 ≤ a
  · have h2 := Int.mul_le_mul_of_nonneg_left h1 (by omega : (0 : Int) ≤ 1)
    have h3 := Int.mul_le_mul_of_nonneg_right h1 (by omega : (0 : Int) ≤ a)
    omega
  · have hneg : 1 ≤ -a := by omega
    have h2 := Int.mul_le_mul_of_nonneg_left hneg (by omega : (0 : Int) ≤ 1)
    have h3 := Int.mul_le_mul_of_nonneg_right hneg (by omega : (0 : Int) ≤ -a)
    have heq : (-a) * (-a) = a * a := Int.neg_mul_neg _ _
    omega

private theorem dotInt_add_left (u₁ u₂ v : IntVec n) :
    dotInt (addInt u₁ u₂) v = dotInt u₁ v + dotInt u₂ v := by
  unfold dotInt addInt
  have go : ∀ l : List (Fin n),
      listSumInt (l.map fun i => (u₁ i + u₂ i) * v i) =
      listSumInt (l.map fun i => u₁ i * v i) + listSumInt (l.map fun i => u₂ i * v i) := by
    intro l; induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map_cons, listSumInt_cons]
      rw [ih, Int.add_mul]; omega
  exact go (List.finRange n)

theorem dotInt_sub_left (u₁ u₂ v : IntVec n) :
    dotInt (subInt u₁ u₂) v = dotInt u₁ v - dotInt u₂ v := by
  unfold dotInt subInt
  have go : ∀ l : List (Fin n),
      listSumInt (l.map fun i => (u₁ i - u₂ i) * v i) =
      listSumInt (l.map fun i => u₁ i * v i) - listSumInt (l.map fun i => u₂ i * v i) := by
    intro l; induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map_cons, listSumInt_cons]
      rw [ih, Int.sub_mul]; omega
  exact go (List.finRange n)

theorem dotInt_scale_left (c : Int) (u v : IntVec n) :
    dotInt (scaleInt c u) v = c * dotInt u v := by
  unfold dotInt scaleInt
  have go : ∀ l : List (Fin n),
      listSumInt (l.map fun i => (c * u i) * v i) = c * listSumInt (l.map fun i => u i * v i) := by
    intro l; induction l with
    | nil => simp [listSumInt_nil]
    | cons a l ih =>
      simp only [List.map_cons, listSumInt_cons]
      rw [ih, Int.mul_add, Int.mul_assoc]
  exact go (List.finRange n)

theorem dotInt_unit_left (i : Fin n) (v : IntVec n) :
    dotInt (unitInt i) v = v i := by
  unfold dotInt unitInt
  have go : ∀ l : List (Fin n), l.Nodup →
      listSumInt (l.map fun j => (if i = j then (1 : Int) else 0) * v j) =
      if i ∈ l then v i else 0 := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons a l ih =>
      intro hnd; obtain ⟨hanl, hlnd⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons, listSumInt_cons, ih hlnd]
      by_cases hia : i = a
      · subst hia; simp [hanl]
      · simp [hia]
  simpa [List.mem_finRange] using go (List.finRange n) (List.nodup_finRange n)

theorem mod2_lift01 (c : Word n) : mod2 (lift01 c) = c := by
  funext i; unfold mod2 lift01; cases c i <;> decide

theorem mod2_add (u v : IntVec n) : mod2 (addInt u v) = mod2 u ⊞ mod2 v := by
  funext i; unfold mod2 addInt plus
  have : ∀ a b : Int, decide ((a + b) % 2 ≠ 0) = (decide (a % 2 ≠ 0) ^^ decide (b % 2 ≠ 0)) := by
    intro a b
    have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      (first | (rw [decide_eq_true (by omega), decide_eq_true (by omega), decide_eq_false (by omega)]; rfl)
             | (rw [decide_eq_true (by omega), decide_eq_false (by omega), decide_eq_true (by omega)]; rfl)
             | (rw [decide_eq_false (by omega), decide_eq_true (by omega), decide_eq_true (by omega)]; rfl)
             | (rw [decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false (by omega)]; rfl))
  exact this (u i) (v i)

theorem dotInt_mod2 (u v : IntVec n) :
    2 ∣ dotInt u v ↔ dot (mod2 u) (mod2 v) = false := by
  unfold dotInt dot size indices
  have go : ∀ l : List (Fin n),
      listSumInt (l.map fun i => u i * v i) % 2 =
      ((l.filter fun i => decide (mod2 u i = true ∧ mod2 v i = true)).length : Int) % 2 := by
    intro l; induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map_cons, listSumInt_cons, List.filter_cons]
      have hterm : (u a * v a) % 2 = if mod2 u a = true ∧ mod2 v a = true then 1 else 0 := by
        unfold mod2
        have hu : u a % 2 = 0 ∨ u a % 2 = 1 := by omega
        have hv : v a % 2 = 0 ∨ v a % 2 = 1 := by omega
        rcases hu with hu | hu <;> rcases hv with hv | hv
        · have hm : (u a * v a) % 2 = 0 := by
            rw [Int.mul_emod, hu, hv]; rfl
          simp [hu, hv, hm]
        · have hm : (u a * v a) % 2 = 0 := by
            rw [Int.mul_emod, hu, hv]; rfl
          simp [hu, hv, hm]
        · have hm : (u a * v a) % 2 = 0 := by
            rw [Int.mul_emod, hu, hv]; rfl
          simp [hu, hv, hm]
        · have hm : (u a * v a) % 2 = 1 := by
            rw [Int.mul_emod, hu, hv]; rfl
          simp [hu, hv, hm]
      by_cases hcond : mod2 u a = true ∧ mod2 v a = true
      · rw [if_pos hcond] at hterm
        rw [if_pos (decide_eq_true hcond), List.length_cons]
        omega
      · rw [if_neg hcond] at hterm
        rw [if_neg (by simp [hcond])]
        omega
  have h1 := go (List.finRange n)
  have hfilt : ((List.finRange n).filter fun i => decide (mod2 u i = true ∧ mod2 v i = true)).length =
      ((List.finRange n).filter fun i => @decide ((fun j => mod2 u j = true ∧ mod2 v j = true) i)
        (Classical.propDecidable _)).length :=
    congrArg List.length (List.filter_congr fun i _ => by by_cases h : mod2 u i = true ∧ mod2 v i = true <;> simp [h])
  constructor
  · intro ⟨t, ht⟩
    rw [hfilt] at h1
    apply decide_eq_false
    omega
  · intro hf
    simp only [decide_eq_false_iff_not] at hf
    have hf' : ((List.finRange n).filter fun i => decide (mod2 u i = true ∧ mod2 v i = true)).length % 2 ≠ 1 := by
      rwa [← hfilt] at hf
    exact ⟨listSumInt ((List.finRange n).map fun i => u i * v i) / 2, by omega⟩

theorem dotInt_self_mod4 (v : IntVec n) :
    dotInt v v % 4 = (weight (mod2 v) : Int) % 4 := by
  unfold dotInt weight size indices
  have go : ∀ l : List (Fin n),
      listSumInt (l.map fun i => v i * v i) % 4 =
      ((l.filter fun i => decide (mod2 v i = true)).length : Int) % 4 := by
    intro l; induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map_cons, listSumInt_cons, List.filter_cons]
      have hsq : (v a * v a) % 4 = if mod2 v a = true then 1 else 0 := by
        unfold mod2
        have h4 : v a % 4 = 0 ∨ v a % 4 = 1 ∨ v a % 4 = 2 ∨ v a % 4 = 3 := by omega
        rcases h4 with h4 | h4 | h4 | h4
        · have hm : (v a * v a) % 4 = 0 := by rw [Int.mul_emod, h4]; rfl
          have h2 : v a % 2 = 0 := by omega
          simp [hm, h2]
        · have hm : (v a * v a) % 4 = 1 := by rw [Int.mul_emod, h4]; rfl
          have h2 : v a % 2 = 1 := by omega
          simp [hm, h2]
        · have hm : (v a * v a) % 4 = 0 := by rw [Int.mul_emod, h4]; rfl
          have h2 : v a % 2 = 0 := by omega
          simp [hm, h2]
        · have hm : (v a * v a) % 4 = 1 := by rw [Int.mul_emod, h4]; rfl
          have h2 : v a % 2 = 1 := by omega
          simp [hm, h2]
      by_cases hcond : mod2 v a = true
      · rw [if_pos hcond] at hsq
        rw [if_pos (decide_eq_true hcond), List.length_cons]
        omega
      · rw [if_neg hcond] at hsq
        rw [if_neg (by simp [hcond])]
        omega
  have h1 := go (List.finRange n)
  have hfilt : ((List.finRange n).filter fun i => decide (mod2 v i = true)).length =
      ((List.finRange n).filter fun i => @decide ((fun j => mod2 v j = true) i)
        (Classical.propDecidable _)).length :=
    congrArg List.length (List.filter_congr fun i _ => by cases h : mod2 v i <;> simp [h])
  rwa [hfilt] at h1

theorem dotInt_self_ge_weight (v : IntVec n) :
    (weight (mod2 v) : Int) ≤ dotInt v v := by
  unfold dotInt weight size indices
  have go : ∀ l : List (Fin n),
      ((l.filter fun i => decide (mod2 v i = true)).length : Int) ≤
      listSumInt (l.map fun i => v i * v i) := by
    intro l; induction l with
    | nil => exact Int.le_refl 0
    | cons a l ih =>
      simp only [List.map_cons, listSumInt_cons, List.filter_cons]
      have hsq_nn : 0 ≤ v a * v a := int_sq_nonneg (v a)
      by_cases hcond : mod2 v a = true
      · have hne : v a ≠ 0 := by
          unfold mod2 at hcond; simp only [decide_eq_true_eq] at hcond; omega
        have hsq_ge1 : 1 ≤ v a * v a := int_sq_ge_one hne
        rw [if_pos (decide_eq_true hcond), List.length_cons]
        omega
      · rw [if_neg (by simp [hcond])]
        omega
  have h1 := go (List.finRange n)
  have hfilt : ((List.finRange n).filter fun i => decide (mod2 v i = true)).length =
      ((List.finRange n).filter fun i => @decide ((fun j => mod2 v j = true) i)
        (Classical.propDecidable _)).length :=
    congrArg List.length (List.filter_congr fun i _ => by cases h : mod2 v i <;> simp [h])
  rwa [hfilt] at h1

theorem dotInt_lift01_self (c : Word n) :
    dotInt (lift01 c) (lift01 c) = (weight c : Int) := by
  unfold dotInt lift01 weight size indices
  have go : ∀ l : List (Fin n),
      listSumInt (l.map fun i => (if c i = true then (1 : Int) else 0) * (if c i = true then 1 else 0)) =
      ((l.filter fun i => decide (c i = true)).length : Int) := by
    intro l; induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map_cons, listSumInt_cons, List.filter_cons, ih]
      cases c a <;> simp <;> omega
  have h1 := go (List.finRange n)
  have hfilt : ((List.finRange n).filter fun i => decide (c i = true)).length =
      ((List.finRange n).filter fun i => @decide ((fun j => c j = true) i)
        (Classical.propDecidable _)).length :=
    congrArg List.length (List.filter_congr fun i _ => by cases h : c i <;> simp [h])
  rwa [hfilt] at h1

/-- Every root-frame lattice is `ConstructionA (codeOf L)` with `SelfDual (codeOf L)`. -/
theorem rootFrame_eq_constructionA {L : IntVec n → Prop} (hL : RootFrameLattice L) :
    (∀ u, L u ↔ ConstructionA (codeOf L) u) ∧ SelfDual (codeOf L) := by
  have h2Z : ∀ w : IntVec n, L (scaleInt 2 w) := fun w =>
    (hL _).mpr fun v _ => ⟨dotInt w v, by rw [dotInt_scale_left]⟩
  have hadd : ∀ u v, L u → L v → L (addInt u v) := fun u v hu hv =>
    (hL _).mpr fun w hw => by
      rw [dotInt_add_left]
      obtain ⟨a, ha⟩ := (hL u).mp hu w hw
      obtain ⟨b, hb⟩ := (hL v).mp hv w hw
      exact ⟨a + b, by omega⟩
  have hsub : ∀ u v, L u → L v → L (subInt u v) := fun u v hu hv =>
    (hL _).mpr fun w hw => by
      rw [dotInt_sub_left]
      obtain ⟨a, ha⟩ := (hL u).mp hu w hw
      obtain ⟨b, hb⟩ := (hL v).mp hv w hw
      exact ⟨a - b, by omega⟩
  have hiff : ∀ u, L u ↔ ConstructionA (codeOf L) u := by
    intro u
    let diff : IntVec n := fun i => (u i - lift01 (mod2 u) i) / 2
    have hdiff : u = addInt (lift01 (mod2 u)) (scaleInt 2 diff) := by
      funext i; dsimp only [addInt, scaleInt, diff, lift01, mod2]
      by_cases h : u i % 2 ≠ 0
      · simp only [decide_eq_true h, ↓reduceIte]; omega
      · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]; omega
    have hdiff_sub : lift01 (mod2 u) = subInt u (scaleInt 2 diff) := by
      funext i; have := congrFun hdiff i; dsimp only [addInt, subInt, scaleInt] at this ⊢; omega
    constructor
    · intro hu; unfold ConstructionA codeOf; rw [hdiff_sub]; exact hsub u _ hu (h2Z diff)
    · intro hA; rw [hdiff]; exact hadd _ _ hA (h2Z diff)
  have hSD : SelfDual (codeOf L) := by
    intro c
    constructor
    · intro hc d hd
      have h1 := (dotInt_mod2 (lift01 c) (lift01 d)).mp ((hL _).mp hc _ hd)
      rwa [mod2_lift01, mod2_lift01] at h1
    · intro horth
      apply (hL (lift01 c)).mpr
      intro v hv
      have hmv : codeOf L (mod2 v) := (hiff v).mp hv
      have hd := horth (mod2 v) hmv
      rw [dotInt_mod2, mod2_lift01]
      exact hd
  exact ⟨hiff, hSD⟩

theorem constructionA_rootFrame {C : Code n} (hC : SelfDual C) :
    RootFrameLattice (ConstructionA C) := by
  intro u
  unfold ConstructionA
  constructor
  · intro hu v hv
    rw [dotInt_mod2]
    exact (hC _).mp hu _ hv
  · intro horth
    apply (hC _).mpr
    intro c hc
    have hl : ConstructionA C (lift01 c) := by unfold ConstructionA; rwa [mod2_lift01]
    have h2 := horth (lift01 c) hl
    rw [dotInt_mod2, mod2_lift01] at h2
    exact h2

/-! ### Characteristic covectors and shadow minimum `s(L) = 2 * s(C)` -/

theorem characteristic_iff {L : IntVec n → Prop} (hL : RootFrameLattice L) (y : IntVec n) :
    Characteristic L y ↔
      (∀ i, 2 ∣ y i) ∧ Shadow (codeOf L) (mod2 (fun i => y i / 2)) := by
  obtain ⟨hCA, hSD⟩ := rootFrame_eq_constructionA hL
  have h2Z : ∀ w : IntVec n, L (scaleInt 2 w) := fun w =>
    (hL _).mpr fun v _ => ⟨dotInt w v, by rw [dotInt_scale_left]⟩
  constructor
  · rintro ⟨_, hchar⟩
    have heven : ∀ i : Fin n, 2 ∣ y i := by
      intro i
      have hroot : L (scaleInt 2 (unitInt i)) := h2Z (unitInt i)
      have h4 := hchar _ hroot
      have hd1 : dotInt y (scaleInt 2 (unitInt i)) = 2 * y i := by
        rw [dotInt_comm, dotInt_scale_left, dotInt_unit_left]
      have hd2 : dotInt (scaleInt 2 (unitInt i)) (scaleInt 2 (unitInt i)) = 4 := by
        rw [dotInt_scale_left, dotInt_comm, dotInt_scale_left, dotInt_unit_left]
        simp [unitInt]
      rw [hd1, hd2] at h4
      obtain ⟨t, ht⟩ := h4
      exact ⟨t + 1, by omega⟩
    refine ⟨heven, fun c hc => ?_⟩
    let w : IntVec n := fun i => y i / 2
    have hy_eq : y = scaleInt 2 w := funext fun i => by
      obtain ⟨t, ht⟩ := heven i; dsimp only [scaleInt, w]; omega
    have h4 := hchar (lift01 c) hc
    rw [hy_eq, dotInt_scale_left, dotInt_lift01_self] at h4
    have hdot := dotInt_mod2 w (lift01 c)
    rw [mod2_lift01] at hdot
    have hwc_even : weight c % 2 = 0 := hSD.even hc
    obtain ⟨t, ht⟩ := h4
    cases hd : dot (mod2 w) c
    · have ⟨s, hs⟩ := hdot.mpr hd
      exact (decide_eq_false (by omega)).symm
    · have hnd : ¬2 ∣ dotInt w (lift01 c) := fun h2 => by rw [hdot.mp h2] at hd; exact Bool.noConfusion hd
      have hodd : dotInt w (lift01 c) % 2 = 1 := by
        have : dotInt w (lift01 c) % 2 ≠ 0 := fun h0 => hnd ⟨dotInt w (lift01 c) / 2, by omega⟩
        omega
      exact (decide_eq_true (by omega)).symm
  · rintro ⟨heven, hshad⟩
    let w : IntVec n := fun i => y i / 2
    have hy_eq : y = scaleInt 2 w := funext fun i => by
      obtain ⟨t, ht⟩ := heven i; dsimp only [scaleInt, w]; omega
    refine ⟨hy_eq ▸ h2Z w, fun v hv => ?_⟩
    have hcv : codeOf L (mod2 v) := (hCA v).mp hv
    have hs := hshad (mod2 v) hcv
    have hdot := dotInt_mod2 w v
    have hsq := dotInt_self_mod4 v
    have hwev : weight (mod2 v) % 2 = 0 := hSD.even hcv
    rw [hy_eq, dotInt_scale_left]
    cases hd : dot (mod2 w) (mod2 v)
    · rw [hd] at hs
      have ⟨s, hs2⟩ := hdot.mpr hd
      have hns : ¬(weight (mod2 v) / 2 % 2 = 1) := decide_eq_false_iff_not.mp hs.symm
      exact ⟨(2 * dotInt w v - dotInt v v) / 4, by omega⟩
    · rw [hd] at hs
      have hnd : ¬2 ∣ dotInt w v := fun h2 => by rw [hdot.mp h2] at hd; exact Bool.noConfusion hd
      have hodd : dotInt w v % 2 = 1 := by
        have : dotInt w v % 2 ≠ 0 := fun h0 => hnd ⟨dotInt w v / 2, by omega⟩
        omega
      have hts : weight (mod2 v) / 2 % 2 = 1 := decide_eq_true_eq.mp hs.symm
      exact ⟨(2 * dotInt w v - dotInt v v) / 4, by omega⟩

theorem characteristic_bound_iff {k : Nat} {L : IntVec n → Prop} (hL : RootFrameLattice L) :
    (∀ y, Characteristic L y → (2 * n : Int) ≤ dotInt y y + 16 * k) ↔
    (∀ x, Shadow (codeOf L) x → n ≤ 2 * weight x + 8 * k) := by
  constructor
  · intro hLat x hx
    let y : IntVec n := scaleInt 2 (lift01 x)
    have hy_char : Characteristic L y := (characteristic_iff hL y).mpr ⟨
      fun i => ⟨lift01 x i, rfl⟩,
      by
        have hdiv : (fun i => y i / 2) = lift01 x := funext fun i => by
          dsimp only [y, scaleInt]; omega
        rw [hdiv, mod2_lift01]; exact hx⟩
    have hsq : dotInt y y = 4 * (weight x : Int) := by
      dsimp only [y]
      rw [dotInt_scale_left, dotInt_comm, dotInt_scale_left, dotInt_lift01_self]
      omega
    have hbd := hLat y hy_char
    rw [hsq] at hbd
    omega
  · intro hCode y hy
    obtain ⟨heven, hshad⟩ := (characteristic_iff hL y).mp hy
    let w : IntVec n := fun i => y i / 2
    have hy_eq : y = scaleInt 2 w := funext fun i => by
      obtain ⟨t, ht⟩ := heven i; dsimp only [scaleInt, w]; omega
    have hsq : dotInt y y = 4 * dotInt w w := by
      rw [hy_eq, dotInt_scale_left, dotInt_comm, dotInt_scale_left]
      omega
    have hge := dotInt_self_ge_weight w
    have hbd := hCode (mod2 w) hshad
    omega

/-! ### Units, `reducedLatticeRank L = reducedLength (codeOf L)`, and `reducedLattice L` -/

theorem reducedLatticeRank_eq {L : IntVec n → Prop} (hL : RootFrameLattice L) :
    reducedLatticeRank L = reducedLength (codeOf L) := by
  obtain ⟨hCA, _⟩ := rootFrame_eq_constructionA hL
  unfold reducedLatticeRank reducedLength
  apply size_eq
  intro i
  constructor
  · intro hno c hc hw2
    apply Bool.eq_false_iff.mpr
    intro hci
    have hu : LatticeUnit L (lift01 c) := ⟨hc, by rw [dotInt_lift01_self, hw2]; rfl⟩
    have h0 := hno (lift01 c) hu
    simp [lift01, hci] at h0
  · intro hret u ⟨huL, hu2⟩
    have hcu : codeOf L (mod2 u) := (hCA u).mp huL
    have hge := dotInt_self_ge_weight u
    have hmod4 := dotInt_self_mod4 u
    rw [hu2] at hge hmod4
    have hw2 : weight (mod2 u) = 2 := by omega
    have h0 := hret (mod2 u) hcu hw2
    -- Since `dotInt u u = 2` and `mod2 u` has weight 2, `u` has two `±1` entries (where `mod2 u = true`)
    -- and every other entry must be `0`.
    have hsq0 : u i * u i = 0 := by
      have hge_rest : (weight (mod2 u) : Int) + u i * u i ≤ dotInt u u := by
        unfold dotInt weight size indices
        have go : ∀ l : List (Fin n), l.Nodup →
            ((l.filter fun j => decide (mod2 u j = true)).length : Int) +
              (if i ∈ l then u i * u i else 0) ≤
            listSumInt (l.map fun j => u j * u j) := by
          intro l; induction l with
          | nil => intro _; exact Int.le_refl 0
          | cons a l ih =>
            intro hnd; obtain ⟨hanl, hlnd⟩ := List.nodup_cons.mp hnd
            simp only [List.map_cons, listSumInt_cons, List.filter_cons]
            have hih := ih hlnd
            have hsq_nn : 0 ≤ u a * u a := int_sq_nonneg (u a)
            by_cases hia : i = a
            · subst hia
              rw [if_neg hanl, if_pos List.mem_cons_self] at *
              rw [if_neg (by simp [h0])]
              omega
            · have hm_iff : (i ∈ a :: l) ↔ (i ∈ l) := by simp [hia]
              by_cases hcond : mod2 u a = true
              · have hne : u a ≠ 0 := by
                  unfold mod2 at hcond; simp only [decide_eq_true_eq] at hcond; omega
                have hsq_ge1 : 1 ≤ u a * u a := int_sq_ge_one hne
                rw [if_pos (decide_eq_true hcond), List.length_cons]
                by_cases hil : i ∈ l <;> simp [hm_iff, hil] at hih ⊢ <;> omega
              · rw [if_neg (by simp [hcond])]
                by_cases hil : i ∈ l <;> simp [hm_iff, hil] at hih ⊢ <;> omega
        have h1 := go (List.finRange n) (List.nodup_finRange n)
        simp only [List.mem_finRange, ↓reduceIte] at h1
        have hfilt : ((List.finRange n).filter fun j => decide (mod2 u j = true)).length =
            ((List.finRange n).filter fun j => @decide ((fun a => mod2 u a = true) j)
              (Classical.propDecidable _)).length :=
          congrArg List.length (List.filter_congr fun j _ => by cases h : mod2 u j <;> simp [h])
        rwa [hfilt] at h1
      have hsq_nn : 0 ≤ u i * u i := int_sq_nonneg (u i)
      omega
    rcases Int.mul_eq_zero.mp hsq0 with h | h <;> exact h

private theorem nonUnitIdx_eq_retainedIdx {L : IntVec n → Prop} (hL : RootFrameLattice L) :
    nonUnitIdx L = retainedIdx (codeOf L) := by
  obtain ⟨hCA, _⟩ := rootFrame_eq_constructionA hL
  unfold nonUnitIdx retainedIdx indices
  apply List.filter_congr
  intro i _
  congr 1
  apply propext
  constructor
  · intro hno c hc hw2
    apply Bool.eq_false_iff.mpr
    intro hci
    have hu : LatticeUnit L (lift01 c) := ⟨hc, by rw [dotInt_lift01_self, hw2]; rfl⟩
    have h0 := hno (lift01 c) hu
    simp [lift01, hci] at h0
  · intro hret u ⟨huL, hu2⟩
    have hcu : codeOf L (mod2 u) := (hCA u).mp huL
    have hge := dotInt_self_ge_weight u
    have hmod4 := dotInt_self_mod4 u
    rw [hu2] at hge hmod4
    have hw2 : weight (mod2 u) = 2 := by omega
    have h0 := hret (mod2 u) hcu hw2
    have hsq0 : u i * u i = 0 := by
      have hge_rest : (weight (mod2 u) : Int) + u i * u i ≤ dotInt u u := by
        unfold dotInt weight size indices
        have go : ∀ l : List (Fin n), l.Nodup →
            ((l.filter fun j => decide (mod2 u j = true)).length : Int) +
              (if i ∈ l then u i * u i else 0) ≤
            listSumInt (l.map fun j => u j * u j) := by
          intro l; induction l with
          | nil => intro _; exact Int.le_refl 0
          | cons a l ih =>
            intro hnd; obtain ⟨hanl, hlnd⟩ := List.nodup_cons.mp hnd
            simp only [List.map_cons, listSumInt_cons, List.filter_cons]
            have hih := ih hlnd
            have hsq_nn : 0 ≤ u a * u a := int_sq_nonneg (u a)
            by_cases hia : i = a
            · subst hia
              rw [if_neg hanl, if_pos List.mem_cons_self] at *
              rw [if_neg (by simp [h0])]
              omega
            · have hm_iff : (i ∈ a :: l) ↔ (i ∈ l) := by simp [hia]
              by_cases hcond : mod2 u a = true
              · have hne : u a ≠ 0 := by
                  unfold mod2 at hcond; simp only [decide_eq_true_eq] at hcond; omega
                have hsq_ge1 : 1 ≤ u a * u a := int_sq_ge_one hne
                rw [if_pos (decide_eq_true hcond), List.length_cons]
                by_cases hil : i ∈ l <;> simp [hm_iff, hil] at hih ⊢ <;> omega
              · rw [if_neg (by simp [hcond])]
                by_cases hil : i ∈ l <;> simp [hm_iff, hil] at hih ⊢ <;> omega
        have h1 := go (List.finRange n) (List.nodup_finRange n)
        simp only [List.mem_finRange, ↓reduceIte] at h1
        have hfilt : ((List.finRange n).filter fun j => decide (mod2 u j = true)).length =
            ((List.finRange n).filter fun j => @decide ((fun a => mod2 u a = true) j)
              (Classical.propDecidable _)).length :=
          congrArg List.length (List.filter_congr fun j _ => by cases h : mod2 u j <;> simp [h])
        rwa [hfilt] at h1
      have hsq_nn : 0 ≤ u i * u i := int_sq_nonneg (u i)
      omega
    rcases Int.mul_eq_zero.mp hsq0 with h | h <;> exact h

/-- `reducedLattice L` and `ConstructionA (reducedCode (codeOf L))` are isometric in both directions. -/
theorem reducedLattice_equiv_constructionA {L : IntVec n → Prop} (hL : RootFrameLattice L) :
    LatticeEquiv (reducedLattice L) (ConstructionA (reducedCode (codeOf L))) ∧
    LatticeEquiv (ConstructionA (reducedCode (codeOf L))) (reducedLattice L) := by
  obtain ⟨hCA, hSD⟩ := rootFrame_eq_constructionA hL
  have hrk : reducedLatticeRank L = reducedLength (codeOf L) := reducedLatticeRank_eq hL
  have hidx : nonUnitIdx L = retainedIdx (codeOf L) := nonUnitIdx_eq_retainedIdx hL
  let φ : IntVec (reducedLatticeRank L) → IntVec (reducedLength (codeOf L)) :=
    fun z j => z ⟨j.val, by omega⟩
  let ψ : IntVec (reducedLength (codeOf L)) → IntVec (reducedLatticeRank L) :=
    fun w j => w ⟨j.val, by omega⟩
  have hmod_emb : ∀ z : IntVec (reducedLatticeRank L),
      mod2 (embedNonUnit L z) =
        fun i => if hm : i ∈ retainedIdx (codeOf L) then
          mod2 (φ z) ⟨(retainedIdx (codeOf L)).idxOf i, List.idxOf_lt_length_of_mem hm⟩
        else false := by
    intro z; funext i
    unfold embedNonUnit mod2 φ
    by_cases hm : i ∈ retainedIdx (codeOf L)
    · have hm' : i ∈ nonUnitIdx L := hidx ▸ hm
      simp only [dif_pos hm, dif_pos hm']
      congr 1; congr 1; congr 1; congr 1
      apply Fin.ext
      dsimp only
      exact congrArg (fun l => l.idxOf i) hidx
    · have hm' : i ∉ nonUnitIdx L := fun h => hm (hidx ▸ h)
      simp only [dif_neg hm, dif_neg hm']; decide
  have hres_mod : ∀ z : IntVec (reducedLatticeRank L),
      restrictRetained (codeOf L) (mod2 (embedNonUnit L z)) = mod2 (φ z) := by
    intro z; funext j
    rw [restrictRetained, hmod_emb z]
    dsimp only
    have hmem : retainedPos (codeOf L) j ∈ retainedIdx (codeOf L) := retainedPos_mem (codeOf L) j
    rw [dif_pos hmem]
    congr 1
    apply retainedPos_inj (codeOf L)
    unfold retainedPos
    exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem)
  have hfwd : ∀ z, reducedLattice L z → ConstructionA (reducedCode (codeOf L)) (φ z) := by
    intro z hz
    unfold ConstructionA reducedCode
    exact ⟨mod2 (embedNonUnit L z), (hCA _).mp hz, (hres_mod z).symm⟩
  have hbwd : ∀ w, ConstructionA (reducedCode (codeOf L)) w → reducedLattice L (ψ w) := by
    intro w ⟨c, hc, hcw⟩
    unfold reducedLattice
    rw [hCA]
    unfold ConstructionA
    have hmod_eq : mod2 (embedNonUnit L (ψ w)) =
        fun i => if i ∈ retainedIdx (codeOf L) then c i else false := by
      funext i
      rw [hmod_emb (ψ w)]
      have hφψ : φ (ψ w) = w := funext fun j => rfl
      rw [hφψ, hcw]
      dsimp only
      by_cases hm : i ∈ retainedIdx (codeOf L)
      · rw [dif_pos hm, if_pos hm]
        unfold restrictRetained retainedPos
        congr 1
        exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hm)
      · rw [dif_neg hm, if_neg hm]
    rw [hmod_eq]
    -- Zeroing out deleted coordinates of `c ∈ codeOf L` stays in `codeOf L`.
    -- Apply `reducedCode_selfDual` via `hSD`: `c_ret` has same retained part as `c` and vanishes on deleted coords.
    apply (hSD _).mpr
    intro y hy
    have hres_eq : restrictRetained (codeOf L) (fun i => if i ∈ retainedIdx (codeOf L) then c i else false) =
        restrictRetained (codeOf L) c := by
      funext j; simp [restrictRetained, retainedPos_mem (codeOf L) j]
    -- Since `(reducedCode (codeOf L))` is self-dual, `dot (restrictRetained c) (restrictRetained y) = false`,
    -- and `dot (c_ret) y = dot (restrictRetained c) (restrictRetained y)`.
    have hsdR := reducedCode_selfDual hSD
    have hdotR := (hsdR _).mp ⟨c, hc, rfl⟩ _ ⟨y, hy, rfl⟩
    have hdot_eq : dot (fun i => if i ∈ retainedIdx (codeOf L) then c i else false) y =
        dot (restrictRetained (codeOf L) c) (restrictRetained (codeOf L) y) := by
      unfold dot; congr 3
      have hperm : ((indices fun j : Fin (reducedLength (codeOf L)) =>
          restrictRetained (codeOf L) c j = true ∧ restrictRetained (codeOf L) y j = true).map
          (retainedPos (codeOf L))).Perm
          (indices fun i => (if i ∈ retainedIdx (codeOf L) then c i else false) = true ∧ y i = true) := by
        have hnd : ((indices fun j : Fin (reducedLength (codeOf L)) =>
            restrictRetained (codeOf L) c j = true ∧ restrictRetained (codeOf L) y j = true).map
            (retainedPos (codeOf L))).Nodup := by
          apply List.pairwise_map.mpr
          exact List.Pairwise.imp_of_mem (fun _ _ hne he => hne (retainedPos_inj (codeOf L) he)) (nodup_indices _)
        apply (List.perm_ext_iff_of_nodup hnd (nodup_indices _)).mpr
        intro i; rw [List.mem_map, mem_indices]; constructor
        · rintro ⟨j, hj, rfl⟩
          rw [mem_indices] at hj
          simp [retainedPos_mem (codeOf L) j, restrictRetained] at hj ⊢
          exact hj
        · rintro ⟨hci, hyi⟩
          by_cases hm : i ∈ retainedIdx (codeOf L)
          · simp only [hm, ↓reduceIte] at hci
            obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hm
            exact ⟨⟨idx, hidx⟩, mem_indices.mpr ⟨hci, hyi⟩, rfl⟩
          · simp [hm] at hci
      have := hperm.length_eq; rw [List.length_map] at this; exact this.symm
    rw [hdot_eq]; exact hdotR
  have hdot : ∀ u₁ u₂ : IntVec (reducedLatticeRank L),
      dotInt (φ u₁) (φ u₂) = dotInt u₁ u₂ := by
    intro u₁ u₂
    unfold dotInt φ
    have hmap : ∀ (m₁ m₂ : Nat) (hm : m₁ = m₂) (f₁ : Fin m₁ → Int) (f₂ : Fin m₂ → Int),
        (∀ i : Fin m₁, f₁ i = f₂ ⟨i.val, hm ▸ i.isLt⟩) →
        listSumInt ((List.finRange m₁).map f₁) = listSumInt ((List.finRange m₂).map f₂) := by
      intro m₁ m₂ hm
      subst hm
      intro f₁ f₂ hf
      congr 1; exact List.map_congr_left fun i _ => hf i
    exact hmap _ _ hrk.symm _ _ (fun _ => rfl)
  have hdot_symm : ∀ w₁ w₂ : IntVec (reducedLength (codeOf L)),
      dotInt (ψ w₁) (ψ w₂) = dotInt w₁ w₂ := by
    intro w₁ w₂
    have := hdot (ψ w₁) (ψ w₂)
    have e1 : φ (ψ w₁) = w₁ := funext fun _ => rfl
    have e2 : φ (ψ w₂) = w₂ := funext fun _ => rfl
    rw [e1, e2] at this
    exact this.symm
  exact ⟨⟨φ, ψ, hfwd, hbwd, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, fun u₁ u₂ _ _ => hdot u₁ u₂⟩,
         ⟨ψ, φ, hbwd, hfwd, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, fun w₁ w₂ _ _ => hdot_symm w₁ w₂⟩⟩

/-! ### Rank invariance under `LatticeEquiv` (via `|L / 2 L| = 2^n`) -/

theorem latticeEquiv_trans {n m l : Nat} {L₁ : IntVec n → Prop} {L₂ : IntVec m → Prop}
    {L₃ : IntVec l → Prop} (h₁ : LatticeEquiv L₁ L₂) (h₂ : LatticeEquiv L₂ L₃) :
    LatticeEquiv L₁ L₃ := by
  obtain ⟨φ₁, ψ₁, hf₁, hb₁, hba₁, hab₁, hadd₁, hdot₁⟩ := h₁
  obtain ⟨φ₂, ψ₂, hf₂, hb₂, hba₂, hab₂, hadd₂, hdot₂⟩ := h₂
  refine ⟨fun u => φ₂ (φ₁ u), fun w => ψ₁ (ψ₂ w),
    fun u hu => hf₂ _ (hf₁ u hu),
    fun w hw => hb₁ _ (hb₂ w hw),
    fun u hu => by dsimp only; rw [hba₂ _ (hf₁ u hu), hba₁ u hu],
    fun w hw => by dsimp only; rw [hab₁ _ (hb₂ w hw), hab₂ w hw],
    fun u₁ u₂ h₁ h₂ => by dsimp only; rw [hadd₁ u₁ u₂ h₁ h₂, hadd₂ _ _ (hf₁ u₁ h₁) (hf₁ u₂ h₂)],
    fun u₁ u₂ h₁ h₂ => by dsimp only; rw [hdot₂ _ _ (hf₁ u₁ h₁) (hf₁ u₂ h₂), hdot₁ u₁ u₂ h₁ h₂]⟩

/-- Any two `ConstructionA` lattices of self-dual codes that are `LatticeEquiv` have the same rank,
proved by counting `L / 2 L` (`2^n` elements via a complement `K` of `C` in `Word n`). -/
private theorem constructionA_rank_le_of_equiv {n m : Nat} {C₁ : Code n} {C₂ : Code m}
    (hC₁ : SelfDual C₁) (hC₂ : SelfDual C₂)
    (heq : LatticeEquiv (ConstructionA C₁) (ConstructionA C₂)) : n ≤ m := by
  obtain ⟨φ, ψ, hf, hb, hba, hab, hadd, _⟩ := heq
  have hCA_add : ∀ {r : Nat} {C : Code r}, SelfDual C → ∀ u v, ConstructionA C u → ConstructionA C v →
      ConstructionA C (addInt u v) := fun hC u v hu hv => by
    unfold ConstructionA; rw [mod2_add]; exact hC.linear.add_mem hu hv
  have hCA_sub : ∀ {r : Nat} {C : Code r}, SelfDual C → ∀ u v, ConstructionA C u → ConstructionA C v →
      ConstructionA C (subInt u v) := fun hC u v hu hv => by
    unfold ConstructionA
    have hmod_sub : mod2 (subInt u v) = mod2 u ⊞ mod2 v := by
      funext i; unfold mod2 subInt plus; dsimp only
      have ha : u i % 2 = 0 ∨ u i % 2 = 1 := by omega
      have hb' : v i % 2 = 0 ∨ v i % 2 = 1 := by omega
      rcases ha with ha | ha <;> rcases hb' with hb' | hb' <;>
        (first | (rw [decide_eq_true (by omega), decide_eq_true (by omega), decide_eq_false (by omega)]; rfl)
               | (rw [decide_eq_true (by omega), decide_eq_false (by omega), decide_eq_true (by omega)]; rfl)
               | (rw [decide_eq_false (by omega), decide_eq_true (by omega), decide_eq_true (by omega)]; rfl)
               | (rw [decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false (by omega)]; rfl))
    rw [hmod_sub]; exact hC.linear.add_mem hu hv
  -- Complement `K₁` of `C₁` in `Word n`, and `K₂` of `C₂` in `Word m`
  have hV1 : Linear (fun _ : Word n => True) := ⟨trivial, fun _ _ => trivial⟩
  have hV2 : Linear (fun _ : Word m => True) := ⟨trivial, fun _ _ => trivial⟩
  obtain ⟨K₁, hK₁, _, hK₁_disj, hK₁_sum⟩ := exists_complement hC₁.linear hV1 (fun _ _ => trivial)
  obtain ⟨K₂, hK₂, _, hK₂_disj, hK₂_sum⟩ := exists_complement hC₂.linear hV2 (fun _ _ => trivial)
  -- Representative map `rep c b = lift01 c + 2 * lift01 b`
  let rep {r : Nat} (c b : Word r) : IntVec r := addInt (lift01 c) (scaleInt 2 (lift01 b))
  have hrep_mem : ∀ {r : Nat} {C : Code r} {c b : Word r}, C c → ConstructionA C (rep c b) := by
    intro r C c b hc
    unfold ConstructionA rep
    have hmod : mod2 (addInt (lift01 c) (scaleInt 2 (lift01 b))) = c := by
      funext i; unfold mod2 addInt scaleInt lift01
      cases c i <;> cases b i <;> decide
    rwa [hmod]
  -- Every `w ∈ ConstructionA C₂` has a unique representative `(c, b) ∈ C₂ × K₂` mod `2 * ConstructionA C₂`.
  have hclass2 : ∀ w : IntVec m, ConstructionA C₂ w →
      ∃ c b : Word m, C₂ c ∧ K₂ b ∧ ∃ v, ConstructionA C₂ v ∧ subInt w (rep c b) = scaleInt 2 v := by
    intro w hw
    let c := mod2 w
    have hc : C₂ c := hw
    let z : IntVec m := fun i => (w i - lift01 c i) / 2
    have hz_eq : subInt w (lift01 c) = scaleInt 2 z := by
      funext i; dsimp only [subInt, scaleInt, z, lift01, c, mod2]
      by_cases h : w i % 2 ≠ 0
      · simp only [decide_eq_true h, ↓reduceIte]; omega
      · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]; omega
    obtain ⟨c', b, hc', hbK, hcb⟩ := (hK₂_sum (mod2 z)).mpr trivial
    refine ⟨c, b, hc, hbK, subInt z (lift01 b), ?_, ?_⟩
    · unfold ConstructionA
      have hm : mod2 (subInt z (lift01 b)) = c' := by
        funext i
        have h1 : mod2 (subInt z (lift01 b)) i = (mod2 z i ^^ b i) := by
          unfold mod2 subInt lift01
          have hzi : z i % 2 = 0 ∨ z i % 2 = 1 := by omega
          rcases hzi with hzi | hzi <;> cases b i <;>
            simp only [↓reduceIte, Bool.false_eq_true] <;>
            (first | (rw [decide_eq_true (by omega), decide_eq_true (by omega)]; rfl)
                   | (rw [decide_eq_true (by omega), decide_eq_false (by omega)]; rfl)
                   | (rw [decide_eq_false (by omega), decide_eq_true (by omega)]; rfl)
                   | (rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl))
        rw [h1, hcb, plus_apply, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      rwa [hm]
    · funext i
      have h1 := congrFun hz_eq i
      dsimp only [subInt, rep, addInt, scaleInt] at h1 ⊢
      omega
  -- Map `(c, b) ∈ C₁ × K₁` to its unique `(c₂, b₂) ∈ C₂ × K₂` via `φ (rep c b)`.
  let toPair2 (p : Word n × Word n) : Word m × Word m :=
    if h : C₁ p.1 then
      let w := φ (rep p.1 p.2)
      have hw : ConstructionA C₂ w := hf _ (hrep_mem h)
      (Classical.choose (hclass2 w hw), Classical.choose (Classical.choose_spec (hclass2 w hw)))
    else (zero m, zero m)
  -- `toPair2` is INJECTIVE on `{(c, b) | C₁ c ∧ K₁ b}`.
  have hinj : ∀ p₁ p₂ : Word n × Word n,
      (C₁ p₁.1 ∧ K₁ p₁.2) → (C₁ p₂.1 ∧ K₁ p₂.2) → toPair2 p₁ = toPair2 p₂ → p₁ = p₂ := by
    rintro ⟨c₁, b₁⟩ ⟨c₂, b₂⟩ ⟨hc₁, hb₁⟩ ⟨hc₂, hb₂⟩ heq_p
    dsimp only [toPair2] at heq_p
    rw [dif_pos hc₁, dif_pos hc₂] at heq_p
    have hw1 : ConstructionA C₂ (φ (rep c₁ b₁)) := hf _ (hrep_mem hc₁)
    have hw2 : ConstructionA C₂ (φ (rep c₂ b₂)) := hf _ (hrep_mem hc₂)
    obtain ⟨_, _, v₁, hv₁, hd₁⟩ := Classical.choose_spec (Classical.choose_spec (hclass2 _ hw1))
    obtain ⟨_, _, v₂, hv₂, hd₂⟩ := Classical.choose_spec (Classical.choose_spec (hclass2 _ hw2))
    have hc_eq := congrArg Prod.fst heq_p
    have hb_eq := congrArg Prod.snd heq_p
    dsimp only at hc_eq hb_eq
    have hrep_same : rep (Classical.choose (hclass2 _ hw1))
        (Classical.choose (Classical.choose_spec (hclass2 _ hw1))) =
        rep (Classical.choose (hclass2 _ hw2))
        (Classical.choose (Classical.choose_spec (hclass2 _ hw2))) :=
      congr (congrArg rep hc_eq) hb_eq
    rw [← hrep_same] at hd₂
    -- Therefore `φ (rep c₁ b₁) - φ (rep c₂ b₂) = 2 * (v₁ - v₂)` with `v₁ - v₂ ∈ ConstructionA C₂`.
    let dv := subInt v₁ v₂
    have hdv : ConstructionA C₂ dv := hCA_sub hC₂ v₁ v₂ hv₁ hv₂
    have hdiff_phi : φ (rep c₁ b₁) = addInt (φ (rep c₂ b₂)) (addInt dv dv) := by
      funext i
      have h1 := congrFun hd₁ i; have h2 := congrFun hd₂ i
      dsimp only [subInt, scaleInt, addInt, dv] at h1 h2 ⊢; omega
    -- Pull back via `ψ`! Note `φ (addInt u₁ u₂) = addInt (φ u₁) (φ u₂)` so `rep c₁ b₁ = rep c₂ b₂ + 2 * ψ dv`.
    have hpsi_dv : ConstructionA C₁ (ψ dv) := hb dv hdv
    have hsum_L1 : ConstructionA C₁ (addInt (rep c₂ b₂) (addInt (ψ dv) (ψ dv))) :=
      hCA_add hC₁ _ _ (hrep_mem hc₂) (hCA_add hC₁ _ _ hpsi_dv hpsi_dv)
    have hphi_eq : φ (rep c₁ b₁) = φ (addInt (rep c₂ b₂) (addInt (ψ dv) (ψ dv))) := by
      rw [hadd _ _ (hrep_mem hc₂) (hCA_add hC₁ _ _ hpsi_dv hpsi_dv),
          hadd _ _ hpsi_dv hpsi_dv, hab dv hdv, hdiff_phi]
    have hrep_eq : rep c₁ b₁ = addInt (rep c₂ b₂) (addInt (ψ dv) (ψ dv)) := by
      have := congrArg ψ hphi_eq
      rwa [hba _ (hrep_mem hc₁), hba _ hsum_L1] at this
    -- Reduce `hrep_eq` mod 2 to get `c₁ = c₂`.
    have hc12 : c₁ = c₂ := by
      funext i
      have hi := congrFun hrep_eq i
      dsimp only [rep, addInt, scaleInt, lift01] at hi
      cases h1 : c₁ i <;> cases h2 : c₂ i <;> cases h3 : b₁ i <;> cases h4 : b₂ i <;>
        simp [h1, h2, h3, h4] at hi <;> first | rfl | omega
    subst hc12
    -- Cancel `lift01 c₁` and divide by 2 to get `lift01 b₁ - lift01 b₂ = ψ dv ∈ ConstructionA C₁`.
    have hb_mod : b₁ ⊞ b₂ = mod2 (ψ dv) := by
      funext i
      have hi := congrFun hrep_eq i
      dsimp only [rep, addInt, scaleInt, lift01] at hi
      unfold plus mod2
      cases h1 : b₁ i <;> cases h2 : b₂ i <;> simp [h1, h2] at hi ⊢ <;> omega
    have hb_in_C : C₁ (b₁ ⊞ b₂) := hb_mod ▸ hpsi_dv
    have hb_in_K : K₁ (b₁ ⊞ b₂) := hK₁.add_mem hb₁ hb₂
    have hb0 : b₁ ⊞ b₂ = zero n := hK₁_disj _ hb_in_C hb_in_K
    have hb12 : b₁ = b₂ := by
      have := congrArg (· ⊞ b₂) hb0; rwa [plus_assoc, plus_self, plus_zero, zero_plus] at this
    subst hb12; rfl
  -- Compare cardinalities of `C₁ × K₁` (`2^n`) and `C₂ × K₂` (`2^m`).
  let L1 : List (Word n × Word n) := (wlist C₁).flatMap fun c => (wlist K₁).map fun b => (c, b)
  let L2 : List (Word m × Word m) := (wlist C₂).flatMap fun c => (wlist K₂).map fun b => (c, b)
  have hprod_len : ∀ {r : Nat} (A B : Code r),
      ((wlist A).flatMap fun c => (wlist B).map fun b => (c, b)).length = card A * card B := by
    intro r A B
    have go : ∀ (l₁ : List (Word r)) (l₂ : List (Word r)),
        (l₁.flatMap fun c => l₂.map fun b => (c, b)).length = l₁.length * l₂.length := by
      intro l₁ l₂; induction l₁ with
      | nil => simp
      | cons a l₁ ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih]
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    exact go (wlist A) (wlist B)
  have hprod_mem : ∀ {r : Nat} {A B : Code r} (p : Word r × Word r),
      p ∈ ((wlist A).flatMap fun c => (wlist B).map fun b => (c, b)) ↔ A p.1 ∧ B p.2 := by
    intro r A B ⟨c, b⟩
    simp only [List.mem_flatMap, List.mem_map, mem_wlist, Prod.mk.injEq]
    constructor
    · rintro ⟨c', hc', b', hb', rfl, rfl⟩; exact ⟨hc', hb'⟩
    · rintro ⟨hc, hb⟩; exact ⟨c, hc, b, hb, rfl, rfl⟩
  have hL1_nd : L1.Nodup := by
    have go : ∀ (l₁ l₂ : List (Word n)), l₁.Nodup → l₂.Nodup →
        (l₁.flatMap fun c => l₂.map fun b => (c, b)).Nodup := by
      intro l₁ l₂ h1 h2
      induction l₁ with
      | nil => simp
      | cons a l₁ ih =>
        obtain ⟨hanl, hl1nd⟩ := List.nodup_cons.mp h1
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨List.Pairwise.map _ (by intro _ _ hne he; exact hne (congrArg Prod.snd he)) h2,
          ih hl1nd, ?_⟩
        intro x hx y hy hxy
        subst hxy
        obtain ⟨b, _, hbx⟩ := List.mem_map.mp hx
        obtain ⟨c, hcl, hcy_map⟩ := List.mem_flatMap.mp hy
        obtain ⟨b', _, hcy⟩ := List.mem_map.mp hcy_map
        have hac : c = a := congrArg Prod.fst (hcy.trans hbx.symm)
        exact hanl (hac ▸ hcl)
    exact go (wlist C₁) (wlist K₁) (nodup_wlist C₁) (nodup_wlist K₁)
  have hmap_nd : (L1.map toPair2).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem (fun h1 h2 hne he =>
      hne (hinj _ _ ((hprod_mem _).mp h1) ((hprod_mem _).mp h2) he)) hL1_nd
  have hsub : ∀ q ∈ L1.map toPair2, q ∈ L2 := by
    intro q hq
    obtain ⟨⟨c, b⟩, hcb, rfl⟩ := List.mem_map.mp hq
    obtain ⟨hc, _⟩ := (hprod_mem (c, b)).mp hcb
    apply (hprod_mem _).mpr
    dsimp only [toPair2]
    rw [dif_pos hc]
    have hw : ConstructionA C₂ (φ (rep c b)) := hf _ (hrep_mem hc)
    obtain ⟨hc2, hb2, _⟩ := Classical.choose_spec (Classical.choose_spec (hclass2 _ hw))
    exact ⟨hc2, hb2⟩
  have hlen_le := hmap_nd.length_le_of_subset hsub
  rw [List.length_map, hprod_len C₁ K₁, hprod_len C₂ K₂,
      card_eq_pow_dim hC₁.linear, card_eq_pow_dim hK₁,
      card_eq_pow_dim hC₂.linear, card_eq_pow_dim hK₂,
      ← Nat.pow_add, ← Nat.pow_add] at hlen_le
  have hdim1 : dim C₁ + dim K₁ = n := by
    have hg := dim_addSub_add_dim_interSub hC₁.linear hK₁
    have htop : dim (addSub C₁ K₁) = n := by
      rw [dim_unique (hC₁.linear.addSub hK₁) (by rw [card_eq hK₁_sum, card_all])]
    have hinter : dim (interSub C₁ K₁) = 0 :=
      (dim_eq_zero_iff (hC₁.linear.interSub hK₁)).mpr fun u ⟨h1, h2⟩ => hK₁_disj u h1 h2
    omega
  have hdim2 : dim C₂ + dim K₂ = m := by
    have hg := dim_addSub_add_dim_interSub hC₂.linear hK₂
    have htop : dim (addSub C₂ K₂) = m := by
      rw [dim_unique (hC₂.linear.addSub hK₂) (by rw [card_eq hK₂_sum, card_all])]
    have hinter : dim (interSub C₂ K₂) = 0 :=
      (dim_eq_zero_iff (hC₂.linear.interSub hK₂)).mpr fun u ⟨h1, h2⟩ => hK₂_disj u h1 h2
    omega
  rw [hdim1, hdim2] at hlen_le
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hlen_le

theorem constructionA_rank_eq_of_equiv {n m : Nat} {C₁ : Code n} {C₂ : Code m}
    (hC₁ : SelfDual C₁) (hC₂ : SelfDual C₂)
    (heq : LatticeEquiv (ConstructionA C₁) (ConstructionA C₂)) : n = m := by
  have hle1 := constructionA_rank_le_of_equiv hC₁ hC₂ heq
  obtain ⟨φ, ψ, hf, hb, hba, hab, hadd, hdot⟩ := heq
  have hsymm : LatticeEquiv (ConstructionA C₂) (ConstructionA C₁) := by
    refine ⟨ψ, φ, hb, hf, hab, hba, ?_, ?_⟩
    · intro v₁ v₂ h1 h2
      have h1' := hb v₁ h1; have h2' := hb v₂ h2
      have hsum1 : ConstructionA C₁ (addInt (ψ v₁) (ψ v₂)) := by
        unfold ConstructionA; rw [mod2_add]; exact hC₁.linear.add_mem h1' h2'
      have hsum2 : ConstructionA C₂ (addInt v₁ v₂) := by
        unfold ConstructionA; rw [mod2_add]; exact hC₂.linear.add_mem h1 h2
      have hphi := hadd (ψ v₁) (ψ v₂) h1' h2'
      rw [hab v₁ h1, hab v₂ h2] at hphi
      have := congrArg ψ hphi
      rw [hba _ hsum1] at this
      exact this.symm
    · intro v₁ v₂ h1 h2
      rw [← hdot (ψ v₁) (ψ v₂) (hb v₁ h1) (hb v₂ h2), hab v₁ h1, hab v₂ h2]
  have hle2 := constructionA_rank_le_of_equiv hC₂ hC₁ hsymm
  omega

/-- Equivalent binary codes have isometric Construction A lattices. -/
theorem constructionA_equiv_of_code_equiv {n m : Nat} {C₁ : Code n} {C₂ : Code m}
    (heq : Equivalent C₁ C₂) :
    LatticeEquiv (ConstructionA C₁) (ConstructionA C₂) := by
  obtain ⟨f, g, hgf, hfg, hiff⟩ := heq
  let φ : IntVec n → IntVec m := fun u j => u (g j)
  let ψ : IntVec m → IntVec n := fun v i => v (f i)
  have hmod_phi : ∀ u : IntVec n, mod2 (φ u) = fun j => mod2 u (g j) := fun _ => rfl
  have hmod_psi : ∀ v : IntVec m, mod2 (ψ v) = fun i => mod2 v (f i) := fun _ => rfl
  have hdot : ∀ u₁ u₂ : IntVec n, dotInt (φ u₁) (φ u₂) = dotInt u₁ u₂ := by
    intro u₁ u₂
    unfold dotInt φ
    have hperm : ((List.finRange n).map f).Perm (List.finRange m) := by
      have hnd : ((List.finRange n).map f).Nodup := by
        apply List.pairwise_map.mpr
        exact List.Pairwise.imp_of_mem (fun _ _ hne he => hne (by
          have := congrArg g he; rwa [hgf, hgf] at this)) (List.nodup_finRange n)
      apply (List.perm_ext_iff_of_nodup hnd (List.nodup_finRange m)).mpr
      intro j; rw [List.mem_map]; simp only [List.mem_finRange, true_and, iff_true]
      exact ⟨g j, hfg j⟩
    have hsum_perm : ∀ {α : Type _} {l₁ l₂ : List α} (h : l₁.Perm l₂) (F : α → Int),
        listSumInt (l₁.map F) = listSumInt (l₂.map F) := by
      intro α l₁ l₂ h F
      induction h with
      | nil => rfl
      | cons a _ ih => simp only [List.map_cons, listSumInt_cons, ih]
      | swap a b l => simp only [List.map_cons, listSumInt_cons]; omega
      | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    rw [← hsum_perm hperm (fun j => u₁ (g j) * u₂ (g j)), List.map_map]
    congr 1; apply List.map_congr_left; intro i _
    dsimp only [Function.comp_apply]; rw [hgf i]
  refine ⟨φ, ψ, ?_, ?_, ?_, ?_, fun _ _ _ _ => rfl, fun u₁ u₂ _ _ => hdot u₁ u₂⟩
  · intro u hu; unfold ConstructionA; rw [hmod_phi]; exact (hiff (mod2 u)).mp hu
  · intro v hv; unfold ConstructionA; rw [hmod_psi]
    have h1 := (hiff (fun i => mod2 v (f i))).mpr (by
      have : (fun j => mod2 v (f (g j))) = mod2 v := funext fun j => by rw [hfg j]
      rwa [this])
    exact h1
  · intro u _; funext i; dsimp only [φ, ψ]; rw [hgf i]
  · intro v _; funext j; dsimp only [φ, ψ]; rw [hfg j]

/-! ### Corollary 6.1: Rank bound and equality classification for root-frame lattices -/

/-- Corollary 6.1 (inequality): if a unimodular integral lattice `L` of rank `n` has `n` mutually
orthogonal roots and characteristic-covector minimum `s(L) ≥ n - 8k`, then `rk L_red ≤ 22k`. -/
theorem root_frame_bound {k : Nat} {L : IntVec n → Prop} (hL : RootFrameLattice L)
    (long : ∀ y, Characteristic L y → (2 * n : Int) ≤ dotInt y y + 16 * k) :
    reducedLatticeRank L ≤ 22 * k := by
  obtain ⟨_, hSD⟩ := rootFrame_eq_constructionA hL
  have hcode : ∀ x, Shadow (codeOf L) x → n ≤ 2 * weight x + 8 * k :=
    (characteristic_bound_iff hL).mp long
  rw [reducedLatticeRank_eq hL]
  -- Apply `sharp_length` via `reducedCode_shadow_iff` + `reduced_code`.
  have hlong_red := (reducedCode_shadow_iff hSD).mp hcode
  have hSD_red := reducedCode_selfDual hSD
  have hred := reducedCode_reduced hSD
  obtain ⟨x, hx, least⟩ := exists_shadow_min hSD_red
  have hlead : ∀ c, reducedCode (codeOf L) c → weight x ≤ weight (x ⊞ c) :=
    fun c hc => least _ (Shadow.add hSD_red hx hc)
  -- `22 * weight x ≤ 7 * reducedLength (codeOf L)` via `anticode` + `information`
  let W := indices (fun i : Fin (reducedLength (codeOf L)) => x i = true)
  let D := cut (reducedCode (codeOf L)) W
  have hmax : ∀ y, D y → weight y ≤ reducedLength (codeOf L) - 2 * weight x := by
    intro y hy
    have hlow := hlead _ (hSD_red.linear.add_mem hy.1 hSD_red.one)
    have hrw : x ⊞ (y ⊞ one (reducedLength (codeOf L))) = (x ⊞ y) ⊞ one (reducedLength (codeOf L)) := by
      funext i; simp [plus_apply]
    rw [hrw] at hlow
    have hcomp : weight ((x ⊞ y) ⊞ one (reducedLength (codeOf L))) + weight (x ⊞ y) = reducedLength (codeOf L) := by
      have ha := weight_add_linear (x ⊞ y) (one (reducedLength (codeOf L)))
      have h1 : weight (one (reducedLength (codeOf L))) = reducedLength (codeOf L) := by
        simpa [weight, one] using (size_all (n := reducedLength (codeOf L)))
      rw [h1, size_eq (q := fun i => (x ⊞ y) i = true) (fun _ => by simp [one])] at ha
      unfold weight at *; omega
    have hadd := weight_add_linear x y
    rw [size_empty (fun i ⟨hxi, hyi⟩ => by
      have := hy.2 i (mem_indices.mpr hxi); rw [this] at hyi; exact Bool.noConfusion hyi)] at hadd
    omega
  obtain ⟨s, kill, le⟩ := anticode (hSD_red.linear.cut W) hmax
  have info := hSD_red.information (W ++ s) (by rw [cut_append]; exact kill)
  rw [List.length_append] at info
  have hact : size (active D) + weight x = reducedLength (codeOf L) := by
    have hcompl := size_compl (fun i : Fin (reducedLength (codeOf L)) => x i = true)
    have heq_act : size (active D) = size (fun i : Fin (reducedLength (codeOf L)) => ¬x i = true) := by
      apply size_eq; intro i; constructor
      · rintro ⟨c, hcD, hci⟩ hxi
        have := hcD.2 i (mem_indices.mpr hxi); rw [this] at hci; exact Bool.noConfusion hci
      · intro hnx
        have hxi : x i = false := Bool.eq_false_iff.mpr hnx
        apply Classical.byContradiction; intro hna
        obtain ⟨c, hcC, hce⟩ := hSD_red.extend W (unit i) (fun y hy => by
          rw [dot_unit]; exact inactive hna hy)
        have heq_f : ∀ a, x a = false → c a = decide (i = a) := fun a ha =>
          hce a (fun hm => by have := mem_indices.mp hm; rw [ha] at this; exact Bool.noConfusion this)
        have hwt_c : weight c = size (fun a => x a = true ∧ c a = true) + 1 := by
          rw [← size_single i]; apply size_split
          · intro a; cases ha : x a
            · simp [heq_f a ha]; exact eq_comm
            · simp only [true_and]
              exact ⟨Or.inl, fun h1 => h1.elim id (by rintro rfl; rw [hxi] at ha; exact Bool.noConfusion ha)⟩
          · intro a ha hb; subst hb; rw [hxi] at ha; exact Bool.noConfusion ha.1
        have hl2 := hlead c hcC
        have ha2 := weight_add_linear x c
        have hev := hSD_red.even hcC
        exact hred c hcC (by omega)
    unfold weight at *; omega
  have hcomp_x := hlead _ hSD_red.one
  have htot_x : weight (x ⊞ one (reducedLength (codeOf L))) + weight x = reducedLength (codeOf L) := by
    have ha := weight_add_linear x (one (reducedLength (codeOf L)))
    have h1 : weight (one (reducedLength (codeOf L))) = reducedLength (codeOf L) := by
      simpa [weight, one] using (size_all (n := reducedLength (codeOf L)))
    rw [h1, size_eq (q := fun i => x i = true) (fun _ => by simp [one])] at ha
    unfold weight at *; omega
  have hshort := hlong_red x hx
  change reducedLength (codeOf L) ≤ 2 * (weight x + s.length) at info
  change 8 * s.length + 16 * size (active D) ≤ _ at le
  omega

/-- Corollary 6.1 (equality): under the hypotheses of `root_frame_bound`, equality
`reducedLatticeRank L = 22 * k` holds iff `reducedLattice L` is isometric to `GolayLatticeSum k`. -/
theorem root_frame_eq {k : Nat} {L : IntVec n → Prop} (hL : RootFrameLattice L)
    (long : ∀ y, Characteristic L y → (2 * n : Int) ≤ dotInt y y + 16 * k) :
    reducedLatticeRank L = 22 * k ↔ LatticeEquiv (reducedLattice L) (GolayLatticeSum k) := by
  obtain ⟨_, hSD⟩ := rootFrame_eq_constructionA hL
  have hcode : ∀ x, Shadow (codeOf L) x → n ≤ 2 * weight x + 8 * k :=
    (characteristic_bound_iff hL).mp long
  obtain ⟨heq_red, heq_symm⟩ := reducedLattice_equiv_constructionA hL
  constructor
  · intro hrk
    rw [reducedLatticeRank_eq hL] at hrk
    have hce : Equivalent (reducedCode (codeOf L)) (GolaySum k) :=
      (sharp_length_eq hSD hcode).mp hrk
    exact latticeEquiv_trans heq_red (constructionA_equiv_of_code_equiv hce)
  · intro hlat
    have hcomp := latticeEquiv_trans heq_symm hlat
    have hrk := constructionA_rank_eq_of_equiv (reducedCode_selfDual hSD) (golaySum_selfDual k) hcomp
    rw [reducedLatticeRank_eq hL]
    exact hrk

/-- Converse properties of `GolayLatticeSum k`: it is a root-frame lattice of rank `22 * k`
with no units (reduced) and characteristic-covector minimum `s(L) = 14 * k = 22 * k - 8 * k`. -/
theorem golayLatticeSum_properties (k : Nat) :
    RootFrameLattice (GolayLatticeSum k) ∧
    reducedLatticeRank (GolayLatticeSum k) = 22 * k ∧
    (∀ y, Characteristic (GolayLatticeSum k) y → (2 * (22 * k) : Int) ≤ dotInt y y + 16 * k) := by
  have hRF : RootFrameLattice (GolayLatticeSum k) := constructionA_rootFrame (golaySum_selfDual k)
  have hcodeOf : codeOf (GolayLatticeSum k) = GolaySum k := by
    funext c; unfold codeOf GolayLatticeSum ConstructionA; rw [mod2_lift01]
  refine ⟨hRF, ?_, ?_⟩
  · rw [reducedLatticeRank_eq hRF, hcodeOf]
    unfold reducedLength
    rw [size_eq (q := fun _ => True) (fun i => iff_true_intro fun c hc hw =>
      (golaySum_reduced k c hc hw).elim), size_all]
  · change ∀ y, Characteristic (GolayLatticeSum k) y → (2 * ((22 * k : Nat) : Int)) ≤ dotInt y y + 16 * k
    rw [characteristic_bound_iff hRF, hcodeOf]
    intro x hx
    have h7k := (golaySum_shadow_min k).1 x hx
    omega

end
end FJ.BinaryShadows
