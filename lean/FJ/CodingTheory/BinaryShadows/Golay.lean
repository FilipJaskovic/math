import FJ.CodingTheory.BinaryShadows.Linear

/-!
The binary `[15, 4, 8]` simplex code, the `[15, 11, 3]` Hamming code,
the explicit weight-modulo-four isometry `phi0 : Hamming15 / Simplex4 → Word 7`,
the shorter binary Golay code `Golay22`, its `k`-fold direct sum `GolaySum k`,
and the triple incidence and spanning lemmas of Sections 4 and 5.
-/
namespace FJ.BinaryShadows

open Classical
noncomputable section

/-! ### Computable weight and dot product bridges for small fixed lengths -/

def wtB {n : Nat} (x : Word n) : Nat :=
  ((List.finRange n).filter (fun i => x i)).length

def dotB {n : Nat} (x y : Word n) : Bool :=
  decide (((List.finRange n).filter (fun i => x i && y i)).length % 2 = 1)

theorem weight_eq_wtB {n : Nat} (x : Word n) : weight x = wtB x := by
  unfold weight size indices wtB
  apply congrArg List.length
  apply List.filter_congr
  intro i _
  cases h : x i <;> simp [h]

theorem dot_eq_dotB {n : Nat} (x y : Word n) : dot x y = dotB x y := by
  unfold dot size indices dotB
  congr 3
  apply congrArg List.length
  apply List.filter_congr
  intro i _
  cases h1 : x i <;> cases h2 : y i <;> simp [h1, h2]

/-! ### The 15 nonzero vectors of `Word 4`, `Simplex4`, and `Hamming15` -/

/-- Explicit bijection between `Fin 15` and nonzero vectors of `Word 4`. -/
def label (i : Fin 15) : Word 4 :=
  fun j => ((i.val + 1) / (2 ^ j.val)) % 2 == 1

def unlabelNat (u : Word 4) : Nat :=
  (if u 0 then 1 else 0) + (if u 1 then 2 else 0) +
  (if u 2 then 4 else 0) + (if u 3 then 8 else 0)

theorem unlabelNat_label (i : Fin 15) : unlabelNat (label i) = i.val + 1 := by
  revert i; decide

theorem unlabelNat_eq_zero_iff (u : Word 4) : unlabelNat u = 0 ↔ u = zero 4 := by
  unfold unlabelNat
  constructor
  · intro h
    have h0 : u 0 = false := by cases h' : u 0 <;> simp [h'] at h ⊢
    have h1 : u 1 = false := by cases h' : u 1 <;> simp [h'] at h ⊢
    have h2 : u 2 = false := by cases h' : u 2 <;> simp [h'] at h ⊢
    have h3 : u 3 = false := by cases h' : u 3 <;> simp [h'] at h ⊢
    funext j; rcases j with ⟨jv, hjv⟩
    match jv with
    | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
  · rintro rfl; rfl

theorem unlabelNat_lt (u : Word 4) : unlabelNat u < 16 := by
  unfold unlabelNat
  cases u 0 <;> cases u 1 <;> cases u 2 <;> cases u 3 <;> decide

theorem label_ne_zero (i : Fin 15) : label i ≠ zero 4 := by
  intro h
  have h1 := unlabelNat_label i
  have h2 := (unlabelNat_eq_zero_iff (label i)).mpr h
  omega

theorem label_inj {i j : Fin 15} (h : label i = label j) : i = j := by
  have h1 := unlabelNat_label i
  have h2 := unlabelNat_label j
  rw [h] at h1
  exact Fin.ext (by omega)

theorem label_surj {u : Word 4} (hu : u ≠ zero 4) : ∃ i : Fin 15, label i = u := by
  have hpos : 0 < unlabelNat u := by
    apply Nat.pos_of_ne_zero
    intro h0
    exact hu ((unlabelNat_eq_zero_iff u).mp h0)
  have hlt := unlabelNat_lt u
  refine ⟨⟨unlabelNat u - 1, by omega⟩, ?_⟩
  have hdec : ∀ (b0 b1 b2 b3 : Bool) (j : Fin 4),
      let m := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0)
      0 < m →
      (((m - 1) + 1) / (2 ^ j.val) % 2 == 1) =
        match j with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 := by
    decide
  funext j
  have h1 := hdec (u 0) (u 1) (u 2) (u 3) j hpos
  change (((unlabelNat u - 1) + 1) / (2 ^ j.val) % 2 == 1) = u j
  rw [show unlabelNat u = (if u 0 then 1 else 0) + (if u 1 then 2 else 0) +
      (if u 2 then 4 else 0) + (if u 3 then 8 else 0) from rfl]
  rw [h1]
  rcases j with ⟨jv, hjv⟩
  match jv with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl

/-- The binary `[15, 4, 8]` simplex code. -/
def Simplex4 : Code 15 :=
  fun v => ∃ a : Word 4, ∀ i : Fin 15, v i = dot a (label i)

/-- The binary `[15, 11, 3]` Hamming code (dual of `Simplex4`). -/
def Hamming15 : Code 15 := perp Simplex4

theorem linear_simplex4 : Linear Simplex4 where
  zero_mem := ⟨zero 4, fun _ => by simp [zero]⟩
  add_mem := by
    rintro _ _ ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a ⊞ b, fun i => by simp [plus_apply, ha i, hb i, dot_add]⟩

theorem linear_hamming15 : Linear Hamming15 := Linear.perp Simplex4

theorem simplex4_weight {v : Word 15} (hv : Simplex4 v) (hne : v ≠ zero 15) :
    weight v = 8 := by
  obtain ⟨a, ha⟩ := hv
  have ha0 : a ≠ zero 4 := by
    intro h0; apply hne; funext i; rw [ha i, h0, dot_zero_left]; rfl
  -- Count `u : Word 4` with `dot a u = true`: exactly half of `Word 4`, i.e. 8.
  obtain ⟨j, haj⟩ := exists_true_of_ne_zero ha0
  have hhalf : card (fun u : Word 4 => dot a u = true) = 8 := by
    have hsplit : card (fun u : Word 4 => dot a u = true) +
        card (fun u : Word 4 => dot a u = false) = 16 := by
      have h := card_compl (fun u : Word 4 => dot a u = true)
      have heq : card (fun u : Word 4 => ¬dot a u = true) = card (fun u : Word 4 => dot a u = false) :=
        card_eq fun u => by cases dot a u <;> simp
      rw [heq] at h; exact h
    have hbij : card (fun u : Word 4 => dot a u = true) =
        card (fun u : Word 4 => dot a u = false) := by
      apply card_biject (fun u => u ⊞ unit j) (fun u => u ⊞ unit j)
      · intro u hu; rw [dot_add_right, dot_comm a (unit j), dot_unit, haj, hu]; rfl
      · intro u hu; rw [dot_add_right, dot_comm a (unit j), dot_unit, haj, hu]; rfl
      · intro u _; simp [plus_assoc]
      · intro u _; simp [plus_assoc]
    omega
  -- Bijection between `{i : Fin 15 | v i = true}` and `{u : Word 4 | dot a u = true}` via `label`
  have hlist : ((indices fun i : Fin 15 => v i = true).map label).Perm
      (wlist fun u : Word 4 => dot a u = true) := by
    have hnd : ((indices fun i : Fin 15 => v i = true).map label).Nodup := by
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp_of_mem (fun _ _ hne' he => hne' (label_inj he)) (nodup_indices _)
    apply (List.perm_ext_iff_of_nodup hnd (nodup_wlist _)).mpr
    intro u
    rw [List.mem_map, mem_wlist]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [mem_indices, ha i] at hi
      exact hi
    · intro hu
      have hu0 : u ≠ zero 4 := by
        intro hz; rw [hz, dot_zero_right] at hu; exact Bool.noConfusion hu
      obtain ⟨i, rfl⟩ := label_surj hu0
      exact ⟨i, mem_indices.mpr (by rw [ha i]; exact hu), rfl⟩
  have hlen := hlist.length_eq
  rw [List.length_map] at hlen
  exact hlen.trans hhalf

theorem simplex4_sub_hamming15 {v : Word 15} (hv : Simplex4 v) : Hamming15 v := by
  intro u hu
  have hsum := weight_add_linear v u
  have hv8 : weight v = 0 ∨ weight v = 8 := by
    by_cases h : v = zero 15
    · left; rw [h, weight_zero]
    · right; exact simplex4_weight hv h
  have hu8 : weight u = 0 ∨ weight u = 8 := by
    by_cases h : u = zero 15
    · left; rw [h, weight_zero]
    · right; exact simplex4_weight hu h
  have huv8 : weight (v ⊞ u) = 0 ∨ weight (v ⊞ u) = 8 := by
    by_cases h : v ⊞ u = zero 15
    · left; rw [h, weight_zero]
    · right; exact simplex4_weight (linear_simplex4.add_mem hv hu) h
  unfold dot
  apply decide_eq_false
  omega

theorem dim_simplex4 : dim Simplex4 = 4 := by
  apply dim_unique linear_simplex4
  have hbij : card Simplex4 = card (fun _ : Word 4 => True) := by
    apply card_biject
      (fun v => Classical.choose (show ∃ a : Word 4, Simplex4 v → ∀ i, v i = dot a (label i) from
        if h : Simplex4 v then ⟨Classical.choose h, fun _ => Classical.choose_spec h⟩
        else ⟨zero 4, fun hv => (h hv).elim⟩))
      (fun a i => dot a (label i))
    · intro _ _; trivial
    · intro a _; exact ⟨a, fun _ => rfl⟩
    · intro v hv
      funext i
      have hspec := Classical.choose_spec (show ∃ a : Word 4, Simplex4 v → ∀ i, v i = dot a (label i) from
        if h : Simplex4 v then ⟨Classical.choose h, fun _ => Classical.choose_spec h⟩
        else ⟨zero 4, fun hv => (h hv).elim⟩) hv i
      exact hspec.symm
    · intro a _
      have hv : Simplex4 (fun i => dot a (label i)) := ⟨a, fun _ => rfl⟩
      have hspec := Classical.choose_spec (show ∃ b : Word 4, Simplex4 (fun i => dot a (label i)) →
        ∀ i, dot a (label i) = dot b (label i) from
        if h : Simplex4 (fun i => dot a (label i)) then ⟨Classical.choose h, fun _ => Classical.choose_spec h⟩
        else ⟨zero 4, fun hv' => (h hv').elim⟩) hv
      funext j
      obtain ⟨i, hi⟩ := label_surj (u := unit j) (by
        intro h; have := congrFun h j; simp [unit, zero] at this)
      have h1 := hspec i
      rw [hi, dot_comm, dot_unit, dot_comm, dot_unit] at h1
      exact h1.symm
  rw [hbij, card_all]

theorem dim_hamming15 : dim Hamming15 = 11 := by
  have h := dim_add_dim_perp linear_simplex4
  rw [dim_simplex4] at h
  change 4 + dim Hamming15 = 15 at h
  omega

theorem hamming15_min_weight {v : Word 15} (hv : Hamming15 v) (hne : v ≠ zero 15) :
    3 ≤ weight v := by
  have hpos : 0 < weight v := weight_pos_iff.mpr hne
  apply Classical.byContradiction
  intro hlt
  have h12 : weight v = 1 ∨ weight v = 2 := by omega
  rcases h12 with h1 | h2
  · obtain ⟨i, hi⟩ := exists_true_of_ne_zero hne
    have hvi : v = unit i := by
      funext j
      by_cases hji : j = i
      · subst hji; simp [hi, unit]
      · simp only [unit, Ne.symm hji, decide_false]
        apply Bool.eq_false_iff.mpr
        intro hj
        have hle : size (fun a => a = i) + size (fun a => a = j) ≤ weight v :=
          size_disjoint (by rintro _ rfl; exact hi) (by rintro _ rfl; exact hj) (by rintro _ rfl; exact Ne.symm hji)
        rw [size_single, size_single] at hle; omega
    obtain ⟨k, hk⟩ := exists_true_of_ne_zero (label_ne_zero i)
    have hs : Simplex4 (fun a => dot (unit k) (label a)) := ⟨unit k, fun _ => rfl⟩
    have hd := hv _ hs
    rw [hvi, dot_unit, dot_unit] at hd
    rw [hk] at hd
    exact Bool.noConfusion hd
  · obtain ⟨i, hi⟩ := exists_true_of_ne_zero hne
    have hex_j : ∃ j, j ≠ i ∧ v j = true := by
      apply Classical.byContradiction
      intro hno
      have heq : weight v = 1 := by
        unfold weight
        rw [size_eq (q := fun a => a = i) (fun a => ⟨fun ha => Classical.byContradiction fun hne' => hno ⟨a, hne', ha⟩,
          by rintro rfl; exact hi⟩), size_single]
      omega
    obtain ⟨j, hji, hj⟩ := hex_j
    have hvij : v = unit i ⊞ unit j := by
      funext a
      by_cases hai : a = i
      · subst hai; simp [hi, unit, hji]
      · by_cases haj : a = j
        · subst haj; simp [hj, unit, Ne.symm hji]
        · have hva : v a = false := by
            apply Bool.eq_false_iff.mpr
            intro ha
            have hle : size (fun b => b = i ∨ b = j) + size (fun b => b = a) ≤ weight v :=
              size_disjoint (by rintro _ (rfl | rfl) <;> assumption) (by rintro _ rfl; exact ha)
                (by rintro _ (rfl | rfl) h; exact hai h.symm; exact haj h.symm)
            have h2' : size (fun b => b = i ∨ b = j) = 2 := by
              rw [size_split (p := fun b => b = i) (q := fun b => b = j) (fun _ => Iff.rfl)
                (by rintro _ rfl h; exact hji h.symm), size_single, size_single]
            rw [h2', size_single] at hle; omega
          simp [hva, unit, Ne.symm hai, Ne.symm haj]
    have hne_lab : label i ≠ label j := fun h => hji (label_inj h).symm
    have hex_k : ∃ k : Fin 4, label i k ≠ label j k := by
      apply Classical.byContradiction
      intro h; apply hne_lab; funext k; exact Classical.byContradiction fun hne' => h ⟨k, hne'⟩
    obtain ⟨k, hk⟩ := hex_k
    have hs : Simplex4 (fun a => dot (unit k) (label a)) := ⟨unit k, fun _ => rfl⟩
    have hd := hv _ hs
    rw [hvij, dot_add, dot_unit, dot_unit, dot_unit, dot_unit] at hd
    cases h1' : label i k <;> cases h2' : label j k <;> simp [h1', h2'] at hk hd

/-! ### Explicit weight-mod-4 isometry `phi0 : Hamming15 / Simplex4 → Word 7` -/

def quadMon (a b : Fin 4) : Word 15 := fun i => label i a && label i b

def m12 : Word 15 := quadMon 0 1
def m34 : Word 15 := quadMon 2 3
def m13 : Word 15 := quadMon 0 2
def m24 : Word 15 := quadMon 1 3
def m14 : Word 15 := quadMon 0 3
def m23 : Word 15 := quadMon 1 2

def word7Of (l : List (Fin 7)) : Word 7 := fun j => l.contains j

def a1 : Word 7 := word7Of [0, 1, 2, 3]
def b1 : Word 7 := word7Of [0, 4, 5, 6]
def a2 : Word 7 := word7Of [1, 2, 4, 5]
def b2 : Word 7 := word7Of [1, 3, 4, 5]
def a3 : Word 7 := word7Of [2, 3, 4, 6]
def b3 : Word 7 := word7Of [2, 3, 5, 6]

/-- Basis of `Hamming15 / Simplex4` (index `Fin 7`). -/
def hamBasis (k : Fin 7) : Word 15 :=
  match k with
  | ⟨0, _⟩ => m12
  | ⟨1, _⟩ => m34
  | ⟨2, _⟩ => m13
  | ⟨3, _⟩ => m24
  | ⟨4, _⟩ => m14
  | ⟨5, _⟩ => m23
  | ⟨6, _⟩ => one 15

/-- Dual partner index in `Fin 7` for the hyperbolic basis `(0↔1, 2↔3, 4↔5, 6↔6)`. -/
def hypPartner (k : Fin 7) : Fin 7 :=
  match k with
  | ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨0, by decide⟩
  | ⟨2, _⟩ => ⟨3, by decide⟩
  | ⟨3, _⟩ => ⟨2, by decide⟩
  | ⟨4, _⟩ => ⟨5, by decide⟩
  | ⟨5, _⟩ => ⟨4, by decide⟩
  | ⟨6, _⟩ => ⟨6, by decide⟩

/-- Hyperbolic basis of `Word 7` matching `hamBasis`. -/
def targetBasis (k : Fin 7) : Word 7 :=
  match k with
  | ⟨0, _⟩ => a1
  | ⟨1, _⟩ => b1
  | ⟨2, _⟩ => a2
  | ⟨3, _⟩ => b2
  | ⟨4, _⟩ => a3
  | ⟨5, _⟩ => b3
  | ⟨6, _⟩ => one 7

theorem dot_word4 (a b : Word 4) :
    dot a b = ((a 0 && b 0) ^^ (a 1 && b 1) ^^ (a 2 && b 2) ^^ (a 3 && b 3)) := by
  rw [dot_eq_dotB]
  unfold dotB
  have hfr : List.finRange 4 = [0, 1, 2, 3] := by decide
  rw [hfr]
  simp only [List.filter_cons, List.filter_nil]
  cases a 0 <;> cases b 0 <;> cases a 1 <;> cases b 1 <;>
    cases a 2 <;> cases b 2 <;> cases a 3 <;> cases b 3 <;> rfl

theorem hamBasis_in_hamming : ∀ k : Fin 7, Hamming15 (hamBasis k) := by
  have hcheck : ∀ k : Fin 7, ∀ j : Fin 4,
      dotB (hamBasis k) (fun i => label i j) = false := by decide
  intro k u ⟨a, ha⟩
  have hu : u = (if a 0 then (fun i => label i 0) else zero 15) ⊞
      (if a 1 then (fun i => label i 1) else zero 15) ⊞
      (if a 2 then (fun i => label i 2) else zero 15) ⊞
      (if a 3 then (fun i => label i 3) else zero 15) := by
    funext i
    rw [ha i, dot_word4]
    cases a 0 <;> cases a 1 <;> cases a 2 <;> cases a 3 <;>
      simp [plus_apply, zero]
  rw [hu]
  repeat rw [dot_add_right]
  have h0 : dot (hamBasis k) (if a 0 then (fun i => label i 0) else zero 15) = false := by
    cases a 0
    · exact dot_zero_right _
    · rw [dot_eq_dotB]; exact hcheck k 0
  have h1 : dot (hamBasis k) (if a 1 then (fun i => label i 1) else zero 15) = false := by
    cases a 1
    · exact dot_zero_right _
    · rw [dot_eq_dotB]; exact hcheck k 1
  have h2 : dot (hamBasis k) (if a 2 then (fun i => label i 2) else zero 15) = false := by
    cases a 2
    · exact dot_zero_right _
    · rw [dot_eq_dotB]; exact hcheck k 2
  have h3 : dot (hamBasis k) (if a 3 then (fun i => label i 3) else zero 15) = false := by
    cases a 3
    · exact dot_zero_right _
    · rw [dot_eq_dotB]; exact hcheck k 3
  simp [h0, h1, h2, h3]

theorem hamBasis_dot : ∀ j k : Fin 7, dot (hamBasis j) (hamBasis k) = decide (k = hypPartner j) := by
  intro j k
  rw [dot_eq_dotB]
  revert j k
  decide

theorem targetBasis_dot : ∀ j k : Fin 7, dot (targetBasis j) (targetBasis k) = decide (k = hypPartner j) := by
  intro j k
  rw [dot_eq_dotB]
  revert j k
  decide

theorem hamBasis_weight_mod4 : ∀ k : Fin 7, weight (hamBasis k) % 4 = weight (targetBasis k) % 4 := by
  intro k
  rw [weight_eq_wtB, weight_eq_wtB]
  revert k
  decide

theorem hypPartner_invol (k : Fin 7) : hypPartner (hypPartner k) = k := by
  revert k; decide

/-- Explicit linear map `phi0 : Word 15 → Word 7` descending to an isometry `Hamming15 / Simplex4 ≃ Word 7`. -/
def phi0 (v : Word 15) : Word 7 :=
  (List.finRange 7).foldr (fun k acc => if dotB v (hamBasis (hypPartner k)) then targetBasis k ⊞ acc else acc) (zero 7)

/-- Explicit right inverse `psi0 : Word 7 → Word 15` into `Hamming15`. -/
def psi0 (y : Word 7) : Word 15 :=
  (List.finRange 7).foldr (fun k acc => if dotB y (targetBasis (hypPartner k)) then hamBasis k ⊞ acc else acc) (zero 15)

private theorem foldr_plus_add {m n : Nat} (l : List (Fin m)) (f : Fin m → Word n) (c₁ c₂ : Fin m → Bool) :
    l.foldr (fun k acc => if c₁ k ^^ c₂ k then f k ⊞ acc else acc) (zero n) =
    l.foldr (fun k acc => if c₁ k then f k ⊞ acc else acc) (zero n) ⊞
    l.foldr (fun k acc => if c₂ k then f k ⊞ acc else acc) (zero n) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons, ih]
    cases c₁ a <;> cases c₂ a <;>
      simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
        ↓reduceIte, Bool.false_eq_true] <;>
      funext i <;> simp only [plus_apply] <;>
      generalize f a i = x <;>
      generalize (l.foldr (fun k acc => if c₁ k = true then f k ⊞ acc else acc) (zero n)) i = y <;>
      generalize (l.foldr (fun k acc => if c₂ k = true then f k ⊞ acc else acc) (zero n)) i = z <;>
      cases x <;> cases y <;> cases z <;> rfl

private theorem foldr_dot_left {m n : Nat} (l : List (Fin m)) (f : Fin m → Word n) (c : Fin m → Bool) (w : Word n) :
    dot (l.foldr (fun k acc => if c k then f k ⊞ acc else acc) (zero n)) w =
    l.foldr (fun k acc => if c k then dot (f k) w ^^ acc else acc) false := by
  induction l with
  | nil => exact dot_zero_left w
  | cons a l ih =>
    simp only [List.foldr_cons]
    cases hca : c a
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
    · simp only [↓reduceIte, dot_add, ih]

private theorem foldr_single {m n : Nat} (l : List (Fin m)) (hnd : l.Nodup) (f : Fin m → Word n) (j : Fin m) :
    l.foldr (fun k acc => if decide (k = j) then f k ⊞ acc else acc) (zero n) =
    if j ∈ l then f j else zero n := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨hanl, hlnd⟩ := List.nodup_cons.mp hnd
    simp only [List.foldr_cons, ih hlnd]
    by_cases haj : a = j
    · subst haj; simp [hanl]
    · have hne : j ≠ a := Ne.symm haj
      simp [haj, hne]

theorem phi0_add (u v : Word 15) : phi0 (u ⊞ v) = phi0 u ⊞ phi0 v := by
  unfold phi0
  have hc : ∀ k, dotB (u ⊞ v) (hamBasis (hypPartner k)) =
      (dotB u (hamBasis (hypPartner k)) ^^ dotB v (hamBasis (hypPartner k))) := by
    intro k; rw [← dot_eq_dotB, ← dot_eq_dotB, ← dot_eq_dotB, dot_add]
  simp only [hc]
  exact foldr_plus_add (List.finRange 7) targetBasis _ _

theorem phi0_zero : phi0 (zero 15) = zero 7 := by
  have := phi0_add (zero 15) (zero 15)
  simp only [plus_self] at this
  exact this

theorem psi0_add (x y : Word 7) : psi0 (x ⊞ y) = psi0 x ⊞ psi0 y := by
  unfold psi0
  have hc : ∀ k, dotB (x ⊞ y) (targetBasis (hypPartner k)) =
      (dotB x (targetBasis (hypPartner k)) ^^ dotB y (targetBasis (hypPartner k))) := by
    intro k; rw [← dot_eq_dotB, ← dot_eq_dotB, ← dot_eq_dotB, dot_add]
  simp only [hc]
  exact foldr_plus_add (List.finRange 7) hamBasis _ _

theorem psi0_mem_hamming (y : Word 7) : Hamming15 (psi0 y) := by
  unfold psi0
  have go : ∀ l : List (Fin 7),
      Hamming15 (l.foldr (fun k acc => if dotB y (targetBasis (hypPartner k)) then hamBasis k ⊞ acc else acc) (zero 15)) := by
    intro l
    induction l with
    | nil => exact linear_hamming15.zero_mem
    | cons a l ih =>
      simp only [List.foldr_cons]
      split
      · exact linear_hamming15.add_mem (hamBasis_in_hamming a) ih
      · exact ih
  exact go (List.finRange 7)

theorem phi0_simplex {v : Word 15} (hv : Simplex4 v) : phi0 v = zero 7 := by
  unfold phi0
  have h0 : ∀ k, dotB v (hamBasis (hypPartner k)) = false := by
    intro k
    rw [← dot_eq_dotB, dot_comm]
    exact hamBasis_in_hamming (hypPartner k) v hv
  simp only [h0, Bool.false_eq_true, ↓reduceIte]
  have go : ∀ l : List (Fin 7), l.foldr (fun _ acc => acc) (zero 7) = zero 7 := by
    intro l; induction l with | nil => rfl | cons _ _ ih => exact ih
  exact go (List.finRange 7)

theorem phi0_hamBasis (j : Fin 7) : phi0 (hamBasis j) = targetBasis j := by
  unfold phi0
  have hc : ∀ k, dotB (hamBasis j) (hamBasis (hypPartner k)) = decide (k = j) := by
    intro k
    rw [← dot_eq_dotB, hamBasis_dot]
    by_cases hkj : k = j
    · subst hkj; simp
    · have hne : hypPartner k ≠ hypPartner j := fun h => hkj (by
        have := congrArg hypPartner h; rwa [hypPartner_invol, hypPartner_invol] at this)
      simp [hkj, hne]
  simp only [hc]
  rw [foldr_single (List.finRange 7) (List.nodup_finRange 7) targetBasis j]
  simp [List.mem_finRange]

theorem psi0_targetBasis (j : Fin 7) : psi0 (targetBasis j) = hamBasis j := by
  unfold psi0
  have hc : ∀ k, dotB (targetBasis j) (targetBasis (hypPartner k)) = decide (k = j) := by
    intro k
    rw [← dot_eq_dotB, targetBasis_dot]
    by_cases hkj : k = j
    · subst hkj; simp
    · have hne : hypPartner k ≠ hypPartner j := fun h => hkj (by
        have := congrArg hypPartner h; rwa [hypPartner_invol, hypPartner_invol] at this)
      simp [hkj, hne]
  simp only [hc]
  rw [foldr_single (List.finRange 7) (List.nodup_finRange 7) hamBasis j]
  simp [List.mem_finRange]

theorem targetBasis_repr (y : Word 7) :
    (List.finRange 7).foldr (fun k acc => if dotB y (targetBasis (hypPartner k)) then targetBasis k ⊞ acc else acc) (zero 7) = y := by
  -- Pair with each target basis vector. These pairings determine a vector of length seven.
  have hbasis_perp : ∀ z : Word 7, (∀ j : Fin 7, dot z (targetBasis j) = false) → z = zero 7 := by
    intro z hz
    -- Check explicitly on Fin 7: solve for z 0 .. z 6 from the 7 equations.
    have h0 : dotB z a1 = false := by rw [← dot_eq_dotB]; exact hz ⟨0, by decide⟩
    have h1 : dotB z b1 = false := by rw [← dot_eq_dotB]; exact hz ⟨1, by decide⟩
    have h2 : dotB z a2 = false := by rw [← dot_eq_dotB]; exact hz ⟨2, by decide⟩
    have h3 : dotB z b2 = false := by rw [← dot_eq_dotB]; exact hz ⟨3, by decide⟩
    have h4 : dotB z a3 = false := by rw [← dot_eq_dotB]; exact hz ⟨4, by decide⟩
    have h5 : dotB z b3 = false := by rw [← dot_eq_dotB]; exact hz ⟨5, by decide⟩
    have h6 : dotB z (one 7) = false := by rw [← dot_eq_dotB]; exact hz ⟨6, by decide⟩
    -- 128 cases of z 0 .. z 6.
    have hall : ∀ (c0 c1 c2 c3 c4 c5 c6 : Bool),
        let w : Word 7 := fun j => match j with
          | ⟨0, _⟩ => c0 | ⟨1, _⟩ => c1 | ⟨2, _⟩ => c2 | ⟨3, _⟩ => c3
          | ⟨4, _⟩ => c4 | ⟨5, _⟩ => c5 | ⟨6, _⟩ => c6
        ((dotB w a1 || dotB w b1 || dotB w a2 || dotB w b2 || dotB w a3 || dotB w b3 || dotB w (one 7)) ||
         !(c0 || c1 || c2 || c3 || c4 || c5 || c6)) = true := by
      decide
    have hzw : z = fun j => match j with
        | ⟨0, _⟩ => z 0 | ⟨1, _⟩ => z 1 | ⟨2, _⟩ => z 2 | ⟨3, _⟩ => z 3
        | ⟨4, _⟩ => z 4 | ⟨5, _⟩ => z 5 | ⟨6, _⟩ => z 6 := by
      funext j; rcases j with ⟨jv, hjv⟩
      match jv with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl
    rw [hzw] at h0 h1 h2 h3 h4 h5 h6
    have hres := hall (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6)
    simp only [h0, h1, h2, h3, h4, h5, h6, Bool.or_false, Bool.false_or, Bool.not_eq_true'] at hres
    funext j; rcases j with ⟨jv, hjv⟩
    cases e0 : z 0 <;> cases e1 : z 1 <;> cases e2 : z 2 <;> cases e3 : z 3 <;>
      cases e4 : z 4 <;> cases e5 : z 5 <;> cases e6 : z 6 <;>
      simp [e0, e1, e2, e3, e4, e5, e6] at hres
    match jv with
    | 0 => exact e0 | 1 => exact e1 | 2 => exact e2 | 3 => exact e3
    | 4 => exact e4 | 5 => exact e5 | 6 => exact e6
  let lhs := (List.finRange 7).foldr
    (fun k acc => if dotB y (targetBasis (hypPartner k)) then targetBasis k ⊞ acc else acc) (zero 7)
  have hdiff : lhs ⊞ y = zero 7 := by
    apply hbasis_perp
    intro j
    rw [dot_add]
    have hlhs : dot lhs (targetBasis j) = dot y (targetBasis j) := by
      dsimp only [lhs]
      rw [foldr_dot_left]
      have hterm : ∀ k : Fin 7, dot (targetBasis k) (targetBasis j) = decide (k = hypPartner j) := by
        intro k; rw [targetBasis_dot]
        by_cases h : k = hypPartner j
        · subst h; simp [hypPartner_invol]
        · have : j ≠ hypPartner k := fun h' => h (by rw [h', hypPartner_invol])
          simp [h, this]
      have hfold : ∀ (l : List (Fin 7)), l.Nodup →
          l.foldr (fun k acc => if dotB y (targetBasis (hypPartner k)) then
            dot (targetBasis k) (targetBasis j) ^^ acc else acc) false =
          if hypPartner j ∈ l then dotB y (targetBasis j) else false := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons a l ih =>
          intro hnd
          obtain ⟨hanl, hlnd⟩ := List.nodup_cons.mp hnd
          simp only [List.foldr_cons, ih hlnd, hterm a]
          by_cases ha : a = hypPartner j
          · subst ha
            simp only [decide_true, ↓reduceIte, hanl, hypPartner_invol, List.mem_cons, true_or]
            cases dotB y (targetBasis j) <;> rfl
          · have hne : hypPartner j ≠ a := Ne.symm ha
            simp [ha, hne]
      rw [hfold (List.finRange 7) (List.nodup_finRange 7)]
      simp [List.mem_finRange, ← dot_eq_dotB]
    rw [hlhs, Bool.xor_self]
  have := congrArg (· ⊞ y) hdiff
  simpa [plus_assoc] using this

theorem phi0_psi0 (y : Word 7) : phi0 (psi0 y) = y := by
  have hlin : ∀ l : List (Fin 7),
      phi0 (l.foldr (fun k acc => if dotB y (targetBasis (hypPartner k)) then hamBasis k ⊞ acc else acc) (zero 15)) =
      l.foldr (fun k acc => if dotB y (targetBasis (hypPartner k)) then targetBasis k ⊞ acc else acc) (zero 7) := by
    intro l
    induction l with
    | nil => exact phi0_zero
    | cons a l ih =>
      simp only [List.foldr_cons]
      split
      · rw [phi0_add, phi0_hamBasis, ih]
      · exact ih
  unfold psi0
  rw [hlin (List.finRange 7)]
  exact targetBasis_repr y

theorem phi0_ker_iff {v : Word 15} (hv : Hamming15 v) : phi0 v = zero 7 ↔ Simplex4 v := by
  constructor
  · -- Show `ker (phi0|_Hamming15)` has dim 4 = dim Simplex4, and Simplex4 ⊆ ker!
    let K : Code 15 := fun u => Hamming15 u ∧ phi0 u = zero 7
    have hK : Linear K := ⟨⟨linear_hamming15.zero_mem, phi0_zero⟩, fun hx hy =>
      ⟨linear_hamming15.add_mem hx.1 hy.1, by rw [phi0_add, hx.2, hy.2, plus_self]⟩⟩
    have hSK : ∀ u, Simplex4 u → K u := fun u hu => ⟨simplex4_sub_hamming15 hu, phi0_simplex hu⟩
    -- Count `card Hamming15 = card K * 2^7` via fibers of `phi0`.
    -- Easier: `Hamming15 = K ⊕ Im(psi0)`.
    let I : Code 15 := fun u => ∃ y : Word 7, u = psi0 y
    have hI : Linear I := ⟨⟨zero 7, by
      have := psi0_add (zero 7) (zero 7); simp at this; exact this.symm⟩, by
      rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x ⊞ y, (psi0_add x y).symm⟩⟩
    have hcardI : card I = 2 ^ 7 := by
      rw [← card_all (n := 7)]
      apply card_biject phi0 psi0
      · intro _ _; trivial
      · intro y _; exact ⟨y, rfl⟩
      · rintro _ ⟨y, rfl⟩; rw [phi0_psi0]
      · intro y _; exact phi0_psi0 y
    have hdimI : dim I = 7 := dim_unique hI hcardI
    have hKI_disj : ∀ u, K u → I u → u = zero 15 := by
      rintro _ ⟨_, h0⟩ ⟨y, rfl⟩
      rw [phi0_psi0] at h0
      subst h0
      have := psi0_add (zero 7) (zero 7); simp at this; exact this
    have hKI_sum : ∀ u, addSub K I u ↔ Hamming15 u := by
      intro u
      constructor
      · rintro ⟨a, _, ha, ⟨y, rfl⟩, rfl⟩
        exact linear_hamming15.add_mem ha.1 (psi0_mem_hamming y)
      · intro hu
        refine ⟨u ⊞ psi0 (phi0 u), psi0 (phi0 u),
          ⟨linear_hamming15.add_mem hu (psi0_mem_hamming _), by
            rw [phi0_add, phi0_psi0, plus_self]⟩,
          ⟨phi0 u, rfl⟩, by simp [plus_assoc]⟩
    have hdimK : dim K = 4 := by
      have h1 := dim_addSub_add_dim_interSub hK hI
      have hadd : dim (addSub K I) = 11 := by
        rw [dim_unique (hK.addSub hI) (by rw [card_eq hKI_sum, card_eq_pow_dim linear_hamming15, dim_hamming15])]
      have hinter : dim (interSub K I) = 0 :=
        (dim_eq_zero_iff (hK.interSub hI)).mpr fun x hx => hKI_disj x hx.1 hx.2
      omega
    intro h0
    exact (eq_of_sub_dim_eq linear_simplex4 hK hSK (by rw [dim_simplex4, hdimK]) v).mpr ⟨hv, h0⟩
  · exact phi0_simplex

theorem phi0_dot {u v : Word 15} (hu : Hamming15 u) (hv : Hamming15 v) :
    dot (phi0 u) (phi0 v) = dot u v := by
  have hu' : Simplex4 (u ⊞ psi0 (phi0 u)) :=
    (phi0_ker_iff (linear_hamming15.add_mem hu (psi0_mem_hamming _))).mp
      (by rw [phi0_add, phi0_psi0, plus_self])
  have hv' : Simplex4 (v ⊞ psi0 (phi0 v)) :=
    (phi0_ker_iff (linear_hamming15.add_mem hv (psi0_mem_hamming _))).mp
      (by rw [phi0_add, phi0_psi0, plus_self])
  have heq_u : u = (u ⊞ psi0 (phi0 u)) ⊞ psi0 (phi0 u) := by simp [plus_assoc]
  have heq_v : v = (v ⊞ psi0 (phi0 v)) ⊞ psi0 (phi0 v) := by simp [plus_assoc]
  -- Simplex4 is orthogonal to Hamming15, so dot u v = dot (psi0 (phi0 u)) (psi0 (phi0 v)).
  have hduv : dot u v = dot (psi0 (phi0 u)) (psi0 (phi0 v)) := by
    have h1 : dot (u ⊞ psi0 (phi0 u)) (v ⊞ psi0 (phi0 v)) = false :=
      simplex4_sub_hamming15 hu' _ hv'
    have h2 : dot (u ⊞ psi0 (phi0 u)) (psi0 (phi0 v)) = false := by
      rw [dot_comm]; exact psi0_mem_hamming _ _ hu'
    have h3 : dot (psi0 (phi0 u)) (v ⊞ psi0 (phi0 v)) = false :=
      psi0_mem_hamming _ _ hv'
    generalize u ⊞ psi0 (phi0 u) = su at heq_u h1 h2
    generalize v ⊞ psi0 (phi0 v) = sv at heq_v h1 h3
    calc dot u v = dot (su ⊞ psi0 (phi0 u)) (sv ⊞ psi0 (phi0 v)) :=
            congr (congrArg dot heq_u) heq_v
      _ = dot (psi0 (phi0 u)) (psi0 (phi0 v)) := by
            rw [dot_add, dot_add_right, dot_add_right, h1, h2, h3]; simp
  rw [hduv]
  -- Now prove `∀ x y : Word 7, dot x y = dot (psi0 x) (psi0 y)` by expanding in `targetBasis`.
  suffices ∀ x y : Word 7, dot (psi0 x) (psi0 y) = dot x y from (this (phi0 u) (phi0 v)).symm
  intro x y
  have hfold : ∀ (l₁ l₂ : List (Fin 7)),
      dot (l₁.foldr (fun k acc => if dotB x (targetBasis (hypPartner k)) then hamBasis k ⊞ acc else acc) (zero 15))
          (l₂.foldr (fun k acc => if dotB y (targetBasis (hypPartner k)) then hamBasis k ⊞ acc else acc) (zero 15)) =
      dot (l₁.foldr (fun k acc => if dotB x (targetBasis (hypPartner k)) then targetBasis k ⊞ acc else acc) (zero 7))
          (l₂.foldr (fun k acc => if dotB y (targetBasis (hypPartner k)) then targetBasis k ⊞ acc else acc) (zero 7)) := by
    intro l₁
    induction l₁ with
    | nil => intro _; simp
    | cons a l₁ ih1 =>
      intro l₂
      simp only [List.foldr_cons]
      split
      · rw [dot_add, dot_add, ih1 l₂]
        congr 1
        induction l₂ with
        | nil => simp
        | cons b l₂ ih2 =>
          simp only [List.foldr_cons]
          split
          · rw [dot_add_right, dot_add_right, ih2, hamBasis_dot, targetBasis_dot]
          · exact ih2
      · exact ih1 l₂
  unfold psi0
  rw [hfold (List.finRange 7) (List.finRange 7), targetBasis_repr x, targetBasis_repr y]

theorem phi0_weight_mod4 {v : Word 15} (hv : Hamming15 v) :
    weight (phi0 v) % 4 = weight v % 4 := by
  have hs : Simplex4 (v ⊞ psi0 (phi0 v)) :=
    (phi0_ker_iff (linear_hamming15.add_mem hv (psi0_mem_hamming _))).mp
      (by rw [phi0_add, phi0_psi0, plus_self])
  have heq : v = (v ⊞ psi0 (phi0 v)) ⊞ psi0 (phi0 v) := by simp [plus_assoc]
  have hwt_s : weight (v ⊞ psi0 (phi0 v)) % 4 = 0 := by
    by_cases h : v ⊞ psi0 (phi0 v) = zero 15
    · rw [h, weight_zero]
    · rw [simplex4_weight hs h]
  have hdot_s : dot (v ⊞ psi0 (phi0 v)) (psi0 (phi0 v)) = false := by
    rw [dot_comm]; exact psi0_mem_hamming _ _ hs
  have hv_mod : weight v % 4 = weight (psi0 (phi0 v)) % 4 := by
    have h1 : weight v % 4 = weight ((v ⊞ psi0 (phi0 v)) ⊞ psi0 (phi0 v)) % 4 :=
      congrArg (fun x => weight x % 4) heq
    rw [h1, weight_add_mod4, hdot_s]
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega
  rw [hv_mod]
  -- Prove `∀ y : Word 7, weight y % 4 = weight (psi0 y) % 4` by induction on foldr.
  suffices ∀ y : Word 7, weight (psi0 y) % 4 = weight y % 4 from (this (phi0 v)).symm
  intro y
  have hfold : ∀ l : List (Fin 7),
      weight (l.foldr (fun k acc => if dotB y (targetBasis (hypPartner k)) then hamBasis k ⊞ acc else acc) (zero 15)) % 4 =
      weight (l.foldr (fun k acc => if dotB y (targetBasis (hypPartner k)) then targetBasis k ⊞ acc else acc) (zero 7)) % 4 := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.foldr_cons]
      split
      · rw [weight_add_mod4, weight_add_mod4]
        have hda : dot (hamBasis a)
            (l.foldr (fun k acc => if dotB y (targetBasis (hypPartner k)) then hamBasis k ⊞ acc else acc) (zero 15)) =
            dot (targetBasis a)
            (l.foldr (fun k acc => if dotB y (targetBasis (hypPartner k)) then targetBasis k ⊞ acc else acc) (zero 7)) := by
          clear ih
          induction l with
          | nil => simp
          | cons b l ihb =>
            simp only [List.foldr_cons]
            split
            · rw [dot_add_right, dot_add_right, ihb, hamBasis_dot, targetBasis_dot]
            · exact ihb
        have hwa := hamBasis_weight_mod4 a
        rw [hda]
        omega
      · exact ih
  unfold psi0
  rw [hfold (List.finRange 7), targetBasis_repr y]

/-! ### The shorter binary Golay code `Golay22`, equivalence, and `GolaySum k` -/

def left15 (c : Word 22) : Word 15 := fun i => c ⟨i.val, by omega⟩
def right7 (c : Word 22) : Word 7 := fun j => c ⟨15 + j.val, by omega⟩
def join22 (v : Word 15) (y : Word 7) : Word 22 :=
  fun k => if h : k.val < 15 then v ⟨k.val, h⟩ else y ⟨k.val - 15, by omega⟩

@[simp] theorem left15_join22 (v : Word 15) (y : Word 7) : left15 (join22 v y) = v := by
  funext i; simp [left15, join22, i.isLt]

@[simp] theorem right7_join22 (v : Word 15) (y : Word 7) : right7 (join22 v y) = y := by
  funext j
  have h : ¬(15 + j.val < 15) := by omega
  simp [right7, join22, h]

theorem join22_eta (c : Word 22) : join22 (left15 c) (right7 c) = c := by
  funext k
  unfold join22 left15 right7
  split
  · rfl
  · congr 1; apply Fin.ext; dsimp; omega

theorem weight_join22 (v : Word 15) (y : Word 7) :
    weight (join22 v y) = weight v + weight y := by
  unfold weight
  have hsplit : size (fun k : Fin 22 => join22 v y k = true) =
      size (fun k : Fin 22 => k.val < 15 ∧ join22 v y k = true) +
      size (fun k : Fin 22 => ¬k.val < 15 ∧ join22 v y k = true) := by
    apply size_split
    · intro k; by_cases h : k.val < 15 <;> simp [h]
    · intro k ha hb; exact hb.1 ha.1
  rw [hsplit]
  have h1 : size (fun k : Fin 22 => k.val < 15 ∧ join22 v y k = true) = size (fun i : Fin 15 => v i = true) := by
    have hperm : ((indices fun i : Fin 15 => v i = true).map fun i => (⟨i.val, by omega⟩ : Fin 22)).Perm
        (indices fun k : Fin 22 => k.val < 15 ∧ join22 v y k = true) := by
      have hnd : ((indices fun i : Fin 15 => v i = true).map fun i => (⟨i.val, by omega⟩ : Fin 22)).Nodup := by
        apply List.pairwise_map.mpr
        exact List.Pairwise.imp_of_mem (fun _ _ hne he => hne (Fin.ext (by simpa using congrArg Fin.val he))) (nodup_indices _)
      apply (List.perm_ext_iff_of_nodup hnd (nodup_indices _)).mpr
      intro k
      rw [List.mem_map, mem_indices]
      constructor
      · rintro ⟨i, hi, rfl⟩
        rw [mem_indices] at hi
        exact ⟨i.isLt, by simp [join22, i.isLt, hi]⟩
      · rintro ⟨hk, hval⟩
        refine ⟨⟨k.val, hk⟩, mem_indices.mpr ?_, rfl⟩
        simpa [join22, hk] using hval
    have := hperm.length_eq
    rw [List.length_map] at this
    exact this.symm
  have h2 : size (fun k : Fin 22 => ¬k.val < 15 ∧ join22 v y k = true) = size (fun j : Fin 7 => y j = true) := by
    have hperm : ((indices fun j : Fin 7 => y j = true).map fun j => (⟨15 + j.val, by omega⟩ : Fin 22)).Perm
        (indices fun k : Fin 22 => ¬k.val < 15 ∧ join22 v y k = true) := by
      have hnd : ((indices fun j : Fin 7 => y j = true).map fun j => (⟨15 + j.val, by omega⟩ : Fin 22)).Nodup := by
        apply List.pairwise_map.mpr
        exact List.Pairwise.imp_of_mem (fun _ _ hne he => hne (Fin.ext (by have := congrArg Fin.val he; dsimp at this; omega))) (nodup_indices _)
      apply (List.perm_ext_iff_of_nodup hnd (nodup_indices _)).mpr
      intro k
      rw [List.mem_map, mem_indices]
      constructor
      · rintro ⟨j, hj, rfl⟩
        rw [mem_indices] at hj
        have hge : ¬(15 + j.val < 15) := by omega
        exact ⟨hge, by simp [join22, hge, hj]⟩
      · rintro ⟨hk, hval⟩
        refine ⟨⟨k.val - 15, by omega⟩, mem_indices.mpr ?_, Fin.ext (by dsimp; omega)⟩
        simpa [join22, hk] using hval
    have := hperm.length_eq
    rw [List.length_map] at this
    exact this.symm
  rw [h1, h2]

theorem dot_join22 (u₁ u₂ : Word 15) (y₁ y₂ : Word 7) :
    dot (join22 u₁ y₁) (join22 u₂ y₂) = (dot u₁ u₂ ^^ dot y₁ y₂) := by
  -- Use `size` of overlap = overlap on left + overlap on right.
  have hw := weight_join22 (fun i => u₁ i && u₂ i) (fun j => y₁ j && y₂ j)
  have hconj : (fun k : Fin 22 => join22 u₁ y₁ k = true ∧ join22 u₂ y₂ k = true) =
      (fun k : Fin 22 => join22 (fun i => u₁ i && u₂ i) (fun j => y₁ j && y₂ j) k = true) := by
    funext k
    unfold join22
    split
    · simp
    · simp
  unfold dot
  rw [hconj]
  change decide (weight (join22 (fun i => u₁ i && u₂ i) (fun j => y₁ j && y₂ j)) % 2 = 1) = _
  rw [hw]
  have h1 : size (fun i => u₁ i = true ∧ u₂ i = true) = weight (fun i => u₁ i && u₂ i) :=
    size_eq fun i => by simp
  have h2 : size (fun j => y₁ j = true ∧ y₂ j = true) = weight (fun j => y₁ j && y₂ j) :=
    size_eq fun j => by simp
  rw [h1, h2]
  cases ha : decide (weight (fun i => u₁ i && u₂ i) % 2 = 1) <;>
    cases hb : decide (weight (fun j => y₁ j && y₂ j) % 2 = 1) <;>
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at ha hb <;>
    simp <;> omega

/-- The shorter binary Golay code `[22, 11, 6]` with shadow minimum 7. -/
def Golay22 : Code 22 :=
  fun c => Hamming15 (left15 c) ∧ right7 c = phi0 (left15 c)

theorem linear_golay22 : Linear Golay22 where
  zero_mem := ⟨linear_hamming15.zero_mem, by
    change zero 7 = phi0 (zero 15); exact phi0_zero.symm⟩
  add_mem := by
    intro x y hx hy
    refine ⟨linear_hamming15.add_mem hx.1 hy.1, ?_⟩
    change right7 x ⊞ right7 y = phi0 (left15 x ⊞ left15 y)
    rw [phi0_add, hx.2, hy.2]

theorem golay22_selfDual : SelfDual Golay22 := by
  -- Self-orthogonal + dim 11 = 22/2 gives SelfDual.
  have horth : ∀ x, Golay22 x → perp Golay22 x := by
    intro x hx y hy
    rw [← join22_eta x, ← join22_eta y, dot_join22, hx.2, hy.2, phi0_dot hx.1 hy.1, Bool.xor_self]
  have hdim : dim Golay22 = 11 := by
    apply dim_unique linear_golay22
    have hbij : card Golay22 = card Hamming15 := by
      apply card_biject left15 (fun v => join22 v (phi0 v))
      · intro c hc; exact hc.1
      · intro v hv; exact ⟨by simpa using hv, by simp⟩
      · intro c hc; rw [← hc.2, join22_eta]
      · intro v _; simp
    rw [hbij, card_eq_pow_dim linear_hamming15, dim_hamming15]
  have hperp_dim : dim (perp Golay22) = 11 := by
    have := dim_add_dim_perp linear_golay22
    rw [hdim] at this; omega
  exact eq_of_sub_dim_eq linear_golay22 (Linear.perp Golay22) horth (by
    change dim Golay22 = dim (perp Golay22); rw [hdim, hperp_dim])

theorem golay22_weight_le_left {v : Word 15} (hv : Hamming15 v) :
    weight (phi0 v) ≤ weight v := by
  have hmod := phi0_weight_mod4 hv
  have hle7 : weight (phi0 v) ≤ 7 := by
    unfold weight; exact Nat.le_trans (size_mono fun _ _ => trivial) (by rw [size_all]; exact Nat.le_refl _)
  by_cases hv0 : v = zero 15
  · rw [hv0, phi0_zero, weight_zero]; exact Nat.zero_le _
  · have hge3 := hamming15_min_weight hv hv0
    by_cases hv3 : weight v = 3
    · have hne7 : weight (phi0 v) ≠ 7 := by
        intro h7
        have hone : phi0 v = one 7 := by
          funext j
          apply Classical.byContradiction
          intro hj
          have hlt : weight (phi0 v) < 7 := by
            have h1 := size_compl (fun a : Fin 7 => phi0 v a = true)
            have hpos : 0 < size (fun a : Fin 7 => ¬phi0 v a = true) :=
              size_pos.mpr ⟨j, hj⟩
            unfold weight; omega
          omega
        have hphi1 : phi0 (one 15) = one 7 := phi0_hamBasis ⟨6, by decide⟩
        have honeH : Hamming15 (one 15) := hamBasis_in_hamming ⟨6, by decide⟩
        have hs : Simplex4 (v ⊞ one 15) :=
          (phi0_ker_iff (linear_hamming15.add_mem hv honeH)).mp
            (by rw [phi0_add, hone, hphi1, plus_self])
        have hwt12 : weight (v ⊞ one 15) = 12 := by
          have h := weight_add_linear v (one 15)
          have h15 : weight (one 15) = 15 := by simpa [weight, one] using (size_all (n := 15))
          rw [h15, size_eq (q := fun i => v i = true) (fun _ => by simp [one])] at h
          unfold weight at *
          omega
        have hne0 : v ⊞ one 15 ≠ zero 15 := fun hz => by rw [hz, weight_zero] at hwt12; omega
        have h8 := simplex4_weight hs hne0
        omega
      omega
    · omega

theorem golay22_min_weight {c : Word 22} (hc : Golay22 c) (hne : c ≠ zero 22) :
    6 ≤ weight c := by
  have hv := hc.1
  have hy := hc.2
  have hwt : weight c = weight (left15 c) + weight (phi0 (left15 c)) := by
    rw [← join22_eta c, hy, weight_join22, left15_join22]
  have hvne : left15 c ≠ zero 15 := by
    intro h0; apply hne
    rw [← join22_eta c, hy, h0, phi0_zero]
    funext k; unfold join22 zero; split <;> rfl
  have hge3 := hamming15_min_weight hv hvne
  have hmod := phi0_weight_mod4 hv
  by_cases hphi0 : phi0 (left15 c) = zero 7
  · have hs : Simplex4 (left15 c) := (phi0_ker_iff hv).mp hphi0
    have h8 := simplex4_weight hs hvne
    omega
  · have hpos : 0 < weight (phi0 (left15 c)) := weight_pos_iff.mpr hphi0
    omega

theorem golay22_reduced : ∀ c, Golay22 c → weight c ≠ 2 := by
  intro c hc h2
  have hne : c ≠ zero 22 := fun h => by rw [h, weight_zero] at h2; omega
  have := golay22_min_weight hc hne
  omega

def golay22ShadowWord : Word 22 := join22 (zero 15) (one 7)

theorem golay22_shadowWord_mem : Shadow Golay22 golay22ShadowWord := by
  intro c hc
  rw [← join22_eta c, hc.2]
  unfold golay22ShadowWord
  rw [dot_join22, dot_zero_left, Bool.false_xor, weight_join22]
  have hdot1 : dot (one 7) (phi0 (left15 c)) = decide (weight (phi0 (left15 c)) % 2 = 1) := by
    unfold dot weight
    congr 3
    exact size_eq fun j => by simp [one]
  rw [hdot1]
  have hmod := phi0_weight_mod4 hc.1
  have h2 : weight (left15 c) % 4 = weight (phi0 (left15 c)) % 4 := hmod.symm
  cases hpar : decide (weight (phi0 (left15 c)) % 2 = 1)
  · simp only [decide_eq_false_iff_not] at hpar
    exact (decide_eq_false (by omega)).symm
  · simp only [decide_eq_true_eq] at hpar
    exact (decide_eq_true (by omega)).symm

theorem golay22_shadowWord_weight : weight golay22ShadowWord = 7 := by
  unfold golay22ShadowWord
  rw [weight_join22, weight_zero]
  simpa [weight, one] using (size_all (n := 7))

theorem golay22_shadow_min {x : Word 22} (hx : Shadow Golay22 x) : 7 ≤ weight x := by
  have hc : Golay22 (x ⊞ golay22ShadowWord) := by
    apply (golay22_selfDual _).mpr
    intro y hy
    rw [dot_add, hx y hy, golay22_shadowWord_mem y hy, Bool.xor_self]
  have hx_eq : x = golay22ShadowWord ⊞ (x ⊞ golay22ShadowWord) := by
    rw [plus_comm golay22ShadowWord, plus_assoc, plus_self, plus_zero]
  have hwt : weight x = 7 + weight (left15 (x ⊞ golay22ShadowWord)) -
      weight (phi0 (left15 (x ⊞ golay22ShadowWord))) := by
    have h1 := weight_add_linear golay22ShadowWord (x ⊞ golay22ShadowWord)
    have h2 : weight (x ⊞ golay22ShadowWord) =
        weight (left15 (x ⊞ golay22ShadowWord)) + weight (phi0 (left15 (x ⊞ golay22ShadowWord))) := by
      rw [← join22_eta (x ⊞ golay22ShadowWord), hc.2, weight_join22, left15_join22]
    have hov : size (fun k : Fin 22 => golay22ShadowWord k = true ∧ (x ⊞ golay22ShadowWord) k = true) =
        weight (phi0 (left15 (x ⊞ golay22ShadowWord))) := by
      have hjoin : (fun k : Fin 22 => golay22ShadowWord k = true ∧ (x ⊞ golay22ShadowWord) k = true) =
          (fun k : Fin 22 => join22 (zero 15) (phi0 (left15 (x ⊞ golay22ShadowWord))) k = true) := by
        funext k
        have hck := congrFun (join22_eta (x ⊞ golay22ShadowWord)) k
        rw [← hck, hc.2]
        unfold golay22ShadowWord join22
        split <;> simp [zero, one]
      rw [hjoin]
      change weight (join22 (zero 15) (phi0 (left15 (x ⊞ golay22ShadowWord)))) = _
      rw [weight_join22, weight_zero, Nat.zero_add]
    rw [← hx_eq, golay22_shadowWord_weight, h2, hov] at h1
    omega
  have hle := golay22_weight_le_left hc.1
  omega

/-! ### Code equivalence and `k`-fold direct sum `GolaySum k` -/

/-- Coordinate-permutation equivalence between binary codes of lengths `n` and `m`. -/
def Equivalent {n m : Nat} (C : Code n) (C' : Code m) : Prop :=
  ∃ (f : Fin n → Fin m) (g : Fin m → Fin n),
    (∀ i, g (f i) = i) ∧ (∀ j, f (g j) = j) ∧
    (∀ x : Word n, C x ↔ C' (fun j => x (g j)))

theorem equivalent_refl {n : Nat} (C : Code n) : Equivalent C C :=
  ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl⟩

theorem equivalent_symm {n m : Nat} {C : Code n} {C' : Code m}
    (h : Equivalent C C') : Equivalent C' C := by
  obtain ⟨f, g, hgf, hfg, hiff⟩ := h
  refine ⟨g, f, hfg, hgf, fun y => ?_⟩
  have h1 := hiff (fun i => y (f i))
  have h2 : (fun j => y (f (g j))) = y := funext fun j => by rw [hfg j]
  rw [h2] at h1
  exact h1.symm

theorem equivalent_trans {n m l : Nat} {C₁ : Code n} {C₂ : Code m} {C₃ : Code l}
    (h₁ : Equivalent C₁ C₂) (h₂ : Equivalent C₂ C₃) : Equivalent C₁ C₃ := by
  obtain ⟨f₁, g₁, hgf₁, hfg₁, hiff₁⟩ := h₁
  obtain ⟨f₂, g₂, hgf₂, hfg₂, hiff₂⟩ := h₂
  refine ⟨fun i => f₂ (f₁ i), fun j => g₁ (g₂ j),
    fun i => by dsimp only; rw [hgf₂, hgf₁], fun j => by dsimp only; rw [hfg₁, hfg₂],
    fun x => (hiff₁ x).trans (hiff₂ (fun j => x (g₁ j)))⟩

theorem weight_perm {n m : Nat} (f : Fin n → Fin m) (g : Fin m → Fin n)
    (hgf : ∀ i, g (f i) = i) (hfg : ∀ j, f (g j) = j) (x : Word n) :
    weight (fun j => x (g j)) = weight x := by
  unfold weight
  have hperm : ((indices fun i => x i = true).map f).Perm
      (indices fun j => x (g j) = true) := by
    have hnd : ((indices fun i => x i = true).map f).Nodup := by
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp_of_mem (fun _ _ hne he => hne (by
        have := congrArg g he; rwa [hgf, hgf] at this)) (nodup_indices _)
    apply (List.perm_ext_iff_of_nodup hnd (nodup_indices _)).mpr
    intro j
    rw [List.mem_map, mem_indices]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [mem_indices] at hi; rw [hgf i]; exact hi
    · intro hj
      exact ⟨g j, mem_indices.mpr hj, hfg j⟩
  have := hperm.length_eq
  rw [List.length_map] at this
  exact this.symm

theorem dot_perm {n m : Nat} (f : Fin n → Fin m) (g : Fin m → Fin n)
    (hgf : ∀ i, g (f i) = i) (hfg : ∀ j, f (g j) = j) (x y : Word n) :
    dot (fun j => x (g j)) (fun j => y (g j)) = dot x y := by
  have hw := weight_perm f g hgf hfg (fun i => x i && y i)
  unfold dot
  have h1 : size (fun j => x (g j) = true ∧ y (g j) = true) = weight (fun j => x (g j) && y (g j)) :=
    size_eq fun j => by simp
  have h2 : size (fun i => x i = true ∧ y i = true) = weight (fun i => x i && y i) :=
    size_eq fun i => by simp
  rw [h1, h2, hw]

theorem equivalent_length {n m : Nat} {C : Code n} {C' : Code m}
    (h : Equivalent C C') : n = m := by
  obtain ⟨f, g, hgf, hfg, _⟩ := h
  have hw := weight_perm f g hgf hfg (one n)
  have h1 : weight (one n) = n := by simpa [weight, one] using (size_all (n := n))
  have h2 : weight (fun j : Fin m => one n (g j)) = m := by
    simpa [weight, one] using (size_all (n := m))
  omega

/-- Extract block `b` (length 22) from a word of length `22 * k`. -/
def block22 {k : Nat} (c : Word (22 * k)) (b : Fin k) : Word 22 :=
  fun i => c ⟨22 * b.val + i.val, by omega⟩

/-- The direct sum of `k` copies of the shorter binary Golay code `Golay22`. -/
def GolaySum (k : Nat) : Code (22 * k) :=
  fun c => ∀ b : Fin k, Golay22 (block22 c b)

theorem weight_sum_blocks {k : Nat} (x : Word (22 * k)) :
    weight x = ((List.finRange k).map fun b => weight (block22 x b)).sum := by
  have go : ∀ (l : List (Fin k)), l.Nodup →
      size (fun idx : Fin (22 * k) => x idx = true ∧ (⟨idx.val / 22, by omega⟩ : Fin k) ∈ l) =
      (l.map fun b => weight (block22 x b)).sum := by
    intro l
    induction l with
    | nil => intro _; simp [size_empty]
    | cons a l ih =>
      intro hnd
      obtain ⟨hanl, hlnd⟩ := List.nodup_cons.mp hnd
      rw [List.map_cons, List.sum_cons, ← ih hlnd]
      rw [size_split (p := fun idx : Fin (22 * k) => x idx = true ∧ (⟨idx.val / 22, by omega⟩ : Fin k) = a)
        (q := fun idx : Fin (22 * k) => x idx = true ∧ (⟨idx.val / 22, by omega⟩ : Fin k) ∈ l)
        (fun idx => by simp [List.mem_cons, and_or_left])
        (fun idx ha hb => hanl (ha.2 ▸ hb.2))]
      congr 1
      -- Bijection between `Fin 22` and block `a`
      have hperm : ((indices fun i : Fin 22 => block22 x a i = true).map
          fun i => (⟨22 * a.val + i.val, by omega⟩ : Fin (22 * k))).Perm
          (indices fun idx : Fin (22 * k) => x idx = true ∧ (⟨idx.val / 22, by omega⟩ : Fin k) = a) := by
        have hnd' : ((indices fun i : Fin 22 => block22 x a i = true).map
            fun i => (⟨22 * a.val + i.val, by omega⟩ : Fin (22 * k))).Nodup := by
          apply List.pairwise_map.mpr
          exact List.Pairwise.imp_of_mem (fun _ _ hne he => hne (Fin.ext (by
            have := congrArg Fin.val he; dsimp at this; omega))) (nodup_indices _)
        apply (List.perm_ext_iff_of_nodup hnd' (nodup_indices _)).mpr
        intro idx
        rw [List.mem_map, mem_indices]
        constructor
        · rintro ⟨i, hi, rfl⟩
          rw [mem_indices] at hi
          exact ⟨hi, Fin.ext (by dsimp; omega)⟩
        · rintro ⟨hxi, hdiv⟩
          have hdiv' : idx.val / 22 = a.val := congrArg Fin.val hdiv
          refine ⟨⟨idx.val % 22, by omega⟩, mem_indices.mpr ?_, Fin.ext (by dsimp; omega)⟩
          have heq : (⟨22 * a.val + idx.val % 22, by omega⟩ : Fin (22 * k)) = idx :=
            Fin.ext (by dsimp; omega)
          simpa [block22, heq] using hxi
      have := hperm.length_eq
      rw [List.length_map] at this
      exact this.symm
  have h1 := go (List.finRange k) (List.nodup_finRange k)
  rw [← h1]
  unfold weight
  exact size_eq fun idx => by simp [List.mem_finRange]

theorem dot_sum_blocks {k : Nat} (x y : Word (22 * k)) :
    dot x y = ((List.finRange k).foldr (fun b acc => dot (block22 x b) (block22 y b) ^^ acc) false) := by
  have hw := weight_sum_blocks (fun idx : Fin (22 * k) => x idx && y idx)
  have hdot : dot x y = decide (weight (fun idx : Fin (22 * k) => x idx && y idx) % 2 = 1) := by
    unfold dot weight
    congr 3; exact size_eq fun i => by cases hx : x i <;> cases hy : y i <;> simp [hx, hy]
  rw [hdot, hw]
  have go : ∀ l : List (Fin k),
      decide ((l.map fun b => weight (block22 (fun idx => x idx && y idx) b)).sum % 2 = 1) =
      l.foldr (fun b acc => dot (block22 x b) (block22 y b) ^^ acc) false := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.foldr_cons, ← ih]
      have ha : dot (block22 x a) (block22 y a) =
          decide (weight (block22 (fun idx => x idx && y idx) a) % 2 = 1) := by
        unfold dot weight block22
        congr 3; exact size_eq fun i => by
          have hlt : 22 * a.val + i.val < 22 * k := by have := a.isLt; have := i.isLt; omega
          cases hx : x ⟨22 * a.val + i.val, hlt⟩ <;> cases hy : y ⟨22 * a.val + i.val, hlt⟩ <;> simp [hx, hy]
      rw [ha]
      generalize weight (block22 (fun idx => x idx && y idx) a) = m
      generalize (l.map fun b => weight (block22 (fun idx => x idx && y idx) b)).sum = s
      cases hm : decide (m % 2 = 1) <;> cases hs : decide (s % 2 = 1) <;>
        simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hm hs <;>
        simp <;> omega
  exact go (List.finRange k)

theorem golaySum_selfDual (k : Nat) : SelfDual (GolaySum k) := by
  intro x
  constructor
  · intro hx y hy
    rw [dot_sum_blocks]
    have h0 : ∀ b : Fin k, dot (block22 x b) (block22 y b) = false := fun b =>
      (golay22_selfDual _).mp (hx b) _ (hy b)
    have go : ∀ l : List (Fin k), l.foldr (fun b acc => dot (block22 x b) (block22 y b) ^^ acc) false = false := by
      intro l; induction l with | nil => rfl | cons a l ih => simp [h0 a, ih]
    exact go (List.finRange k)
  · intro horth b
    apply (golay22_selfDual _).mpr
    intro y hy
    -- Embed `y` into block `b` (zero on all other blocks)
    let emb : Word (22 * k) := fun idx =>
      if h : idx.val / 22 = b.val then y ⟨idx.val % 22, by omega⟩ else false
    have hemb_block : ∀ b' : Fin k, block22 emb b' = if b' = b then y else zero 22 := by
      intro b'
      funext i
      unfold block22 emb
      by_cases hbb : b' = b
      · subst hbb
        have hdiv : (22 * b'.val + i.val) / 22 = b'.val := by omega
        have hmod : (22 * b'.val + i.val) % 22 = i.val := by omega
        simp [hdiv, hmod]
      · have hdiv : (22 * b'.val + i.val) / 22 ≠ b.val := by
          intro heq; apply hbb; apply Fin.ext; omega
        simp [hbb, hdiv, zero]
    have hemb_mem : GolaySum k emb := by
      intro b'
      rw [hemb_block b']
      split
      · exact hy
      · exact linear_golay22.zero_mem
    have h0 := horth emb hemb_mem
    rw [dot_sum_blocks] at h0
    have hfold : ∀ l : List (Fin k), l.Nodup →
        l.foldr (fun b' acc => dot (block22 x b') (block22 emb b') ^^ acc) false =
        if b ∈ l then dot (block22 x b) y else false := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a l ih =>
        intro hnd
        obtain ⟨hanl, hlnd⟩ := List.nodup_cons.mp hnd
        simp only [List.foldr_cons, ih hlnd, hemb_block a]
        by_cases hab : a = b
        · subst hab; simp [hanl]
        · have hne : b ≠ a := Ne.symm hab
          simp [hab, hne]
    rw [hfold (List.finRange k) (List.nodup_finRange k)] at h0
    rw [if_pos (List.mem_finRange b)] at h0
    exact h0

theorem golaySum_reduced (k : Nat) : ∀ c, GolaySum k c → weight c ≠ 2 := by
  intro c hc h2
  have hne : c ≠ zero (22 * k) := fun h => by rw [h, weight_zero] at h2; omega
  obtain ⟨idx, hidx⟩ := exists_true_of_ne_zero hne
  let b : Fin k := ⟨idx.val / 22, by omega⟩
  have hbne : block22 c b ≠ zero 22 := by
    intro h0
    have := congrFun h0 ⟨idx.val % 22, by omega⟩
    have heq : (⟨22 * b.val + idx.val % 22, by omega⟩ : Fin (22 * k)) = idx :=
      Fin.ext (by dsimp [b]; omega)
    simp only [block22, heq, hidx, zero] at this
    exact Bool.noConfusion this
  have hge6 := golay22_min_weight (hc b) hbne
  have hle : weight (block22 c b) ≤ weight c := by
    rw [weight_sum_blocks]
    have hmem : ∀ (l : List (Fin k)) (f : Fin k → Nat), b ∈ l → f b ≤ (l.map f).sum := by
      intro l f hb
      induction l with
      | nil => exact (List.not_mem_nil hb).elim
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hb with rfl | hbl
        · omega
        · have := ih hbl; omega
    exact hmem (List.finRange k) (fun b => weight (block22 c b)) (List.mem_finRange b)
  omega

theorem golaySum_shadow_iff {k : Nat} (x : Word (22 * k)) :
    Shadow (GolaySum k) x ↔ ∀ b : Fin k, Shadow Golay22 (block22 x b) := by
  constructor
  · intro hx b c hc
    let emb : Word (22 * k) := fun idx =>
      if h : idx.val / 22 = b.val then c ⟨idx.val % 22, by omega⟩ else false
    have hemb_block : ∀ b' : Fin k, block22 emb b' = if b' = b then c else zero 22 := by
      intro b'
      funext i
      unfold block22 emb
      by_cases hbb : b' = b
      · subst hbb
        have hdiv : (22 * b'.val + i.val) / 22 = b'.val := by omega
        have hmod : (22 * b'.val + i.val) % 22 = i.val := by omega
        simp [hdiv, hmod]
      · have hdiv : (22 * b'.val + i.val) / 22 ≠ b.val := by
          intro heq; apply hbb; apply Fin.ext; omega
        simp [hbb, hdiv, zero]
    have hemb_mem : GolaySum k emb := fun b' => by
      rw [hemb_block b']; split; exact hc; exact linear_golay22.zero_mem
    have hsh := hx emb hemb_mem
    have hwt_emb : weight emb = weight c := by
      rw [weight_sum_blocks]
      have hfold : ∀ l : List (Fin k), l.Nodup →
          (l.map fun b' => weight (block22 emb b')).sum = if b ∈ l then weight c else 0 := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons a l ih =>
          intro hnd
          obtain ⟨hanl, hlnd⟩ := List.nodup_cons.mp hnd
          simp only [List.map_cons, List.sum_cons, ih hlnd, hemb_block a]
          by_cases hab : a = b
          · subst hab; simp [hanl]
          · have hne : b ≠ a := Ne.symm hab; simp [hab, hne]
      rw [hfold (List.finRange k) (List.nodup_finRange k)]
      simp [List.mem_finRange]
    have hdot_emb : dot x emb = dot (block22 x b) c := by
      rw [dot_sum_blocks]
      have hfold : ∀ l : List (Fin k), l.Nodup →
          l.foldr (fun b' acc => dot (block22 x b') (block22 emb b') ^^ acc) false =
          if b ∈ l then dot (block22 x b) c else false := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons a l ih =>
          intro hnd
          obtain ⟨hanl, hlnd⟩ := List.nodup_cons.mp hnd
          simp only [List.foldr_cons, ih hlnd, hemb_block a]
          by_cases hab : a = b
          · subst hab; simp [hanl]
          · have hne : b ≠ a := Ne.symm hab; simp [hab, hne]
      rw [hfold (List.finRange k) (List.nodup_finRange k)]
      simp [List.mem_finRange]
    rw [hdot_emb, hwt_emb] at hsh
    exact hsh
  · intro hb c hc
    rw [dot_sum_blocks, weight_sum_blocks]
    have hfold : ∀ l : List (Fin k),
        l.foldr (fun b acc => dot (block22 x b) (block22 c b) ^^ acc) false =
        decide ((l.map fun b => weight (block22 c b)).sum / 2 % 2 = 1) := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.foldr_cons, List.map_cons, List.sum_cons, ih, hb a _ (hc a)]
        have hev_a : weight (block22 c a) % 2 = 0 := golay22_selfDual.even (hc a)
        have hev_l : (l.map fun b => weight (block22 c b)).sum % 2 = 0 := by
          clear ih
          induction l with
          | nil => rfl
          | cons d l' ihl =>
            simp only [List.map_cons, List.sum_cons]
            have := golay22_selfDual.even (hc d)
            omega
        generalize weight (block22 c a) = m at hev_a ⊢
        generalize (l.map fun b => weight (block22 c b)).sum = s at hev_l ⊢
        cases h1 : decide (m / 2 % 2 = 1) <;> cases h2 : decide (s / 2 % 2 = 1) <;>
          simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h1 h2 <;>
          simp <;> omega
    exact hfold (List.finRange k)

theorem golaySum_shadow_min (k : Nat) :
    (∀ x, Shadow (GolaySum k) x → 7 * k ≤ weight x) ∧
    (∃ x, Shadow (GolaySum k) x ∧ weight x = 7 * k) := by
  constructor
  · intro x hx
    rw [weight_sum_blocks]
    have hb := (golaySum_shadow_iff x).mp hx
    have hge : ∀ l : List (Fin k), 7 * l.length ≤ (l.map fun b => weight (block22 x b)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        have := golay22_shadow_min (hb a)
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        omega
    have := hge (List.finRange k)
    simpa [List.length_finRange] using this
  · let x : Word (22 * k) := fun idx => golay22ShadowWord ⟨idx.val % 22, by omega⟩
    have hbx : ∀ b : Fin k, block22 x b = golay22ShadowWord := by
      intro b; funext i
      unfold block22 x
      have hmod : (22 * b.val + i.val) % 22 = i.val := by omega
      simp [hmod]
    refine ⟨x, (golaySum_shadow_iff x).mpr fun b => by rw [hbx b]; exact golay22_shadowWord_mem, ?_⟩
    rw [weight_sum_blocks]
    have hsum : ∀ l : List (Fin k), (l.map fun b => weight (block22 x b)).sum = 7 * l.length := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, hbx a, golay22_shadowWord_weight, ih]
        omega
    rw [hsum (List.finRange k), List.length_finRange]

/-! ### Triples of `Hamming15`, spanning, and the incidence bound `≥ 15` -/

/-- The triples (weight-3 words) of `Hamming15` span `Hamming15`. -/
theorem hamming15_triples_span :
    ∀ v, Hamming15 v ↔ span (fun w => Hamming15 w ∧ weight w = 3) v := by
  let T : Code 15 := span (fun w => Hamming15 w ∧ weight w = 3)
  have hT : Linear T := linear_span _
  have hTH : ∀ v, T v → Hamming15 v := span_le linear_hamming15 fun _ h => h.1
  -- Show `perp T ⊆ Simplex4`.
  have hperp : ∀ f, perp T f → Simplex4 f := by
    intro f hf
    -- Extend `f` to `g : Word 4 → Bool` by `g 0 = false`, `g (label i) = f i`
    let g : Word 4 → Bool := fun u =>
      if hu : u = zero 4 then false else f (Classical.choose (label_surj hu))
    have hg_label : ∀ i : Fin 15, g (label i) = f i := by
      intro i
      dsimp only [g]
      rw [dif_neg (label_ne_zero i)]
      have heq := label_inj (Classical.choose_spec (label_surj (label_ne_zero i)))
      rw [heq]
    have hg_add : ∀ a b : Word 4, g (a ⊞ b) = (g a ^^ g b) := by
      intro a b
      by_cases ha0 : a = zero 4
      · subst ha0; simp [g]
      · by_cases hb0 : b = zero 4
        · subst hb0; simp [g]
        · by_cases hab : a = b
          · subst hab; simp [g]
          · obtain ⟨ia, rfl⟩ := label_surj ha0
            obtain ⟨ib, rfl⟩ := label_surj hb0
            have hab0 : label ia ⊞ label ib ≠ zero 4 := fun h => hab (by
              have := congrArg (· ⊞ label ib) h
              rwa [plus_assoc, plus_self, plus_zero, zero_plus] at this)
            obtain ⟨ic, hic⟩ := label_surj hab0
            have hne_ab : ia ≠ ib := fun h => hab (by rw [h])
            have hne_ac : ia ≠ ic := fun h => hb0 (by
              rw [← h] at hic
              have := congrArg (plus (label ia)) hic
              rw [plus_self, ← plus_assoc, plus_self, zero_plus] at this
              exact this.symm)
            have hne_bc : ib ≠ ic := fun h => ha0 (by
              rw [← h] at hic
              have := congrArg (· ⊞ label ib) hic
              rw [plus_self, plus_assoc, plus_self, plus_zero] at this
              exact this.symm)
            let t : Word 15 := unit ia ⊞ unit ib ⊞ unit ic
            have htH : Hamming15 t := by
              intro u ⟨c, hc⟩
              rw [dot_add, dot_add, dot_unit, dot_unit, dot_unit, hc ia, hc ib, hc ic,
                hic, dot_add_right]
              cases dot c (label ia) <;> cases dot c (label ib) <;> rfl
            have ht3 : weight t = 3 := by
              have hsupp : ∀ j : Fin 15, t j = true ↔ (j = ia ∨ j = ib ∨ j = ic) := by
                intro j
                simp only [t, plus_apply, unit]
                by_cases h1 : ia = j <;> by_cases h2 : ib = j <;> by_cases h3 : ic = j
                · subst h1; exact (hne_ab h2.symm).elim
                · subst h1; exact (hne_ab h2.symm).elim
                · subst h1; exact (hne_ac h3.symm).elim
                · subst h1; simp [h2, h3]
                · subst h2; exact (hne_bc h3.symm).elim
                · subst h2; simp [h1, h3]
                · subst h3; simp [h1, h2]
                · simp [h1, h2, h3, Ne.symm h1, Ne.symm h2, Ne.symm h3]
              unfold weight
              rw [size_eq hsupp]
              rw [size_split (p := fun j => j = ia) (q := fun j => j = ib ∨ j = ic)
                (fun _ => Iff.rfl) (by rintro _ rfl (h | h); exact hne_ab h; exact hne_ac h)]
              rw [size_split (p := fun j => j = ib) (q := fun j => j = ic)
                (fun _ => Iff.rfl) (by rintro _ rfl h; exact hne_bc h)]
              rw [size_single, size_single, size_single]
            have hft : dot f t = false := hf t (span.mem ⟨htH, ht3⟩)
            rw [dot_comm, dot_add, dot_add, dot_unit, dot_unit, dot_unit] at hft
            rw [← hic, hg_label ia, hg_label ib, hg_label ic]
            cases h1 : f ia <;> cases h2 : f ib <;> cases h3 : f ic <;> simp [h1, h2, h3] at hft ⊢
    -- Now `g` is additive on `Word 4`, so `g u = dot c u` where `c j = g (unit j)`.
    let c : Word 4 := fun j => g (unit j)
    have hgc : ∀ u : Word 4, g u = dot c u := by
      intro u
      have hu : u = (if u 0 then unit 0 else zero 4) ⊞
          (if u 1 then unit 1 else zero 4) ⊞
          (if u 2 then unit 2 else zero 4) ⊞
          (if u 3 then unit 3 else zero 4) := by
        funext j; rcases j with ⟨jv, hjv⟩
        cases h0 : u 0 <;> cases h1 : u 1 <;> cases h2 : u 2 <;> cases h3 : u 3 <;>
          (match jv with | 0 => simp [unit, zero, h0] | 1 => simp [unit, zero, h1]
                         | 2 => simp [unit, zero, h2] | 3 => simp [unit, zero, h3])
      rw [hu]
      repeat rw [hg_add]
      repeat rw [dot_add_right]
      have hg0 : g (zero 4) = false := by simp [g]
      have e0 : g (if u 0 then unit 0 else zero 4) = dot c (if u 0 then unit 0 else zero 4) := by
        cases u 0 <;> simp [hg0, c, dot_comm, dot_unit]
      have e1 : g (if u 1 then unit 1 else zero 4) = dot c (if u 1 then unit 1 else zero 4) := by
        cases u 1 <;> simp [hg0, c, dot_comm, dot_unit]
      have e2 : g (if u 2 then unit 2 else zero 4) = dot c (if u 2 then unit 2 else zero 4) := by
        cases u 2 <;> simp [hg0, c, dot_comm, dot_unit]
      have e3 : g (if u 3 then unit 3 else zero 4) = dot c (if u 3 then unit 3 else zero 4) := by
        cases u 3 <;> simp [hg0, c, dot_comm, dot_unit]
      rw [e0, e1, e2, e3]
    exact ⟨c, fun i => by rw [← hg_label i, hgc (label i)]⟩
  -- Since `perp T ⊆ Simplex4 = perp Hamming15`, we get `Hamming15 = perp (perp Hamming15) ⊆ perp (perp T) = T`.
  intro v
  constructor
  · intro hv
    apply (perp_perp hT v).mp
    intro f hf
    exact hv f (hperp f hf)
  · exact hTH v

def allTriples7 : List (Fin 7 × Fin 7 × Fin 7) :=
  (List.finRange 7).flatMap fun i =>
    (List.finRange 7).flatMap fun j =>
      (List.finRange 7).filterMap fun k =>
        if i.val < j.val && j.val < k.val then some (i, j, k) else none

theorem allTriples7_nodup : allTriples7.Nodup := by decide
theorem allTriples7_length : allTriples7.length = 35 := by decide

theorem allTriples7_mem (i j k : Fin 7) :
    (i, j, k) ∈ allTriples7 ↔ i.val < j.val ∧ j.val < k.val := by
  simp only [allTriples7, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i', j', k', h⟩
    split at h
    · rename_i hlt
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simpa [Bool.and_eq_true] using hlt
    · cases h
  · rintro ⟨hij, hjk⟩
    exact ⟨i, j, k, by simp [hij, hjk]⟩

private def toWord7 (p : Fin 7 × Fin 7 × Fin 7) : Word 7 :=
  unit p.1 ⊞ unit p.2.1 ⊞ unit p.2.2

private theorem toWord7_supp {i j k : Fin 7} (hij : i.val < j.val) (hjk : j.val < k.val) :
    ∀ a : Fin 7, toWord7 (i, j, k) a = true ↔ (a = i ∨ a = j ∨ a = k) := by
  have hne_ij : i ≠ j := fun h => by subst h; omega
  have hne_ik : i ≠ k := fun h => by subst h; omega
  have hne_jk : j ≠ k := fun h => by subst h; omega
  intro a
  simp only [toWord7, plus_apply, unit]
  by_cases h1 : i = a <;> by_cases h2 : j = a <;> by_cases h3 : k = a
  · subst h1; exact (hne_ij h2.symm).elim
  · subst h1; exact (hne_ij h2.symm).elim
  · subst h1; exact (hne_ik h3.symm).elim
  · subst h1; simp [h2, h3]
  · subst h2; exact (hne_jk h3.symm).elim
  · subst h2; simp [h1, h3]
  · subst h3; simp [h1, h2]
  · simp [h1, h2, h3, Ne.symm h1, Ne.symm h2, Ne.symm h3]

private theorem toWord7_weight {p : Fin 7 × Fin 7 × Fin 7} (hp : p ∈ allTriples7) :
    weight (toWord7 p) = 3 := by
  rcases p with ⟨i, j, k⟩
  obtain ⟨hij, hjk⟩ := (allTriples7_mem i j k).mp hp
  have hne_ij : i ≠ j := fun h => by subst h; omega
  have hne_ik : i ≠ k := fun h => by subst h; omega
  have hne_jk : j ≠ k := fun h => by subst h; omega
  unfold weight
  rw [size_eq (toWord7_supp hij hjk),
    size_split (p := fun a => a = i) (q := fun a => a = j ∨ a = k) (fun _ => Iff.rfl)
      (by rintro _ rfl (h | h); exact hne_ij h; exact hne_ik h),
    size_split (p := fun a => a = j) (q := fun a => a = k) (fun _ => Iff.rfl)
      (by rintro _ rfl h; exact hne_jk h),
    size_single, size_single, size_single]

private theorem toWord7_inj {p q : Fin 7 × Fin 7 × Fin 7} (hp : p ∈ allTriples7)
    (hq : q ∈ allTriples7) (heq : toWord7 p = toWord7 q) : p = q := by
  rcases p with ⟨i₁, j₁, k₁⟩
  rcases q with ⟨i₂, j₂, k₂⟩
  obtain ⟨hij₁, hjk₁⟩ := (allTriples7_mem i₁ j₁ k₁).mp hp
  obtain ⟨hij₂, hjk₂⟩ := (allTriples7_mem i₂ j₂ k₂).mp hq
  have hiff : ∀ a, (a = i₁ ∨ a = j₁ ∨ a = k₁) ↔ (a = i₂ ∨ a = j₂ ∨ a = k₂) := fun a => by
    rw [← toWord7_supp hij₁ hjk₁ a, ← toWord7_supp hij₂ hjk₂ a, heq]
  have hi1 := (hiff i₁).mp (Or.inl rfl)
  have hj1 := (hiff j₁).mp (Or.inr (Or.inl rfl))
  have hk1 := (hiff k₁).mp (Or.inr (Or.inr rfl))
  have hi2 := (hiff i₂).mpr (Or.inl rfl)
  have hj2 := (hiff j₂).mpr (Or.inr (Or.inl rfl))
  have hk2 := (hiff k₂).mpr (Or.inr (Or.inr rfl))
  have ei : i₁ = i₂ := Fin.ext (by
    rcases hi1 with h | h | h <;> rcases hi2 with h' | h' | h' <;>
      have := congrArg Fin.val h <;> have := congrArg Fin.val h' <;> omega)
  subst ei
  have ej : j₁ = j₂ := Fin.ext (by
    rcases hj1 with h | h | h <;> rcases hj2 with h' | h' | h' <;>
      have := congrArg Fin.val h <;> have := congrArg Fin.val h' <;> omega)
  subst ej
  have ek : k₁ = k₂ := Fin.ext (by
    rcases hk1 with h | h | h <;> rcases hk2 with h' | h' | h' <;>
      have := congrArg Fin.val h <;> have := congrArg Fin.val h' <;> omega)
  subst ek; rfl

/-- Incidence lower bound on `Word 7`: every nonzero functional sees at least 15 weight-3 words. -/
theorem incidence_word7_ge_15 {u : Word 7} (hu : u ≠ zero 7) :
    15 ≤ card (fun z : Word 7 => weight z = 3 ∧ dot u z = true) := by
  have hcomp : ∀ (b0 b1 b2 b3 b4 b5 b6 : Bool),
      (b0 || b1 || b2 || b3 || b4 || b5 || b6) = true →
      15 ≤ (allTriples7.filter fun p =>
        let f : Fin 7 → Bool := fun t => match t with
          | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3
          | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5 | ⟨6, _⟩ => b6
        f p.1 ^^ f p.2.1 ^^ f p.2.2).length := by
    decide
  let triples := allTriples7.filter fun p => u p.1 ^^ u p.2.1 ^^ u p.2.2
  have hlen : 15 ≤ triples.length := by
    have hne : (u 0 || u 1 || u 2 || u 3 || u 4 || u 5 || u 6) = true := by
      apply Classical.byContradiction
      intro hf
      apply hu
      funext t
      rcases t with ⟨tv, htv⟩
      cases h0 : u 0 <;> cases h1 : u 1 <;> cases h2 : u 2 <;> cases h3 : u 3 <;>
        cases h4 : u 4 <;> cases h5 : u 5 <;> cases h6 : u 6 <;>
        simp [h0, h1, h2, h3, h4, h5, h6] at hf
      match tv with
      | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
      | 4 => exact h4 | 5 => exact h5 | 6 => exact h6
    have h1 := hcomp (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (u 6) hne
    have hfeq : (fun t : Fin 7 => match t with
        | ⟨0, _⟩ => u 0 | ⟨1, _⟩ => u 1 | ⟨2, _⟩ => u 2 | ⟨3, _⟩ => u 3
        | ⟨4, _⟩ => u 4 | ⟨5, _⟩ => u 5 | ⟨6, _⟩ => u 6) = u := by
      funext t; rcases t with ⟨tv, htv⟩
      match tv with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl
    have heq_list : triples = allTriples7.filter fun p =>
        let f : Fin 7 → Bool := fun t => match t with
          | ⟨0, _⟩ => u 0 | ⟨1, _⟩ => u 1 | ⟨2, _⟩ => u 2 | ⟨3, _⟩ => u 3
          | ⟨4, _⟩ => u 4 | ⟨5, _⟩ => u 5 | ⟨6, _⟩ => u 6
        f p.1 ^^ f p.2.1 ^^ f p.2.2 := by
      dsimp only [triples]
      apply List.filter_congr
      intro p _
      have h1 := congrFun hfeq p.1
      have h2 := congrFun hfeq p.2.1
      have h3 := congrFun hfeq p.2.2
      simp only [h1, h2, h3]
    rw [heq_list]; exact h1
  have hnd : (triples.map toWord7).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem
      (fun hp hq hne he => hne (toWord7_inj (List.mem_filter.mp hp).1 (List.mem_filter.mp hq).1 he))
      (List.Pairwise.filter _ allTriples7_nodup)
  have hsub : ∀ z ∈ triples.map toWord7, z ∈ wlist (fun z => weight z = 3 ∧ dot u z = true) := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
    obtain ⟨hp7, hpxor⟩ := List.mem_filter.mp hp
    refine mem_wlist.mpr ⟨toWord7_weight hp7, ?_⟩
    unfold toWord7
    rw [dot_add_right, dot_add_right, dot_comm u, dot_unit, dot_comm u, dot_unit, dot_comm u, dot_unit]
    exact hpxor
  have hle := hnd.length_le_of_subset hsub
  rw [List.length_map] at hle
  unfold card
  omega

def allTriples15 : List (Fin 15 × Fin 15 × Fin 15) :=
  (List.finRange 15).flatMap fun i =>
    (List.finRange 15).flatMap fun j =>
      (List.finRange 15).filterMap fun k =>
        if i.val < j.val && j.val < k.val &&
           ((label i 0 ^^ label j 0) == label k 0) &&
           ((label i 1 ^^ label j 1) == label k 1) &&
           ((label i 2 ^^ label j 2) == label k 2) &&
           ((label i 3 ^^ label j 3) == label k 3) then
          some (i, j, k)
        else none

theorem allTriples15_nodup : allTriples15.Nodup := by decide
theorem allTriples15_length : allTriples15.length = 35 := by decide

theorem allTriples15_mem (i j k : Fin 15) :
    (i, j, k) ∈ allTriples15 ↔ i.val < j.val ∧ j.val < k.val ∧ label i ⊞ label j = label k := by
  simp only [allTriples15, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i', j', k', h⟩
    split at h
    · rename_i hcond
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      refine ⟨hcond.1.1.1.1.1, hcond.1.1.1.1.2, ?_⟩
      funext t; rcases t with ⟨tv, htv⟩
      match tv with
      | 0 => exact hcond.1.1.1.2
      | 1 => exact hcond.1.1.2
      | 2 => exact hcond.1.2
      | 3 => exact hcond.2
    · cases h
  · rintro ⟨hij, hjk, hlab⟩
    have h0 : (label i 0 ^^ label j 0) = label k 0 := congrFun hlab 0
    have h1 : (label i 1 ^^ label j 1) = label k 1 := congrFun hlab 1
    have h2 : (label i 2 ^^ label j 2) = label k 2 := congrFun hlab 2
    have h3 : (label i 3 ^^ label j 3) = label k 3 := congrFun hlab 3
    exact ⟨i, j, k, by simp [hij, hjk, h0, h1, h2, h3]⟩

private def toWord15 (p : Fin 15 × Fin 15 × Fin 15) : Word 15 :=
  unit p.1 ⊞ unit p.2.1 ⊞ unit p.2.2

private theorem toWord15_supp {i j k : Fin 15} (hij : i.val < j.val) (hjk : j.val < k.val) :
    ∀ a : Fin 15, toWord15 (i, j, k) a = true ↔ (a = i ∨ a = j ∨ a = k) := by
  have hne_ij : i ≠ j := fun h => by subst h; omega
  have hne_ik : i ≠ k := fun h => by subst h; omega
  have hne_jk : j ≠ k := fun h => by subst h; omega
  intro a
  simp only [toWord15, plus_apply, unit]
  by_cases h1 : i = a <;> by_cases h2 : j = a <;> by_cases h3 : k = a
  · subst h1; exact (hne_ij h2.symm).elim
  · subst h1; exact (hne_ij h2.symm).elim
  · subst h1; exact (hne_ik h3.symm).elim
  · subst h1; simp [h2, h3]
  · subst h2; exact (hne_jk h3.symm).elim
  · subst h2; simp [h1, h3]
  · subst h3; simp [h1, h2]
  · simp [h1, h2, h3, Ne.symm h1, Ne.symm h2, Ne.symm h3]

private theorem toWord15_mem {p : Fin 15 × Fin 15 × Fin 15} (hp : p ∈ allTriples15) :
    Hamming15 (toWord15 p) ∧ weight (toWord15 p) = 3 := by
  rcases p with ⟨i, j, k⟩
  obtain ⟨hij, hjk, hlab⟩ := (allTriples15_mem i j k).mp hp
  have hne_ij : i ≠ j := fun h => by subst h; omega
  have hne_ik : i ≠ k := fun h => by subst h; omega
  have hne_jk : j ≠ k := fun h => by subst h; omega
  constructor
  · intro u ⟨c, hc⟩
    simp only [toWord15, dot_add, dot_unit, hc i, hc j, hc k, ← hlab, dot_add_right]
    cases dot c (label i) <;> cases dot c (label j) <;> rfl
  · unfold weight
    rw [size_eq (toWord15_supp hij hjk),
      size_split (p := fun a => a = i) (q := fun a => a = j ∨ a = k) (fun _ => Iff.rfl)
        (by rintro _ rfl (h | h); exact hne_ij h; exact hne_ik h),
      size_split (p := fun a => a = j) (q := fun a => a = k) (fun _ => Iff.rfl)
        (by rintro _ rfl h; exact hne_jk h),
      size_single, size_single, size_single]

private theorem toWord15_inj {p q : Fin 15 × Fin 15 × Fin 15} (hp : p ∈ allTriples15)
    (hq : q ∈ allTriples15) (heq : toWord15 p = toWord15 q) : p = q := by
  rcases p with ⟨i₁, j₁, k₁⟩
  rcases q with ⟨i₂, j₂, k₂⟩
  obtain ⟨hij₁, hjk₁, _⟩ := (allTriples15_mem i₁ j₁ k₁).mp hp
  obtain ⟨hij₂, hjk₂, _⟩ := (allTriples15_mem i₂ j₂ k₂).mp hq
  have hiff : ∀ a, (a = i₁ ∨ a = j₁ ∨ a = k₁) ↔ (a = i₂ ∨ a = j₂ ∨ a = k₂) := fun a => by
    rw [← toWord15_supp hij₁ hjk₁ a, ← toWord15_supp hij₂ hjk₂ a, heq]
  have hi1 := (hiff i₁).mp (Or.inl rfl)
  have hj1 := (hiff j₁).mp (Or.inr (Or.inl rfl))
  have hk1 := (hiff k₁).mp (Or.inr (Or.inr rfl))
  have hi2 := (hiff i₂).mpr (Or.inl rfl)
  have hj2 := (hiff j₂).mpr (Or.inr (Or.inl rfl))
  have hk2 := (hiff k₂).mpr (Or.inr (Or.inr rfl))
  have ei : i₁ = i₂ := Fin.ext (by
    rcases hi1 with h | h | h <;> rcases hi2 with h' | h' | h' <;>
      have := congrArg Fin.val h <;> have := congrArg Fin.val h' <;> omega)
  subst ei
  have ej : j₁ = j₂ := Fin.ext (by
    rcases hj1 with h | h | h <;> rcases hj2 with h' | h' | h' <;>
      have := congrArg Fin.val h <;> have := congrArg Fin.val h' <;> omega)
  subst ej
  have ek : k₁ = k₂ := Fin.ext (by
    rcases hk1 with h | h | h <;> rcases hk2 with h' | h' | h' <;>
      have := congrArg Fin.val h <;> have := congrArg Fin.val h' <;> omega)
  subst ek; rfl

theorem card_weight3_word7 : card (fun z : Word 7 => weight z = 3) = 35 := by
  have hnd : (allTriples7.map toWord7).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem (fun hp hq hne he => hne (toWord7_inj hp hq he)) allTriples7_nodup
  have hperm : (allTriples7.map toWord7).Perm (wlist fun z : Word 7 => weight z = 3) := by
    apply (List.perm_ext_iff_of_nodup hnd (nodup_wlist _)).mpr
    intro z
    rw [List.mem_map, mem_wlist]
    constructor
    · rintro ⟨p, hp, rfl⟩; exact toWord7_weight hp
    · intro hw3
      have hl : (indices fun a : Fin 7 => z a = true).length = 3 := hw3
      have hsorted : (indices fun a : Fin 7 => z a = true).Pairwise (fun a b : Fin 7 => a.val < b.val) := by
        apply List.Pairwise.filter
        have : (List.finRange 7).Pairwise (fun a b : Fin 7 => a.val < b.val) := by decide
        exact this
      generalize hidx : indices (fun a : Fin 7 => z a = true) = l at hl hsorted
      match l with
      | [i, j, k] =>
        have hlt1 : i.val < j.val := (List.pairwise_cons.mp hsorted).1 j (by simp)
        have hlt2 : j.val < k.val := (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 k (by simp)
        refine ⟨(i, j, k), (allTriples7_mem i j k).mpr ⟨hlt1, hlt2⟩, ?_⟩
        funext a
        apply Bool.eq_iff_iff.mpr
        rw [toWord7_supp hlt1 hlt2 a]
        have hm : a ∈ [i, j, k] ↔ z a = true := by rw [← hidx, mem_indices]
        simpa [List.mem_cons] using hm
      | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hl
  have := hperm.length_eq
  rw [List.length_map, allTriples7_length] at this
  exact this.symm

/-- Exact count of weight-3 words in `Word 7` is 35, and `phi0` maps the 35 triples of `Hamming15` bijectively to them. -/
theorem phi0_triples_bijection :
    card (fun v : Word 15 => Hamming15 v ∧ weight v = 3) = 35 ∧
    card (fun z : Word 7 => weight z = 3) = 35 ∧
    (∀ v, Hamming15 v → weight v = 3 → weight (phi0 v) = 3) ∧
    (∀ v₁ v₂, Hamming15 v₁ → weight v₁ = 3 → Hamming15 v₂ → weight v₂ = 3 →
      phi0 v₁ = phi0 v₂ → v₁ = v₂) ∧
    (∀ z : Word 7, weight z = 3 → ∃ v, Hamming15 v ∧ weight v = 3 ∧ phi0 v = z) := by
  have hwt3 : ∀ v, Hamming15 v → weight v = 3 → weight (phi0 v) = 3 := by
    intro v hv hw3
    have hle := golay22_weight_le_left hv
    have hmod := phi0_weight_mod4 hv
    omega
  have hinj : ∀ v₁ v₂, Hamming15 v₁ → weight v₁ = 3 → Hamming15 v₂ → weight v₂ = 3 →
      phi0 v₁ = phi0 v₂ → v₁ = v₂ := by
    intro v₁ v₂ h1 hw1 h2 hw2 heq
    have hs : Simplex4 (v₁ ⊞ v₂) := (phi0_ker_iff (linear_hamming15.add_mem h1 h2)).mp
      (by rw [phi0_add, heq, plus_self])
    have hle6 : weight (v₁ ⊞ v₂) ≤ 6 := by
      have := weight_add_linear v₁ v₂; omega
    by_cases h0 : v₁ ⊞ v₂ = zero 15
    · have := congrArg (· ⊞ v₂) h0
      rwa [plus_assoc, plus_self, plus_zero, zero_plus] at this
    · have h8 := simplex4_weight hs h0; omega
  -- 35 ≤ card (triples of Hamming15) ≤ card (weight-3 in Word 7) = 35.
  have hge35 : 35 ≤ card (fun v : Word 15 => Hamming15 v ∧ weight v = 3) := by
    have hnd : (allTriples15.map toWord15).Nodup := by
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp_of_mem (fun hp hq hne he => hne (toWord15_inj hp hq he)) allTriples15_nodup
    have hsub : ∀ v ∈ allTriples15.map toWord15, v ∈ wlist (fun v => Hamming15 v ∧ weight v = 3) := by
      intro v hv
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
      exact mem_wlist.mpr (toWord15_mem hp)
    have hle := hnd.length_le_of_subset hsub
    rw [List.length_map, allTriples15_length] at hle
    exact hle
  have hle35 : card (fun v : Word 15 => Hamming15 v ∧ weight v = 3) ≤ 35 := by
    rw [← card_weight3_word7]
    exact card_inject phi0 (fun v hv => hwt3 v hv.1 hv.2)
      (fun v₁ v₂ h1 h2 heq => hinj v₁ v₂ h1.1 h1.2 h2.1 h2.2 heq)
  have hcard15 : card (fun v : Word 15 => Hamming15 v ∧ weight v = 3) = 35 := by omega
  have hsurj : ∀ z : Word 7, weight z = 3 → ∃ v, Hamming15 v ∧ weight v = 3 ∧ phi0 v = z := by
    -- Image of triples15 under phi0 is a subset of weight-3 words of same cardinality 35.
    let Im : Word 7 → Prop := fun z => ∃ v, Hamming15 v ∧ weight v = 3 ∧ phi0 v = z
    have hsub : ∀ z, Im z → weight z = 3 := by
      rintro z ⟨v, hv, hw, rfl⟩; exact hwt3 v hv hw
    have hcard_im : card Im = 35 := by
      apply Nat.le_antisymm
      · rw [← card_weight3_word7]; exact card_mono hsub
      · rw [← hcard15]
        exact card_inject phi0 (fun v hv => ⟨v, hv.1, hv.2, rfl⟩)
          (fun v₁ v₂ h1 h2 heq => hinj v₁ v₂ h1.1 h1.2 h2.1 h2.2 heq)
    exact subset_eq_of_card_eq hsub (by rw [hcard_im, card_weight3_word7])
  exact ⟨hcard15, card_weight3_word7, hwt3, hinj, hsurj⟩

end
end FJ.BinaryShadows