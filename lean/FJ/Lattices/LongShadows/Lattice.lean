import FJ.Lattices.LongShadows.Poly

/-!
# Positive Definite Integral Lattices, Characteristic Covectors, and Signed Moments

Formalizes the lattice foundations and Section 1 (`statement.tex`):
- `IntLattice n`, dual lattice `DualMem`, unimodularity `IsUnimodular`,
  orthogonal sums `orthSum` / `orthPow`, isometry `LatticeEquiv`.
- Finiteness of bounded-norm lattice and dual vectors via Cauchy-Schwarz.
- Characteristic covectors `IsCharCovector`, characteristic minimum `charMin` (`s(L)`).
- Unit-line splitting `L ≅ Z^j ⊥ L_red`, `reducedRank`, `reducedLattice`.
- `latticeOfDiscreteSubgroup` for sublattices, projections, and overlattices.
- Shortest lifts `X_w`, parts `Pset_w`, partition substitution.
- `PolyFun n d`, polarization identity, signed moment order `sigma`, loss `u`,
  twisted order `rho_ξ`, twisted deficit `R_ξ`, `NoUnitPart`, and Lemma 1.1.
-/
namespace FJ.Lattices.LongShadows

open Classical

/-! ### Cauchy-Schwarz and Bounded Box Finiteness for `SymBilin` -/

theorem SymBilin.cauchy_schwarz {n : Nat} (B : SymBilin n) (x y : RatVec n) :
    B.dot x y * B.dot x y ≤ B.qform x * B.qform y := by
  by_cases hy : y = zeroRat n
  · rw [hy, B.dot_zero_right]
    have h0 : B.qform (zeroRat n) = 0 := B.dot_zero_left (zeroRat n)
    rw [h0]; grind
  · have hqy : 0 < B.qform y := B.posDef y hy
    have hqynz : B.qform y ≠ 0 := by grind
    let t := B.dot x y / B.qform y
    have hnn : 0 ≤ B.qform (subRat x (smulRat t y)) := B.qform_nonneg _
    rw [B.qform_sub, B.dot_smul_right, B.qform_smul] at hnn
    have hmul : 0 ≤ (B.qform x - 2 * (t * B.dot x y) + t * t * B.qform y) * B.qform y :=
      Rat.mul_nonneg hnn (Rat.le_of_lt hqy)
    have ht : t * B.qform y = B.dot x y := rat_div_mul_cancel hqynz
    have hcalc : (B.qform x - 2 * (t * B.dot x y) + t * t * B.qform y) * B.qform y =
        B.qform x * B.qform y - B.dot x y * B.dot x y := by
      calc
        _ = B.qform x * B.qform y - 2 * ((t * B.qform y) * B.dot x y) + (t * B.qform y) * (t * B.qform y) := by grind
        _ = B.qform x * B.qform y - 2 * (B.dot x y * B.dot x y) + B.dot x y * B.dot x y := by rw [ht]
        _ = B.qform x * B.qform y - B.dot x y * B.dot x y := by grind
    rw [hcalc] at hmul
    grind

/-- For any positive definite `B : SymBilin n` and `j : Fin n`, there exists `u_j : RatVec n`
such that `B.dot x u_j = x j` for all `x`. -/
theorem SymBilin.exists_coord_dual {n : Nat} (B : SymBilin n) (j : Fin n) :
    ∃ u : RatVec n, ∀ x : RatVec n, B.dot x u = x j := by
  obtain ⟨e, hpos, _, hexp⟩ := exists_full_orth_basis B
  let u : RatVec n := fun k => sumFinRat fun i => (e i j / B.qform (e i)) * e i k
  refine ⟨u, fun x => ?_⟩
  have h1 : B.dot x u = sumFinRat fun i => (e i j / B.qform (e i)) * B.dot x (e i) := by
    change B.dot x (fun k => sumFinRat fun i => smulRat (e i j / B.qform (e i)) (e i) k) = _
    rw [B.dot_fin_sum_right (f := fun i => smulRat (e i j / B.qform (e i)) (e i))]
    apply sumFinRat_congr; intro i
    rw [B.dot_smul_right]
  rw [h1]
  have hx := congrFun (hexp x) j
  rw [hx]
  apply sumFinRat_congr; intro i
  rw [Rat.div_def, Rat.div_def]; grind

/-- Coordinate bound from norm bound: there exists `C : Nat` such that for all `x : RatVec n`
and `M : Rat`, `B.qform x ≤ M` implies `(x j)^2 ≤ C * M` for all `j`. -/
theorem SymBilin.exists_coord_bound {n : Nat} (B : SymBilin n) :
    ∃ C : Nat, ∀ (x : RatVec n) (j : Fin n), x j * x j ≤ (C : Rat) * B.qform x := by
  let u : Fin n → RatVec n := fun j => Classical.choose (B.exists_coord_dual j)
  have hu : ∀ j x, B.dot x (u j) = x j := fun j => Classical.choose_spec (B.exists_coord_dual j)
  -- Take `C = ∑ j, (B.qform (u j)).num.natAbs + 1` (works since `q ≤ q.num.natAbs` as `q.den ≥ 1`)
  let C : Nat := ((List.finRange n).map fun j => (B.qform (u j)).num.natAbs + 1).foldr (· + ·) 0
  refine ⟨C, fun x j => ?_⟩
  have hcs := B.cauchy_schwarz x (u j)
  rw [hu j x] at hcs
  have hqle : B.qform (u j) ≤ (C : Rat) := by
    have hq_le_num : B.qform (u j) ≤ (((B.qform (u j)).num.natAbs + 1 : Nat) : Rat) := by
      have hden := rat_mul_den (B.qform (u j))
      have hdpos : (1 : Rat) ≤ ((B.qform (u j)).den : Rat) := by
        have := Nat.pos_of_ne_zero (B.qform (u j)).den_nz
        exact Rat.natCast_le_natCast.mpr this
      have hnn : 0 ≤ B.qform (u j) := B.qform_nonneg (u j)
      have h1 : B.qform (u j) ≤ B.qform (u j) * ((B.qform (u j)).den : Rat) := by
        have : 0 ≤ B.qform (u j) * (((B.qform (u j)).den : Rat) - 1) :=
          Rat.mul_nonneg hnn (by grind)
        grind
      rw [hden] at h1
      have hnum : (B.qform (u j)).num ≤ ((B.qform (u j)).num.natAbs + 1 : Nat) := by omega
      have hnumQ : ((B.qform (u j)).num : Rat) ≤ (((B.qform (u j)).num.natAbs + 1 : Nat) : Rat) :=
        Rat.intCast_le_intCast.mpr hnum
      grind
    have hmem_le : ∀ (l : List Nat) (a : Nat), a ∈ l → a ≤ l.foldr (· + ·) 0 := by
      intro l a ha; induction l with
      | nil => cases ha
      | cons b l ih =>
        rcases List.mem_cons.mp ha with rfl | ha'
        · simp
        · have := ih ha'; simp; omega
    have hleC : (B.qform (u j)).num.natAbs + 1 ≤ C :=
      hmem_le _ _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
    have hleCQ : (((B.qform (u j)).num.natAbs + 1 : Nat) : Rat) ≤ (C : Rat) :=
      Rat.natCast_le_natCast.mpr hleC
    grind
  have hnn : 0 ≤ B.qform x := B.qform_nonneg x
  have hmul : B.qform x * B.qform (u j) ≤ B.qform x * (C : Rat) := by
    have : 0 ≤ B.qform x * ((C : Rat) - B.qform (u j)) := Rat.mul_nonneg hnn (by grind)
    grind
  grind

/-- Explicit finite list of integers in `[-R, R]`. -/
def intRangeSym (R : Nat) : List Int :=
  (List.range (2 * R + 1)).map fun (k : Nat) => (k : Int) - (R : Int)

theorem intRangeSym_nodup (R : Nat) : (intRangeSym R).Nodup := by
  unfold intRangeSym
  exact nodup_map_on List.nodup_range (fun a _ b _ h => by omega)

theorem mem_intRangeSym {R : Nat} {z : Int} (hlo : -(R : Int) ≤ z) (hhi : z ≤ (R : Int)) :
    z ∈ intRangeSym R := by
  unfold intRangeSym
  refine List.mem_map.mpr ⟨(z + (R : Int)).toNat, ?_, by omega⟩
  rw [List.mem_range]; omega

/-- Explicit `Nodup` list of all integer vectors in `[-R, R]^n`. -/
def intBox : (n : Nat) → Nat → List (IntVec n)
  | 0, _ => [zeroInt 0]
  | n + 1, R =>
    (intRangeSym R).flatMap fun a =>
      (intBox n R).map fun v => Fin.cases a v

theorem intBox_nodup (n R : Nat) : (intBox n R).Nodup := by
  induction n with
  | zero => simp [intBox]
  | succ n ih =>
    unfold intBox
    -- Prove nodup of flatMap over pairwise disjoint nodup lists
    have go : ∀ (l : List Int), l.Nodup →
        (l.flatMap fun a => (intBox n R).map fun v => Fin.cases (motive := fun _ => Int) a v).Nodup := by
      intro l hl; induction l with
      | nil => simp
      | cons a l ihl =>
        obtain ⟨han, hnd⟩ := List.nodup_cons.mp hl
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨nodup_map_on ih (fun u _ v _ heq => funext fun i => by
          have := congrFun heq i.succ; simpa using this), ihl hnd, ?_⟩
        intro x hx1 y hx2 heq
        subst heq
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx1
        obtain ⟨b, hb, hy⟩ := List.mem_flatMap.mp hx2
        obtain ⟨v, _, hveq⟩ := List.mem_map.mp hy
        have h0 := congrFun hveq 0
        simp at h0
        exact han (h0 ▸ hb)
    exact go (intRangeSym R) (intRangeSym_nodup R)

theorem mem_intBox {n R : Nat} {v : IntVec n} (h : ∀ i, -(R : Int) ≤ v i ∧ v i ≤ (R : Int)) :
    v ∈ intBox n R := by
  induction n with
  | zero =>
    have hv : v = zeroInt 0 := funext fun i => Fin.elim0 i
    rw [hv]; simp [intBox]
  | succ n ih =>
    unfold intBox
    rw [List.mem_flatMap]
    refine ⟨v 0, mem_intRangeSym (h 0).1 (h 0).2, List.mem_map.mpr ?_⟩
    refine ⟨fun i => v i.succ, ih (fun i => h i.succ), ?_⟩
    funext i; refine Fin.cases rfl (fun _ => rfl) i

/-! ### Positive Definite Integral Lattices -/

structure IntLattice (n : Nat) where
  gram : Fin n → Fin n → Int
  symm : ∀ i j, gram i j = gram j i
  posDef : ∀ v : IntVec n, v ≠ zeroInt n → 0 < normIntGram gram v

namespace IntLattice

variable {n : Nat} (L : IntLattice n)

abbrev bilin : SymBilin n := SymBilin.ofIntGram L.gram L.symm L.posDef
abbrev dotI (u v : IntVec n) : Int := dotIntGram L.gram u v
abbrev normI (u : IntVec n) : Int := dotIntGram L.gram u u
def normNat (u : IntVec n) : Nat := (L.normI u).toNat
abbrev dotQ (u v : RatVec n) : Rat := L.bilin.dot u v
abbrev normQ (u : RatVec n) : Rat := L.bilin.qform u

theorem dotQ_ofInt (u v : IntVec n) : L.dotQ (ofInt u) (ofInt v) = (L.dotI u v : Rat) :=
  SymBilin.ofIntGram_dot L.gram L.symm L.posDef u v

theorem normQ_ofInt (u : IntVec n) : L.normQ (ofInt u) = (L.normI u : Rat) :=
  L.dotQ_ofInt u u

theorem dotI_comm (u v : IntVec n) : L.dotI u v = L.dotI v u := by
  apply Rat.intCast_inj.mp
  rw [← L.dotQ_ofInt, ← L.dotQ_ofInt]
  exact L.bilin.dot_comm _ _

theorem dotI_zero_left (v : IntVec n) : L.dotI (zeroInt n) v = 0 := by
  apply Rat.intCast_inj.mp
  rw [← L.dotQ_ofInt, ofInt_zero]
  exact L.bilin.dot_zero_left _

theorem dotI_zero_right (u : IntVec n) : L.dotI u (zeroInt n) = 0 := by
  rw [L.dotI_comm]; exact L.dotI_zero_left u

theorem dotI_add_left (u₁ u₂ v : IntVec n) : L.dotI (addInt u₁ u₂) v = L.dotI u₁ v + L.dotI u₂ v := by
  apply Rat.intCast_inj.mp
  rw [Rat.intCast_add, ← L.dotQ_ofInt, ← L.dotQ_ofInt, ← L.dotQ_ofInt, ofInt_add]
  exact L.bilin.dot_add_left _ _ _

theorem dotI_add_right (u v₁ v₂ : IntVec n) : L.dotI u (addInt v₁ v₂) = L.dotI u v₁ + L.dotI u v₂ := by
  rw [L.dotI_comm, L.dotI_add_left, L.dotI_comm u v₁, L.dotI_comm u v₂]

theorem dotI_sub_left (u₁ u₂ v : IntVec n) : L.dotI (subInt u₁ u₂) v = L.dotI u₁ v - L.dotI u₂ v := by
  apply Rat.intCast_inj.mp
  rw [Rat.intCast_sub, ← L.dotQ_ofInt, ← L.dotQ_ofInt, ← L.dotQ_ofInt, ofInt_sub]
  exact L.bilin.dot_sub_left _ _ _

theorem dotI_sub_right (u v₁ v₂ : IntVec n) : L.dotI u (subInt v₁ v₂) = L.dotI u v₁ - L.dotI u v₂ := by
  rw [L.dotI_comm, L.dotI_sub_left, L.dotI_comm u v₁, L.dotI_comm u v₂]

theorem dotI_neg_left (u v : IntVec n) : L.dotI (negInt u) v = -L.dotI u v := by
  apply Rat.intCast_inj.mp
  rw [Rat.intCast_neg, ← L.dotQ_ofInt, ← L.dotQ_ofInt, ofInt_neg]
  exact L.bilin.dot_neg_left _ _

theorem dotI_neg_right (u v : IntVec n) : L.dotI u (negInt v) = -L.dotI u v := by
  rw [L.dotI_comm, L.dotI_neg_left, L.dotI_comm]

theorem dotI_smul_left (c : Int) (u v : IntVec n) : L.dotI (smulInt c u) v = c * L.dotI u v := by
  apply Rat.intCast_inj.mp
  rw [Rat.intCast_mul, ← L.dotQ_ofInt, ← L.dotQ_ofInt, ofInt_smul]
  exact L.bilin.dot_smul_left _ _ _

theorem dotI_smul_right (c : Int) (u v : IntVec n) : L.dotI u (smulInt c v) = c * L.dotI u v := by
  rw [L.dotI_comm, L.dotI_smul_left, L.dotI_comm]

theorem normI_nonneg (u : IntVec n) : 0 ≤ L.normI u := by
  have h := L.bilin.qform_nonneg (ofInt u)
  change 0 ≤ L.normQ (ofInt u) at h
  rw [L.normQ_ofInt] at h
  exact Rat.intCast_le_intCast.mp h

theorem normNat_cast (u : IntVec n) : (L.normNat u : Int) = L.normI u := by
  have := L.normI_nonneg u; unfold normNat; omega

theorem normI_eq_zero_iff (u : IntVec n) : L.normI u = 0 ↔ u = zeroInt n := by
  constructor
  · intro h
    apply Classical.byContradiction; intro hne
    have := L.posDef u hne
    change 0 < L.normI u at this; omega
  · rintro rfl; exact L.dotI_zero_left (zeroInt n)

theorem normI_add (u v : IntVec n) : L.normI (addInt u v) = L.normI u + 2 * L.dotI u v + L.normI v := by
  change L.dotI (addInt u v) (addInt u v) = L.dotI u u + 2 * L.dotI u v + L.dotI v v
  rw [L.dotI_add_left, L.dotI_add_right, L.dotI_add_right, L.dotI_comm v u]; omega

theorem normI_sub (u v : IntVec n) : L.normI (subInt u v) = L.normI u - 2 * L.dotI u v + L.normI v := by
  change L.dotI (subInt u v) (subInt u v) = L.dotI u u - 2 * L.dotI u v + L.dotI v v
  rw [L.dotI_sub_left, L.dotI_sub_right, L.dotI_sub_right, L.dotI_comm v u]; omega

theorem normI_neg (u : IntVec n) : L.normI (negInt u) = L.normI u := by
  change L.dotI (negInt u) (negInt u) = L.dotI u u
  rw [L.dotI_neg_left, L.dotI_neg_right]; omega

theorem normI_smul (c : Int) (u : IntVec n) : L.normI (smulInt c u) = c * c * L.normI u := by
  change L.dotI (smulInt c u) (smulInt c u) = c * c * L.dotI u u
  rw [L.dotI_smul_left, L.dotI_smul_right, Int.mul_assoc]

theorem dotI_linComb_left {m : Nat} (c : IntVec m) (b : Fin m → IntVec n) (v : IntVec n) :
    L.dotI (linCombInt c b) v = sumFinInt fun i => c i * L.dotI (b i) v := by
  apply Rat.intCast_inj.mp
  rw [← L.dotQ_ofInt, sumFinInt_cast_rat]
  have hlin : ofInt (linCombInt c b) = fun k => sumFinRat fun i => smulRat (c i : Rat) (ofInt (b i)) k := by
    funext k; simp only [ofInt, linCombInt, sumFinInt_cast_rat, smulRat, Rat.intCast_mul]
  change L.bilin.dot (ofInt (linCombInt c b)) (ofInt v) = _
  rw [hlin, L.bilin.dot_fin_sum_left (f := fun i => smulRat (c i : Rat) (ofInt (b i)))]
  apply sumFinRat_congr; intro i
  rw [L.bilin.dot_smul_left]
  have hq : L.bilin.dot (ofInt (b i)) (ofInt v) = (L.dotI (b i) v : Rat) := L.dotQ_ofInt (b i) v
  rw [hq, Rat.intCast_mul]

theorem dotI_linComb_right {m : Nat} (u : IntVec n) (c : IntVec m) (b : Fin m → IntVec n) :
    L.dotI u (linCombInt c b) = sumFinInt fun i => c i * L.dotI u (b i) := by
  rw [L.dotI_comm, L.dotI_linComb_left]
  apply sumFinInt_congr; intro i; rw [L.dotI_comm]

theorem cauchy_schwarz_int (u v : IntVec n) :
    L.dotI u v * L.dotI u v ≤ L.normI u * L.normI v := by
  have h := L.bilin.cauchy_schwarz (ofInt u) (ofInt v)
  change L.dotQ (ofInt u) (ofInt v) * L.dotQ (ofInt u) (ofInt v) ≤ L.normQ (ofInt u) * L.normQ (ofInt v) at h
  rw [L.dotQ_ofInt, L.normQ_ofInt, L.normQ_ofInt, ← Rat.intCast_mul, ← Rat.intCast_mul] at h
  exact Rat.intCast_le_intCast.mp h

/-- Finite `Nodup` list of all `v : IntVec n` with `L.normI v ≤ M`. -/
noncomputable def ballList (M : Nat) : List (IntVec n) :=
  let C := Classical.choose L.bilin.exists_coord_bound
  let R := C * M + 1
  (intBox n R).filter fun v => decide (L.normI v ≤ (M : Int))

theorem ballList_nodup (M : Nat) : (L.ballList M).Nodup :=
  (intBox_nodup n _).filter _

theorem mem_ballList {M : Nat} {v : IntVec n} :
    v ∈ L.ballList M ↔ L.normI v ≤ (M : Int) := by
  unfold ballList
  simp only [List.mem_filter, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · intro hle
    refine ⟨?_, hle⟩
    apply mem_intBox
    intro i
    let C := Classical.choose L.bilin.exists_coord_bound
    have hC := Classical.choose_spec L.bilin.exists_coord_bound (ofInt v) i
    change (v i : Rat) * (v i : Rat) ≤ (C : Rat) * L.normQ (ofInt v) at hC
    rw [L.normQ_ofInt] at hC
    have hleQ : (L.normI v : Rat) ≤ (M : Rat) := Rat.intCast_le_intCast.mpr hle
    have hCnn : (0 : Rat) ≤ (C : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le C)
    have hmul : (C : Rat) * (L.normI v : Rat) ≤ (C : Rat) * (M : Rat) := by
      have : 0 ≤ (C : Rat) * ((M : Rat) - (L.normI v : Rat)) := Rat.mul_nonneg hCnn (by grind)
      grind
    have hsqQ : ((v i * v i : Int) : Rat) ≤ (((C * M : Nat) : Int) : Rat) := by
      rw [Rat.intCast_mul]
      have hcast : (((C * M : Nat) : Int) : Rat) = (C : Rat) * (M : Rat) := by
        change ((C * M : Nat) : Rat) = _; exact Rat.natCast_mul C M
      rw [hcast]; grind
    have hsqI : v i * v i ≤ (C * M : Int) := Rat.intCast_le_intCast.mp hsqQ
    have hbound : (v i).natAbs ≤ C * M + 1 := by
      have h1 : (v i).natAbs * (v i).natAbs ≤ C * M := by
        apply Int.ofNat_le.mp
        rw [Int.natAbs_mul_self]
        exact hsqI
      have h2 : (v i).natAbs ≤ (v i).natAbs * (v i).natAbs := by
        cases (v i).natAbs with
        | zero => exact Nat.le_refl 0
        | succ k =>
          calc k + 1 = (k + 1) * 1 := (Nat.mul_one _).symm
            _ ≤ (k + 1) * (k + 1) := Nat.mul_le_mul_left (k + 1) (Nat.succ_pos k)
      omega
    let K := C * M + 1
    have hK : (v i).natAbs ≤ K := hbound
    change -(K : Int) ≤ v i ∧ v i ≤ (K : Int)
    constructor <;> omega

/-! ### Dual Lattice, Unimodularity, and Characteristic Covectors -/

/-- Membership in the dual lattice `L* ⊆ RatVec n`. -/
def DualMem (y : RatVec n) : Prop :=
  ∀ v : IntVec n, ∃ k : Int, L.dotQ y (ofInt v) = (k : Rat)

/-- Unimodularity: `L* = L`. -/
def IsUnimodular : Prop :=
  ∀ y : RatVec n, L.DualMem y → ∃ v : IntVec n, y = ofInt v

/-- Characteristic covector `w ∈ Char(L)`: `w ∈ L*` and `w · v ≡ v^2 (mod 2)` for all `v ∈ L`. -/
def IsCharCovector (w : RatVec n) : Prop :=
  L.DualMem w ∧ ∀ v : IntVec n, ∃ k : Int, L.dotQ w (ofInt v) - (L.normI v : Rat) = 2 * (k : Rat)

/-- Explicit dual basis vector `d_j ∈ L*` with `L.dotQ d_j (ofInt (unitInt i)) = δ_{ij}`. -/
noncomputable def dualBasisVec (j : Fin n) : RatVec n :=
  Classical.choose (L.bilin.exists_coord_dual j)

theorem dualBasisVec_dot (j : Fin n) (x : RatVec n) :
    L.dotQ x (L.dualBasisVec j) = x j :=
  Classical.choose_spec (L.bilin.exists_coord_dual j) x

/-- Every `y ∈ RatVec n` is determined by its pairings `u_j = y · e_j`:
`y = ∑_j (y · e_j) • dualBasisVec j`. -/
theorem dual_coords_expand (y : RatVec n) :
    y = fun k => sumFinRat fun j => L.dotQ y (ofInt (unitInt j)) * L.dualBasisVec j k := by
  let y' : RatVec n := fun k => sumFinRat fun j => L.dotQ y (ofInt (unitInt j)) * L.dualBasisVec j k
  have hdot : ∀ i : Fin n, L.dotQ (subRat y y') (ofInt (unitInt i)) = 0 := by
    intro i
    change L.bilin.dot (subRat y y') (ofInt (unitInt i)) = 0
    rw [L.bilin.dot_sub_left]
    have hy' : L.bilin.dot y' (ofInt (unitInt i)) = L.bilin.dot y (ofInt (unitInt i)) := by
      change L.bilin.dot (fun k => sumFinRat fun j => smulRat (L.dotQ y (ofInt (unitInt j))) (L.dualBasisVec j) k) _ = _
      rw [L.bilin.dot_fin_sum_left (f := fun j => smulRat (L.dotQ y (ofInt (unitInt j))) (L.dualBasisVec j))]
      rw [sumFinRat_congr (g := fun j : Fin n => if j = i then L.dotQ y (ofInt (unitInt i)) else 0) (fun j => by
        rw [L.bilin.dot_smul_left, L.bilin.dot_comm (L.dualBasisVec j)]
        have hdb : L.bilin.dot (ofInt (unitInt i)) (L.dualBasisVec j) = ofInt (unitInt i) j := L.dualBasisVec_dot j _
        rw [hdb]
        unfold ofInt unitInt
        by_cases h : j = i
        · subst h; simp
        · have hne : j ≠ i := h
          simp [hne])]
      rw [sumFinRat_single]
    rw [hy']; grind
  have hzero : L.normQ (subRat y y') = 0 := by
    have hexp : subRat y y' = fun k => sumFinRat fun i => (subRat y y' i) * ofInt (unitInt i) k := by
      funext k
      rw [sumFinRat_congr (g := fun i : Fin n => if i = k then subRat y y' i else 0) (fun i => by
        unfold ofInt unitInt
        by_cases h : i = k
        · subst h; simp
        · have hne : k ≠ i := fun heq => h heq.symm
          simp [h, hne])]
      exact (sumFinRat_single k (fun i => subRat y y' i)).symm
    calc L.bilin.dot (subRat y y') (subRat y y')
        = L.bilin.dot (subRat y y') (fun k => sumFinRat fun i => smulRat (subRat y y' i) (ofInt (unitInt i)) k) := by
          congr 1
      _ = sumFinRat (fun i => L.bilin.dot (subRat y y') (smulRat (subRat y y' i) (ofInt (unitInt i)))) :=
          L.bilin.dot_fin_sum_right (f := fun i => smulRat (subRat y y' i) (ofInt (unitInt i))) _
      _ = 0 := by
          apply sumFinRat_zero; intro i
          rw [L.bilin.dot_smul_right]
          have hd : L.bilin.dot (subRat y y') (ofInt (unitInt i)) = 0 := hdot i
          rw [hd]; grind
  have hsub0 := (L.bilin.qform_eq_zero_iff _).mp hzero
  funext k
  have hk := congrFun hsub0 k
  simp [subRat, zeroRat] at hk; grind

/-- Construct the dual vector `dualOfInt u ∈ L*` having `L.dotQ (dualOfInt u) (ofInt (unitInt j)) = u j`. -/
noncomputable def dualOfInt (u : IntVec n) : RatVec n :=
  fun k => sumFinRat fun j => (u j : Rat) * L.dualBasisVec j k

theorem dualOfInt_dot_unit (u : IntVec n) (i : Fin n) :
    L.dotQ (L.dualOfInt u) (ofInt (unitInt i)) = (u i : Rat) := by
  change L.bilin.dot (fun k => sumFinRat fun j => smulRat (u j : Rat) (L.dualBasisVec j) k) _ = _
  rw [L.bilin.dot_fin_sum_left (f := fun j => smulRat (u j : Rat) (L.dualBasisVec j))]
  rw [sumFinRat_congr (g := fun j : Fin n => if j = i then (u j : Rat) else 0) (fun j => by
    rw [L.bilin.dot_smul_left, L.bilin.dot_comm (L.dualBasisVec j)]
    have hdb : L.bilin.dot (ofInt (unitInt i)) (L.dualBasisVec j) = ofInt (unitInt i) j := L.dualBasisVec_dot j _
    rw [hdb]
    unfold ofInt unitInt
    by_cases h : j = i
    · subst h; simp
    · simp [h])]
  rw [sumFinRat_single]

theorem dualOfInt_dot (u v : IntVec n) :
    L.dotQ (L.dualOfInt u) (ofInt v) = (sumFinInt (fun i => u i * v i) : Rat) := by
  have hv : ofInt v = fun k => sumFinRat fun i => (v i : Rat) * ofInt (unitInt i) k := by
    funext k
    rw [sumFinRat_congr (g := fun i : Fin n => if i = k then (v i : Rat) else 0) (fun i => by
      unfold ofInt unitInt
      by_cases h : i = k
      · subst h; simp
      · have hne : k ≠ i := fun heq => h heq.symm
        simp [h, hne])]
    exact (sumFinRat_single k (fun i => (v i : Rat))).symm
  change L.bilin.dot (L.dualOfInt u) (ofInt v) = _
  rw [hv]
  change L.bilin.dot (L.dualOfInt u) (fun k => sumFinRat fun i => smulRat (v i : Rat) (ofInt (unitInt i)) k) = _
  rw [L.bilin.dot_fin_sum_right (f := fun i => smulRat (v i : Rat) (ofInt (unitInt i)))]
  rw [sumFinInt_cast_rat]
  apply sumFinRat_congr; intro i
  rw [L.bilin.dot_smul_right]
  have hdu : L.bilin.dot (L.dualOfInt u) (ofInt (unitInt i)) = (u i : Rat) := L.dualOfInt_dot_unit u i
  rw [hdu, Rat.intCast_mul]; grind

theorem dualMem_iff_exists_dualOfInt (y : RatVec n) :
    L.DualMem y ↔ ∃ u : IntVec n, y = L.dualOfInt u := by
  constructor
  · intro hy
    let u : IntVec n := fun j => Classical.choose (hy (unitInt j))
    have hu : ∀ j, L.dotQ y (ofInt (unitInt j)) = (u j : Rat) :=
      fun j => Classical.choose_spec (hy (unitInt j))
    refine ⟨u, ?_⟩
    conv => lhs; rw [L.dual_coords_expand y]
    funext k; unfold dualOfInt
    apply sumFinRat_congr; intro j; rw [hu j]
  · rintro ⟨u, rfl⟩ v
    exact ⟨sumFinInt (fun i => u i * v i), L.dualOfInt_dot u v⟩

/-- `Char(L)` is always nonempty: take `u_i = G_{ii}` and `w = dualOfInt u`. -/
theorem exists_charCovector : ∃ w : RatVec n, L.IsCharCovector w := by
  let u : IntVec n := fun i => L.gram i i
  refine ⟨L.dualOfInt u, (L.dualMem_iff_exists_dualOfInt _).mpr ⟨u, rfl⟩, fun v => ?_⟩
  rw [L.dualOfInt_dot]
  -- Show `2 ∣ (∑ i, G_{ii} v_i - ∑ i, ∑ j, G_{ij} v_i v_j)`
  have hmod2 : (sumFinInt (fun i => L.gram i i * v i) - L.normI v) % 2 = 0 := by
    have hsplit : L.normI v = sumFinInt (fun i => L.gram i i * (v i * v i)) +
        sumFinInt (fun i => sumFinInt (fun j => if i.val < j.val then 2 * (L.gram i j * v i * v j) else 0)) := by
      -- Split `∑_{i,j} G_{ij} v_i v_j` into diagonal (`i = j`), upper (`i < j`), and lower (`j < i`).
      have htri : ∀ i j : Fin n, L.gram i j * v i * v j =
          (if i = j then L.gram i j * v i * v j else 0) +
          (if i.val < j.val then L.gram i j * v i * v j else 0) +
          (if j.val < i.val then L.gram i j * v i * v j else 0) := by
        intro i j
        by_cases hij : i = j
        · subst hij; simp
        · have hne : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
          by_cases hlt : i.val < j.val
          · have hnot : ¬(j.val < i.val) := by omega
            simp [hij, hlt, hnot]
          · have hgt : j.val < i.val := by omega
            simp [hij, hlt, hgt]
      unfold normI dotIntGram
      rw [sumFinInt_congr (fun i => sumFinInt_congr (fun j => htri i j))]
      rw [sumFinInt_congr (fun i => by rw [sumFinInt_add, sumFinInt_add])]
      rw [sumFinInt_add, sumFinInt_add]
      have hdiag : sumFinInt (fun i => sumFinInt (fun j => if i = j then L.gram i j * v i * v j else 0)) =
          sumFinInt (fun i => L.gram i i * (v i * v i)) := by
        apply sumFinInt_congr; intro i
        rw [sumFinInt_congr (g := fun j => if j = i then L.gram i i * (v i * v i) else 0) (fun j => by
          by_cases h : j = i
          · subst h; simp [Int.mul_assoc]
          · have h' : i ≠ j := fun heq => h heq.symm
            simp [h, h'])]
        rw [sumFinInt_single]
      have hlower : sumFinInt (fun i => sumFinInt (fun j => if j.val < i.val then L.gram i j * v i * v j else 0)) =
          sumFinInt (fun i => sumFinInt (fun j => if i.val < j.val then L.gram i j * v i * v j else 0)) := by
        rw [sumFinInt_swap]
        apply sumFinInt_congr; intro i
        apply sumFinInt_congr; intro j
        by_cases h : i.val < j.val
        · simp only [h, ite_true, L.symm j i]
          have : L.gram i j * v j * v i = L.gram i j * v i * v j := by
            rw [Int.mul_assoc, Int.mul_comm (v j) (v i), ← Int.mul_assoc]
          exact this
        · simp [h]
      have htwice : sumFinInt (fun i => sumFinInt (fun j => if i.val < j.val then L.gram i j * v i * v j else 0)) +
          sumFinInt (fun i => sumFinInt (fun j => if i.val < j.val then L.gram i j * v i * v j else 0)) =
          sumFinInt (fun i => sumFinInt (fun j => if i.val < j.val then 2 * (L.gram i j * v i * v j) else 0)) := by
        rw [← sumFinInt_add]
        apply sumFinInt_congr; intro i
        rw [← sumFinInt_add]
        apply sumFinInt_congr; intro j
        by_cases h : i.val < j.val <;> simp [h]; omega
      rw [hdiag, hlower, Int.add_assoc, htwice]
    rw [hsplit]
    have h1 : 2 ∣ sumFinInt (fun i => L.gram i i * v i - L.gram i i * (v i * v i)) := by
      have go : ∀ l : List (Fin n), 2 ∣ sumListInt (l.map fun i => L.gram i i * v i - L.gram i i * (v i * v i)) := by
        intro l; induction l with
        | nil => exact ⟨0, rfl⟩
        | cons a l ih =>
          obtain ⟨k, hk⟩ := ih
          have heven : 2 ∣ (v a - v a * v a) := by
            have hrem : v a % 2 = 0 ∨ v a % 2 = 1 := by omega
            rcases hrem with hr | hr
            · have h2 : (v a * v a) % 2 = 0 := by rw [Int.mul_emod, hr]; rfl
              exact ⟨(v a - v a * v a) / 2, by omega⟩
            · have h2 : (v a * v a) % 2 = 1 := by rw [Int.mul_emod, hr]; rfl
              exact ⟨(v a - v a * v a) / 2, by omega⟩
          obtain ⟨t, ht⟩ := heven
          refine ⟨L.gram a a * t + k, ?_⟩
          simp only [List.map_cons, sumListInt_cons, hk]
          have : L.gram a a * v a - L.gram a a * (v a * v a) = L.gram a a * (v a - v a * v a) :=
            (Int.mul_sub _ _ _).symm
          rw [this, ht]
          have : L.gram a a * (2 * t) = 2 * (L.gram a a * t) := by
            rw [← Int.mul_assoc, Int.mul_comm (L.gram a a) 2, Int.mul_assoc]
          omega
      exact go (List.finRange n)
    have h2 : 2 ∣ sumFinInt (fun i => sumFinInt (fun j => if i.val < j.val then 2 * (L.gram i j * v i * v j) else 0)) := by
      have go : ∀ l : List (Fin n),
          2 ∣ sumListInt (l.map fun i => sumFinInt (fun j => if i.val < j.val then 2 * (L.gram i j * v i * v j) else 0)) := by
        intro l; induction l with
        | nil => exact ⟨0, rfl⟩
        | cons a l ih =>
          obtain ⟨k, hk⟩ := ih
          have hinner : 2 ∣ sumFinInt (fun j => if a.val < j.val then 2 * (L.gram a j * v a * v j) else 0) := by
            have hmul : sumFinInt (fun j => if a.val < j.val then 2 * (L.gram a j * v a * v j) else 0) =
                2 * sumFinInt (fun j => if a.val < j.val then L.gram a j * v a * v j else 0) := by
              rw [← sumFinInt_mul_left]
              apply sumFinInt_congr; intro j; by_cases h : a.val < j.val <;> simp [h]
            exact ⟨_, hmul⟩
          obtain ⟨m, hm⟩ := hinner
          refine ⟨m + k, ?_⟩
          simp only [List.map_cons, sumListInt_cons, hm, hk]; omega
      exact go (List.finRange n)
    obtain ⟨k1, hk1⟩ := h1
    obtain ⟨k2, hk2⟩ := h2
    rw [sumFinInt_sub] at hk1
    omega
  refine ⟨(sumFinInt (fun i => u i * v i) - L.normI v) / 2, ?_⟩
  have heq : sumFinInt (fun i => u i * v i) - L.normI v = 2 * ((sumFinInt (fun i => u i * v i) - L.normI v) / 2) := by
    simp only [u]; omega
  have hq := congrArg (fun z : Int => (z : Rat)) heq
  rw [Rat.intCast_sub, Rat.intCast_mul] at hq
  exact hq

/-- Every dual vector `y = dualOfInt u` with `L.normQ y ≤ M` has `u` in a bounded box. -/
theorem dual_ball_finite (M : Rat) :
    ∃ R : Nat, ∀ u : IntVec n, L.normQ (L.dualOfInt u) ≤ M → u ∈ intBox n R := by
  -- For each `i`, `(u i)^2 = (L.dotQ (dualOfInt u) (ofInt (unitInt i)))^2 ≤ L.normQ (dualOfInt u) * L.normI (unitInt i)`.
  let maxG : Nat := ((List.finRange n).map fun i => (L.normI (unitInt i)).toNat).foldr (· + ·) 0
  let Mnat : Nat := M.num.natAbs + 1
  let R : Nat := maxG * Mnat + 1
  refine ⟨R, fun u hle => ?_⟩
  apply mem_intBox
  intro i
  have hcs := L.bilin.cauchy_schwarz (L.dualOfInt u) (ofInt (unitInt i))
  change L.dotQ (L.dualOfInt u) (ofInt (unitInt i)) * L.dotQ (L.dualOfInt u) (ofInt (unitInt i)) ≤
    L.normQ (L.dualOfInt u) * L.normQ (ofInt (unitInt i)) at hcs
  rw [L.dualOfInt_dot_unit, L.normQ_ofInt] at hcs
  have hM : M ≤ (Mnat : Rat) := by
    have hden := rat_mul_den M
    have hdpos : (1 : Rat) ≤ (M.den : Rat) := Rat.natCast_le_natCast.mpr (Nat.pos_of_ne_zero M.den_nz)
    by_cases hMnn : 0 ≤ M
    · have h1 : M ≤ M * (M.den : Rat) := by
        have : 0 ≤ M * ((M.den : Rat) - 1) := Rat.mul_nonneg hMnn (by grind)
        grind
      rw [hden] at h1
      have hnum : M.num ≤ (Mnat : Int) := by simp [Mnat]; omega
      have hnumQ : (M.num : Rat) ≤ (Mnat : Rat) := Rat.intCast_le_intCast.mpr hnum
      grind
    · have : (0 : Rat) ≤ (Mnat : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le _)
      grind
  have hG : L.normI (unitInt i) ≤ (maxG : Int) := by
    have hnn := L.normI_nonneg (unitInt i)
    have hmem_le : ∀ (l : List Nat) (a : Nat), a ∈ l → a ≤ l.foldr (· + ·) 0 := by
      intro l a ha; induction l with
      | nil => cases ha
      | cons b l ih =>
        rcases List.mem_cons.mp ha with rfl | ha'
        · simp
        · have := ih ha'; simp; omega
    have := hmem_le ((List.finRange n).map fun j => (L.normI (unitInt j)).toNat)
      (L.normI (unitInt i)).toNat (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
    omega
  have hGq : (L.normI (unitInt i) : Rat) ≤ (maxG : Rat) := Rat.intCast_le_intCast.mpr hG
  have hGnn : (0 : Rat) ≤ (L.normI (unitInt i) : Rat) := by
    have := L.normI_nonneg (unitInt i); exact Rat.intCast_le_intCast.mpr this
  have hMnn : (0 : Rat) ≤ (Mnat : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le _)
  have hprod : L.normQ (L.dualOfInt u) * (L.normI (unitInt i) : Rat) ≤ (Mnat : Rat) * (maxG : Rat) := by
    have h1 : L.normQ (L.dualOfInt u) * (L.normI (unitInt i) : Rat) ≤ (Mnat : Rat) * (L.normI (unitInt i) : Rat) := by
      have : 0 ≤ ((Mnat : Rat) - L.normQ (L.dualOfInt u)) * (L.normI (unitInt i) : Rat) :=
        Rat.mul_nonneg (by grind) hGnn
      grind
    have h2 : (Mnat : Rat) * (L.normI (unitInt i) : Rat) ≤ (Mnat : Rat) * (maxG : Rat) := by
      have : 0 ≤ (Mnat : Rat) * ((maxG : Rat) - (L.normI (unitInt i) : Rat)) :=
        Rat.mul_nonneg hMnn (by grind)
      grind
    grind
  have hsqQ : ((u i * u i : Int) : Rat) ≤ (((maxG * Mnat : Nat) : Int) : Rat) := by
    rw [Rat.intCast_mul]
    have hc : (((maxG * Mnat : Nat) : Int) : Rat) = (maxG : Rat) * (Mnat : Rat) := by
      change ((maxG * Mnat : Nat) : Rat) = _; exact Rat.natCast_mul maxG Mnat
    rw [hc]; grind
  have hsqI : u i * u i ≤ (maxG * Mnat : Int) := Rat.intCast_le_intCast.mp hsqQ
  have hbound : (u i).natAbs ≤ R := by
    have h1 : (u i).natAbs * (u i).natAbs ≤ maxG * Mnat := by
      apply Int.ofNat_le.mp
      rw [Int.natAbs_mul_self]
      exact hsqI
    have h2 : (u i).natAbs ≤ (u i).natAbs * (u i).natAbs := by
      cases (u i).natAbs with
      | zero => exact Nat.le_refl 0
      | succ k =>
        calc k + 1 = (k + 1) * 1 := (Nat.mul_one _).symm
          _ ≤ (k + 1) * (k + 1) := Nat.mul_le_mul_left (k + 1) (Nat.succ_pos k)
    omega
  constructor <;> omega

/-- Existence of a minimum-norm characteristic covector in `Char(L)`. -/
theorem exists_charMin :
    ∃ w : RatVec n, L.IsCharCovector w ∧ ∀ u : RatVec n, L.IsCharCovector u → L.normQ w ≤ L.normQ u := by
  obtain ⟨w₀, hw₀⟩ := L.exists_charCovector
  obtain ⟨R, hR⟩ := L.dual_ball_finite (L.normQ w₀)
  -- Minimize `L.normQ (L.dualOfInt u)` over the nonempty finite list of `u ∈ intBox n R` with `IsCharCovector (dualOfInt u)`
  let cands := (intBox n R).filter fun u => decide (L.IsCharCovector (L.dualOfInt u))
  have hcands_ne : cands ≠ [] := by
    obtain ⟨u₀, hu₀⟩ := (L.dualMem_iff_exists_dualOfInt w₀).mp hw₀.1
    have hmem : u₀ ∈ cands := by
      simp only [cands, List.mem_filter, decide_eq_true_eq]
      refine ⟨hR u₀ (by rw [← hu₀]; grind), ?_⟩
      rw [← hu₀]; exact hw₀
    intro hnil; rw [hnil] at hmem; cases hmem
  have hmin_list : ∀ (l : List (IntVec n)), l ≠ [] →
      ∃ u ∈ l, ∀ v ∈ l, L.normQ (L.dualOfInt u) ≤ L.normQ (L.dualOfInt v) := by
    intro l; induction l with
    | nil => intro h; exact (h rfl).elim
    | cons a l ih =>
      intro _
      cases l with
      | nil => exact ⟨a, by simp, fun v hv => by simp at hv; subst hv; grind⟩
      | cons b l' =>
        obtain ⟨m, hm, hmin⟩ := ih (by simp)
        rcases @Rat.le_total (L.normQ (L.dualOfInt a)) (L.normQ (L.dualOfInt m)) with h | h
        · refine ⟨a, by simp, fun v hv => ?_⟩
          rcases List.mem_cons.mp hv with rfl | hv'
          · grind
          · have := hmin v hv'; grind
        · refine ⟨m, by simp [hm], fun v hv => ?_⟩
          rcases List.mem_cons.mp hv with rfl | hv'
          · exact h
          · exact hmin v hv'
  obtain ⟨u, hu_mem, hu_min⟩ := hmin_list cands hcands_ne
  simp only [cands, List.mem_filter, decide_eq_true_eq] at hu_mem
  refine ⟨L.dualOfInt u, hu_mem.2, fun v hv => ?_⟩
  rcases @Rat.le_total (L.normQ v) (L.normQ w₀) with hle | hgt
  · obtain ⟨uv, rfl⟩ := (L.dualMem_iff_exists_dualOfInt v).mp hv.1
    apply hu_min uv
    simp only [cands, List.mem_filter, decide_eq_true_eq]
    exact ⟨hR uv hle, hv⟩
  · obtain ⟨u₀, hu₀⟩ := (L.dualMem_iff_exists_dualOfInt w₀).mp hw₀.1
    have hle0 : L.normQ (L.dualOfInt u) ≤ L.normQ (L.dualOfInt u₀) := by
      apply hu_min u₀
      simp only [cands, List.mem_filter, decide_eq_true_eq]
      exact ⟨hR u₀ (by rw [← hu₀]; grind), by rw [← hu₀]; exact hw₀⟩
    rw [← hu₀] at hle0; grind

/-- Characteristic minimum `s(L) : Rat` of an integral lattice `L`. -/
noncomputable def charMin : Rat :=
  L.normQ (Classical.choose L.exists_charMin)

theorem charMin_nonneg : 0 ≤ L.charMin :=
  L.bilin.qform_nonneg _

theorem charMin_le {w : RatVec n} (hw : L.IsCharCovector w) : L.charMin ≤ L.normQ w :=
  (Classical.choose_spec L.exists_charMin).2 w hw

theorem exists_charMin_witness :
    ∃ w : RatVec n, L.IsCharCovector w ∧ L.normQ w = L.charMin :=
  ⟨Classical.choose L.exists_charMin, (Classical.choose_spec L.exists_charMin).1, rfl⟩

/-! ### Orthogonal Sums, Standard Lattice `Z^j`, and Isometry `LatticeEquiv` -/

/-- Standard integer lattice `Z^n`. -/
def stdLattice (n : Nat) : IntLattice n where
  gram := fun i j => if i = j then 1 else 0
  symm := fun i j => by
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := fun heq => h heq.symm
      simp [h, h']
  posDef := fun v hv => by
    have hex : ∃ i, v i ≠ 0 :=
      Classical.byContradiction fun hall => hv (funext fun i =>
        Classical.byContradiction fun hne => hall ⟨i, hne⟩)
    obtain ⟨i₀, hi₀⟩ := hex
    have hdiag : normIntGram (fun i j => if i = j then (1 : Int) else 0) v =
        sumFinInt (fun i => v i * v i) := by
      unfold normIntGram dotIntGram
      apply sumFinInt_congr; intro i
      rw [sumFinInt_congr (g := fun j => if j = i then v i * v i else 0) (fun j => by
        by_cases h : j = i
        · subst h; simp
        · have h' : i ≠ j := fun heq => h heq.symm
          simp [h, h'])]
      rw [sumFinInt_single]
    rw [hdiag]
    have hnn : ∀ l : List (Fin n), 0 ≤ sumListInt (l.map fun i => v i * v i) := by
      intro l; induction l with
      | nil => simp
      | cons a l ih => simp only [List.map_cons, sumListInt_cons]; have := int_sq_nonneg (v a); omega
    have hge : v i₀ * v i₀ ≤ sumFinInt (fun i => v i * v i) := by
      have hdiff : 0 ≤ sumFinInt (fun i => v i * v i - if i = i₀ then v i * v i else 0) := by
        have go : ∀ l : List (Fin n), 0 ≤ sumListInt (l.map fun i => v i * v i - if i = i₀ then v i * v i else 0) := by
          intro l; induction l with
          | nil => simp
          | cons a l ih =>
            simp only [List.map_cons, sumListInt_cons]
            by_cases h : a = i₀
            · subst h; simp; omega
            · simp [h]; have := int_sq_nonneg (v a); omega
        exact go (List.finRange n)
      rw [sumFinInt_sub, sumFinInt_single] at hdiff; omega
    have hpos := int_sq_pos hi₀
    omega

/-- Helper: splitting `sumFinInt` over `Fin (m₁ + m₂)`. -/
theorem sumFinInt_split {m₁ m₂ : Nat} (f : Fin (m₁ + m₂) → Int) :
    sumFinInt f = sumFinInt (fun i : Fin m₁ => f ⟨i.val, by omega⟩) +
                  sumFinInt (fun i : Fin m₂ => f ⟨m₁ + i.val, by omega⟩) := by
  induction m₂ with
  | zero =>
    have hz : sumFinInt (fun i : Fin 0 => f ⟨m₁ + i.val, by omega⟩) = 0 := rfl
    rw [hz, Int.add_zero]
    exact sumFinInt_congr (fun _ => rfl)
  | succ k ih =>
    have hlast : ∀ (m : Nat) (g : Fin (m + 1) → Int),
        sumFinInt g = sumFinInt (fun i : Fin m => g i.castSucc) + g (Fin.last m) := by
      intro m g
      unfold sumFinInt
      rw [List.finRange_succ_last, List.map_append, sumListInt_append,
          List.map_cons, List.map_nil, sumListInt_cons, sumListInt_nil, List.map_map]
      have hcomp : (g ∘ Fin.castSucc) = (fun i : Fin m => g i.castSucc) := rfl
      rw [hcomp]; omega
    rw [hlast (m₁ + k) f, hlast k (fun i : Fin (k + 1) => f ⟨m₁ + i.val, by omega⟩)]
    have hih := ih (fun i : Fin (m₁ + k) => f i.castSucc)
    have h1 : (fun i : Fin m₁ => f (Fin.castSucc ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m₁ k)⟩)) =
        (fun i : Fin m₁ => f ⟨i.val, by omega⟩) :=
      funext fun _ => rfl
    have h2 : (fun i : Fin k => f (Fin.castSucc ⟨m₁ + i.val, Nat.add_lt_add_left i.isLt m₁⟩)) =
        (fun i : Fin k => f ⟨m₁ + (i.castSucc : Fin (k + 1)).val, by omega⟩) :=
      funext fun _ => rfl
    rw [h1, h2] at hih
    simp only [Fin.last] at ⊢
    omega

/-- Orthogonal direct sum `L₁ ⊥ L₂` of two positive definite integral lattices. -/
def orthSum {n₁ n₂ : Nat} (L₁ : IntLattice n₁) (L₂ : IntLattice n₂) : IntLattice (n₁ + n₂) where
  gram := fun i j =>
    if hi : i.val < n₁ then
      if hj : j.val < n₁ then L₁.gram ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if hj : j.val < n₁ then 0 else L₂.gram ⟨i.val - n₁, by omega⟩ ⟨j.val - n₁, by omega⟩
  symm := fun i j => by
    by_cases hi : i.val < n₁ <;> by_cases hj : j.val < n₁
    · simp only [hi, hj, dite_true]; exact L₁.symm _ _
    · simp [hi, hj]
    · simp [hi, hj]
    · simp only [hi, hj, dite_false]; exact L₂.symm _ _
  posDef := fun v hv => by
    let v₁ : IntVec n₁ := fun i => v ⟨i.val, by omega⟩
    let v₂ : IntVec n₂ := fun i => v ⟨n₁ + i.val, by omega⟩
    have hsplit : normIntGram (fun i j : Fin (n₁ + n₂) =>
        if hi : i.val < n₁ then
          if hj : j.val < n₁ then L₁.gram ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
        else
          if hj : j.val < n₁ then 0 else L₂.gram ⟨i.val - n₁, by omega⟩ ⟨j.val - n₁, by omega⟩) v =
        L₁.normI v₁ + L₂.normI v₂ := by
      unfold normIntGram dotIntGram
      rw [sumFinInt_split]
      congr 1
      · apply sumFinInt_congr; intro i
        rw [sumFinInt_split]
        have hpart1 : sumFinInt (fun j : Fin n₁ =>
            (if hi : (⟨i.val, by omega⟩ : Fin (n₁ + n₂)).val < n₁ then
              if hj : (⟨j.val, by omega⟩ : Fin (n₁ + n₂)).val < n₁ then
                L₁.gram ⟨(⟨i.val, by omega⟩ : Fin (n₁ + n₂)).val, hi⟩ ⟨(⟨j.val, by omega⟩ : Fin (n₁ + n₂)).val, hj⟩
              else 0
            else
              if hj : (⟨j.val, by omega⟩ : Fin (n₁ + n₂)).val < n₁ then 0
              else L₂.gram ⟨(⟨i.val, by omega⟩ : Fin (n₁ + n₂)).val - n₁, by omega⟩ ⟨(⟨j.val, by omega⟩ : Fin (n₁ + n₂)).val - n₁, by omega⟩) *
            v ⟨i.val, by omega⟩ * v ⟨j.val, by omega⟩) =
            sumFinInt (fun j : Fin n₁ => L₁.gram i j * v₁ i * v₁ j) := by
          apply sumFinInt_congr; intro j; simp [i.isLt, j.isLt, v₁]
        have hpart2 : sumFinInt (fun j : Fin n₂ =>
            (if hi : (⟨i.val, by omega⟩ : Fin (n₁ + n₂)).val < n₁ then
              if hj : (⟨n₁ + j.val, by omega⟩ : Fin (n₁ + n₂)).val < n₁ then
                L₁.gram ⟨(⟨i.val, by omega⟩ : Fin (n₁ + n₂)).val, hi⟩ ⟨(⟨n₁ + j.val, by omega⟩ : Fin (n₁ + n₂)).val, hj⟩
              else 0
            else
              if hj : (⟨n₁ + j.val, by omega⟩ : Fin (n₁ + n₂)).val < n₁ then 0
              else L₂.gram ⟨(⟨i.val, by omega⟩ : Fin (n₁ + n₂)).val - n₁, by omega⟩ ⟨(⟨n₁ + j.val, by omega⟩ : Fin (n₁ + n₂)).val - n₁, by omega⟩) *
            v ⟨i.val, by omega⟩ * v ⟨n₁ + j.val, by omega⟩) = 0 :=
          sumFinInt_zero _ (fun j => by
            have hnot : ¬(n₁ + j.val < n₁) := by omega
            simp [i.isLt, hnot])
        rw [hpart1, hpart2]; omega
      · apply sumFinInt_congr; intro i
        rw [sumFinInt_split]
        have hnoti : ¬(n₁ + i.val < n₁) := by omega
        have hpart1 : sumFinInt (fun j : Fin n₁ =>
            (if hi : (⟨n₁ + i.val, by omega⟩ : Fin (n₁ + n₂)).val < n₁ then
              if hj : (⟨j.val, by omega⟩ : Fin (n₁ + n₂)).val < n₁ then
                L₁.gram ⟨(⟨n₁ + i.val, by omega⟩ : Fin (n₁ + n₂)).val, hi⟩ ⟨(⟨j.val, by omega⟩ : Fin (n₁ + n₂)).val, hj⟩
              else 0
            else
              if hj : (⟨j.val, by omega⟩ : Fin (n₁ + n₂)).val < n₁ then 0
              else L₂.gram ⟨(⟨n₁ + i.val, by omega⟩ : Fin (n₁ + n₂)).val - n₁, by omega⟩ ⟨(⟨j.val, by omega⟩ : Fin (n₁ + n₂)).val - n₁, by omega⟩) *
            v ⟨n₁ + i.val, by omega⟩ * v ⟨j.val, by omega⟩) = 0 :=
          sumFinInt_zero _ (fun j => by simp [hnoti, j.isLt])
        have hpart2 : sumFinInt (fun j : Fin n₂ =>
            (if hi : (⟨n₁ + i.val, by omega⟩ : Fin (n₁ + n₂)).val < n₁ then
              if hj : (⟨n₁ + j.val, by omega⟩ : Fin (n₁ + n₂)).val < n₁ then
                L₁.gram ⟨(⟨n₁ + i.val, by omega⟩ : Fin (n₁ + n₂)).val, hi⟩ ⟨(⟨n₁ + j.val, by omega⟩ : Fin (n₁ + n₂)).val, hj⟩
              else 0
            else
              if hj : (⟨n₁ + j.val, by omega⟩ : Fin (n₁ + n₂)).val < n₁ then 0
              else L₂.gram ⟨(⟨n₁ + i.val, by omega⟩ : Fin (n₁ + n₂)).val - n₁, by omega⟩ ⟨(⟨n₁ + j.val, by omega⟩ : Fin (n₁ + n₂)).val - n₁, by omega⟩) *
            v ⟨n₁ + i.val, by omega⟩ * v ⟨n₁ + j.val, by omega⟩) =
            sumFinInt (fun j : Fin n₂ => L₂.gram i j * v₂ i * v₂ j) := by
          apply sumFinInt_congr; intro j
          have hnotj : ¬(n₁ + j.val < n₁) := by omega
          simp only [hnoti, hnotj, dite_false, v₂]
          have hi' : (⟨n₁ + i.val - n₁, by omega⟩ : Fin n₂) = i := Fin.ext (by simp)
          have hj' : (⟨n₁ + j.val - n₁, by omega⟩ : Fin n₂) = j := Fin.ext (by simp)
          rw [hi', hj']
        rw [hpart1, hpart2]; omega
    rw [hsplit]
    have hnn1 := L₁.normI_nonneg v₁
    have hnn2 := L₂.normI_nonneg v₂
    by_cases hv1 : v₁ = zeroInt n₁
    · have hv2 : v₂ ≠ zeroInt n₂ := by
        intro hv20; apply hv; funext i
        by_cases hi : i.val < n₁
        · have := congrFun hv1 ⟨i.val, hi⟩; simpa [v₁, zeroInt] using this
        · have h := congrFun hv20 ⟨i.val - n₁, by omega⟩
          simp only [v₂, zeroInt] at h ⊢
          have heq : (⟨n₁ + (i.val - n₁), by omega⟩ : Fin (n₁ + n₂)) = i := Fin.ext (by simp; omega)
          rw [heq] at h; exact h
      have hpos2 := L₂.posDef v₂ hv2
      change 0 < L₂.normI v₂ at hpos2; omega
    · have hpos1 := L₁.posDef v₁ hv1
      change 0 < L₁.normI v₁ at hpos1; omega

/-- `k`-fold orthogonal power `L^{⊥ k}` of rank `n * k`. -/
def orthPow {n : Nat} (L : IntLattice n) : (k : Nat) → IntLattice (n * k)
  | 0 => stdLattice 0
  | k + 1 => orthSum (orthPow L k) L

/-- Isometry between two integral lattices. -/
def LatticeEquiv {n m : Nat} (L₁ : IntLattice n) (L₂ : IntLattice m) : Prop :=
  ∃ (φ : IntVec n → IntVec m) (ψ : IntVec m → IntVec n),
    (∀ u, ψ (φ u) = u) ∧
    (∀ v, φ (ψ v) = v) ∧
    (∀ u₁ u₂, φ (addInt u₁ u₂) = addInt (φ u₁) (φ u₂)) ∧
    (∀ u₁ u₂, L₂.dotI (φ u₁) (φ u₂) = L₁.dotI u₁ u₂)

theorem LatticeEquiv.refl {n : Nat} (L : IntLattice n) : LatticeEquiv L L :=
  ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem LatticeEquiv.symm {n m : Nat} {L₁ : IntLattice n} {L₂ : IntLattice m}
    (h : LatticeEquiv L₁ L₂) : LatticeEquiv L₂ L₁ := by
  obtain ⟨φ, ψ, h1, h2, hadd, hdot⟩ := h
  refine ⟨ψ, φ, h2, h1, fun v₁ v₂ => ?_, fun v₁ v₂ => ?_⟩
  · have := congrArg ψ (by rw [hadd, h2, h2] : φ (addInt (ψ v₁) (ψ v₂)) = addInt v₁ v₂)
    rw [h1] at this; exact this.symm
  · have := hdot (ψ v₁) (ψ v₂)
    rw [h2, h2] at this; exact this.symm

theorem LatticeEquiv.trans {n m k : Nat} {L₁ : IntLattice n} {L₂ : IntLattice m} {L₃ : IntLattice k}
    (h12 : LatticeEquiv L₁ L₂) (h23 : LatticeEquiv L₂ L₃) : LatticeEquiv L₁ L₃ := by
  obtain ⟨φ₁, ψ₁, hl1, hr1, ha1, hd1⟩ := h12
  obtain ⟨φ₂, ψ₂, hl2, hr2, ha2, hd2⟩ := h23
  refine ⟨fun u => φ₂ (φ₁ u), fun w => ψ₁ (ψ₂ w),
    fun u => by dsimp only; rw [hl2, hl1], fun w => by dsimp only; rw [hr1, hr2],
    fun u₁ u₂ => by dsimp only; rw [ha1, ha2],
    fun u₁ u₂ => by dsimp only; rw [hd2, hd1]⟩

/-! ### Discrete Integral Subgroups → `IntLattice r` -/

/-- Any additive subgroup `S ⊆ RatVec m` that is discrete (`∃ d > 0, d • S ⊆ Z^m`) and integral
for a positive definite `B : SymBilin m` is isometric to an `IntLattice r` (`r ≤ m`). -/
theorem latticeOfDiscreteSubgroup {m : Nat} (B : SymBilin m) (S : RatVec m → Prop)
    (h0 : S (zeroRat m))
    (hadd : ∀ {x y}, S x → S y → S (addRat x y))
    (hneg : ∀ {x}, S x → S (negRat x))
    (hdisc : ∃ d : Nat, 0 < d ∧ ∀ x, S x → ∃ v : IntVec m, smulRat (d : Rat) x = ofInt v)
    (hint : ∀ {x y}, S x → S y → ∃ k : Int, B.dot x y = (k : Rat)) :
    ∃ (r : Nat) (L' : IntLattice r) (emb : IntVec r → RatVec m),
      r ≤ m ∧
      (∀ u, S (emb u)) ∧
      (∀ x, S x ↔ ∃ u : IntVec r, emb u = x) ∧
      (∀ u₁ u₂, emb (addInt u₁ u₂) = addRat (emb u₁) (emb u₂)) ∧
      (∀ u₁ u₂, B.dot (emb u₁) (emb u₂) = (L'.dotI u₁ u₂ : Rat)) ∧
      (∀ u₁ u₂, emb u₁ = emb u₂ → u₁ = u₂) := by
  obtain ⟨d, hdpos, hdspec⟩ := hdisc
  have hdnz : (d : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
  let SZ : IntVec m → Prop := fun v => S (smulRat (d : Rat)⁻¹ (ofInt v))
  have hSZ : IsIntSubgroup SZ := by
    refine ⟨?_, ?_, ?_⟩
    · unfold SZ; rw [ofInt_zero]
      have : smulRat (d : Rat)⁻¹ (zeroRat m) = zeroRat m := by funext i; simp [smulRat, zeroRat]
      rw [this]; exact h0
    · intro u v hu hv; unfold SZ at *
      have : smulRat (d : Rat)⁻¹ (ofInt (addInt u v)) =
          addRat (smulRat (d : Rat)⁻¹ (ofInt u)) (smulRat (d : Rat)⁻¹ (ofInt v)) := by
        funext i; simp only [smulRat, ofInt, addInt, addRat, Rat.intCast_add]; grind
      rw [this]; exact hadd hu hv
    · intro u hu; unfold SZ at *
      have : smulRat (d : Rat)⁻¹ (ofInt (negInt u)) = negRat (smulRat (d : Rat)⁻¹ (ofInt u)) := by
        funext i; simp only [smulRat, ofInt, negInt, negRat, Rat.intCast_neg]; grind
      rw [this]; exact hneg hu
  obtain ⟨r, b, hrle, hbmem, hbspan, hbinj⟩ := exists_int_basis m SZ hSZ
  let bQ : Fin r → RatVec m := fun k => smulRat (d : Rat)⁻¹ (ofInt (b k))
  let G : Fin r → Fin r → Int := fun i j => Classical.choose (hint (hbmem i) (hbmem j))
  have hG : ∀ i j, B.dot (bQ i) (bQ j) = (G i j : Rat) := fun i j => Classical.choose_spec (hint (hbmem i) (hbmem j))
  let emb : IntVec r → RatVec m := fun u => smulRat (d : Rat)⁻¹ (ofInt (linCombInt u b))
  have hemb_sum : ∀ u : IntVec r, emb u = fun k => sumFinRat fun i => (u i : Rat) * bQ i k := by
    intro u; funext k
    simp only [emb, smulRat, ofInt, linCombInt, sumFinInt_cast_rat, bQ]
    rw [← sumFinRat_mul_left]
    apply sumFinRat_congr; intro i
    rw [Rat.intCast_mul]; grind
  have hemb_dot : ∀ u₁ u₂ : IntVec r, B.dot (emb u₁) (emb u₂) = (dotIntGram G u₁ u₂ : Rat) := by
    intro u₁ u₂
    rw [hemb_sum u₁, hemb_sum u₂]
    change B.dot (fun k => sumFinRat fun i => smulRat (u₁ i : Rat) (bQ i) k)
                 (fun k => sumFinRat fun j => smulRat (u₂ j : Rat) (bQ j) k) = _
    rw [B.dot_fin_sum_left (f := fun i => smulRat (u₁ i : Rat) (bQ i))]
    unfold dotIntGram
    rw [sumFinInt_cast_rat]
    apply sumFinRat_congr; intro i
    rw [B.dot_fin_sum_right (f := fun j => smulRat (u₂ j : Rat) (bQ j))]
    rw [sumFinInt_cast_rat]
    apply sumFinRat_congr; intro j
    rw [B.dot_smul_left, B.dot_smul_right, hG i j, Rat.intCast_mul, Rat.intCast_mul]; grind
  have hemb_inj : ∀ u₁ u₂, emb u₁ = emb u₂ → u₁ = u₂ := by
    intro u₁ u₂ heq
    apply hbinj
    apply ofInt_inj
    funext i
    have hi := congrFun heq i
    simp only [emb, smulRat] at hi
    have hmul := congrArg ((d : Rat) * ·) hi
    rw [← Rat.mul_assoc, ← Rat.mul_assoc, Rat.mul_inv_cancel _ hdnz, Rat.one_mul, Rat.one_mul] at hmul
    exact hmul
  let L' : IntLattice r := {
    gram := G
    symm := fun i j => Rat.intCast_inj.mp (by rw [← hG i j, ← hG j i, B.dot_comm])
    posDef := fun u hu => by
      have hne : emb u ≠ zeroRat m := by
        intro h0'
        have hz : emb (zeroInt r) = zeroRat m := by
          rw [hemb_sum]; funext k; exact sumFinRat_zero _ (fun _ => by simp [zeroInt])
        exact hu (hemb_inj u (zeroInt r) (h0'.trans hz.symm))
      have hpos := B.posDef (emb u) hne
      change 0 < B.dot (emb u) (emb u) at hpos
      rw [hemb_dot] at hpos
      have : ((0 : Int) : Rat) < (normIntGram G u : Rat) := hpos
      exact Rat.intCast_lt_intCast.mp this
  }
  refine ⟨r, L', emb, hrle, ?_, ?_, ?_, hemb_dot, hemb_inj⟩
  · intro u
    exact (hbspan (linCombInt u b)).mpr ⟨u, rfl⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨v, hv⟩ := hdspec x hx
      have hx_eq : x = smulRat (d : Rat)⁻¹ (ofInt v) := by
        funext i
        have hi := congrFun hv i
        simp only [smulRat] at hi ⊢
        have := congrArg ((d : Rat)⁻¹ * ·) hi
        rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hdnz, Rat.one_mul] at this
        exact this
      have hvSZ : SZ v := by unfold SZ; rw [← hx_eq]; exact hx
      obtain ⟨u, hu⟩ := (hbspan v).mp hvSZ
      exact ⟨u, by unfold emb; rw [← hu, ← hx_eq]⟩
    · rintro ⟨u, rfl⟩
      exact (hbspan (linCombInt u b)).mpr ⟨u, rfl⟩
  · intro u₁ u₂
    rw [hemb_sum, hemb_sum, hemb_sum]
    funext k; simp only [addRat, addInt, Rat.intCast_add]
    rw [← sumFinRat_add]
    apply sumFinRat_congr; intro i; grind

/-! ### Unit Vectors and Unit-Line Splitting `L ≅ Z^j ⊥ L_red` -/

def IsUnit (u : IntVec n) : Prop := L.normI u = 1

/-- Distinct unit lines are orthogonal. -/
theorem unit_orth {u v : IntVec n} (hu : L.IsUnit u) (hv : L.IsUnit v)
    (hne1 : u ≠ v) (hne2 : u ≠ negInt v) : L.dotI u v = 0 := by
  have hcs := L.cauchy_schwarz_int u v
  unfold IsUnit at hu hv
  rw [hu, hv] at hcs
  have hle : L.dotI u v = -1 ∨ L.dotI u v = 0 ∨ L.dotI u v = 1 := by
    have : L.dotI u v * L.dotI u v ≤ 1 := by omega
    by_cases h0 : L.dotI u v = 0
    · exact Or.inr (Or.inl h0)
    · by_cases h1 : L.dotI u v = 1
      · exact Or.inr (Or.inr h1)
      · by_cases hm : L.dotI u v = -1
        · exact Or.inl hm
        · exfalso
          have hge2 : 2 ≤ (L.dotI u v).natAbs := by omega
          have hsq : 4 ≤ (L.dotI u v).natAbs * (L.dotI u v).natAbs := Nat.mul_le_mul hge2 hge2
          have : ((L.dotI u v).natAbs : Int) * ((L.dotI u v).natAbs : Int) = L.dotI u v * L.dotI u v :=
            Int.natAbs_mul_self
          omega
  rcases hle with h | h | h
  · exfalso
    have hnorm : L.normI (addInt u v) = 0 := by rw [L.normI_add, hu, hv, h]; omega
    have h0 := (L.normI_eq_zero_iff _).mp hnorm
    apply hne2; funext i
    have := congrFun h0 i; simp [addInt, negInt, zeroInt] at this ⊢; omega
  · exact h
  · exfalso
    have hnorm : L.normI (subInt u v) = 0 := by rw [L.normI_sub, hu, hv, h]; omega
    have h0 := (L.normI_eq_zero_iff _).mp hnorm
    apply hne1; funext i
    have := congrFun h0 i; simp [subInt, zeroInt] at this ⊢; omega

/-- List of pairwise orthogonal unit-line representatives of `L`. -/
noncomputable def unitLinesList : List (IntVec n) :=
  -- Dedup `ballList 1` modulo `±`
  let units := (L.ballList 1).filter fun u => decide (L.IsUnit u)
  units.foldr (fun u acc => if acc.any (fun v => decide (u = v ∨ u = negInt v)) then acc else u :: acc) []

theorem unitLinesList_spec :
    (∀ u ∈ L.unitLinesList, L.IsUnit u) ∧
    (∀ (i j : Fin L.unitLinesList.length), i ≠ j →
      L.dotI (L.unitLinesList.get i) (L.unitLinesList.get j) = 0) ∧
    (∀ u : IntVec n, L.IsUnit u → ∃ v ∈ L.unitLinesList, u = v ∨ u = negInt v) := by
  let units := (L.ballList 1).filter fun u => decide (L.IsUnit u)
  let step : IntVec n → List (IntVec n) → List (IntVec n) :=
    fun u acc => if acc.any (fun v => decide (u = v ∨ u = negInt v)) then acc else u :: acc
  have hgo : ∀ l : List (IntVec n), (∀ u ∈ l, L.IsUnit u) →
      let res := l.foldr step []
      (∀ u ∈ res, L.IsUnit u) ∧
      (∀ (i j : Fin res.length), i ≠ j → L.dotI (res.get i) (res.get j) = 0) ∧
      (∀ u ∈ l, ∃ v ∈ res, u = v ∨ u = negInt v) := by
    intro l; induction l with
    | nil =>
      intro _; exact ⟨(fun _ h => by cases h), (fun i => Fin.elim0 i), (fun _ h => by cases h)⟩
    | cons a l ih =>
      intro hl
      have ha : L.IsUnit a := hl a (by simp)
      obtain ⟨h1, h2, h3⟩ := ih (fun u hu => hl u (by simp [hu]))
      dsimp only [List.foldr_cons, step]
      by_cases hany : (l.foldr step []).any (fun v => decide (a = v ∨ a = negInt v)) = true
      · rw [if_pos hany]
        refine ⟨h1, h2, fun u hu => ?_⟩
        rcases List.mem_cons.mp hu with rfl | hu'
        · obtain ⟨v, hv, heq⟩ := List.any_eq_true.mp hany
          exact ⟨v, hv, of_decide_eq_true heq⟩
        · exact h3 u hu'
      · rw [if_neg hany]
        have hno : ∀ v ∈ l.foldr step [], a ≠ v ∧ a ≠ negInt v := by
          intro v hv
          have hf : decide (a = v ∨ a = negInt v) = false := by
            cases hd : decide (a = v ∨ a = negInt v)
            · rfl
            · exfalso; exact hany (List.any_eq_true.mpr ⟨v, hv, hd⟩)
          have hnot := of_decide_eq_false hf
          exact ⟨fun h => hnot (Or.inl h), fun h => hnot (Or.inr h)⟩
        refine ⟨fun u hu => ?_, fun i j => ?_, fun u hu => ?_⟩
        · rcases List.mem_cons.mp hu with rfl | hu'
          · exact ha
          · exact h1 u hu'
        · refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
          · intro hij; exact (hij rfl).elim
          · intro _
            have hv := List.get_mem (l.foldr step []) j'
            exact L.unit_orth ha (h1 _ hv) (hno _ hv).1 (hno _ hv).2
          · intro _
            rw [L.dotI_comm]
            have hv := List.get_mem (l.foldr step []) i'
            exact L.unit_orth ha (h1 _ hv) (hno _ hv).1 (hno _ hv).2
          · intro hij; exact h2 i' j' (fun h => hij (congrArg Fin.succ h))
        · rcases List.mem_cons.mp hu with rfl | hu'
          · exact ⟨u, List.mem_cons_self, Or.inl rfl⟩
          · obtain ⟨v, hv, hveq⟩ := h3 u hu'
            exact ⟨v, List.mem_cons_of_mem a hv, hveq⟩
  obtain ⟨h1, h2, h3⟩ := hgo units (fun u hu => by
    simp only [units, List.mem_filter, decide_eq_true_eq] at hu; exact hu.2)
  refine ⟨h1, h2, fun u hu => h3 u ?_⟩
  simp only [units, List.mem_filter, decide_eq_true_eq, L.mem_ballList]
  exact ⟨by unfold IsUnit at hu; omega, hu⟩

/-- The reduced sublattice `L_red = {v ∈ L : ∀ u, IsUnit u → u · v = 0}` as a subgroup of `IntVec n`. -/
def redSubgroup (v : IntVec n) : Prop :=
  ∀ u : IntVec n, L.IsUnit u → L.dotI u v = 0

theorem redSubgroup_isIntSubgroup : IsIntSubgroup L.redSubgroup := by
  refine ⟨fun u _ => L.dotI_zero_right u, fun hu hv w hw => ?_, fun hu w hw => ?_⟩
  · rw [L.dotI_add_right, hu w hw, hv w hw]; rfl
  · rw [L.dotI_neg_right, hu w hw]; omega

/-- Rank of the reduced lattice `L_red`. -/
noncomputable def reducedRank : Nat :=
  Classical.choose (exists_int_basis n L.redSubgroup L.redSubgroup_isIntSubgroup)

/-- Basis of `L_red` inside `L`. -/
noncomputable def reducedBasis : Fin L.reducedRank → IntVec n :=
  Classical.choose (Classical.choose_spec (exists_int_basis n L.redSubgroup L.redSubgroup_isIntSubgroup))

theorem reducedBasis_spec :
    L.reducedRank ≤ n ∧
    (∀ k, L.redSubgroup (L.reducedBasis k)) ∧
    (∀ v, L.redSubgroup v ↔ ∃ c : IntVec L.reducedRank, v = linCombInt c L.reducedBasis) ∧
    (∀ c₁ c₂ : IntVec L.reducedRank, linCombInt c₁ L.reducedBasis = linCombInt c₂ L.reducedBasis → c₁ = c₂) :=
  Classical.choose_spec (Classical.choose_spec (exists_int_basis n L.redSubgroup L.redSubgroup_isIntSubgroup))

/-- The reduced lattice `L_red : IntLattice (L.reducedRank)`. -/
noncomputable def reducedLattice : IntLattice L.reducedRank where
  gram := fun i j => L.dotI (L.reducedBasis i) (L.reducedBasis j)
  symm := fun i j => L.dotI_comm _ _
  posDef := fun c hc => by
    have hdot : normIntGram (fun i j => L.dotI (L.reducedBasis i) (L.reducedBasis j)) c =
        L.normI (linCombInt c L.reducedBasis) := by
      unfold normIntGram dotIntGram
      change _ = L.dotI (linCombInt c L.reducedBasis) (linCombInt c L.reducedBasis)
      rw [L.dotI_linComb_left]
      apply sumFinInt_congr; intro i
      rw [L.dotI_linComb_right, ← sumFinInt_mul_left]
      apply sumFinInt_congr; intro j
      dsimp only
      have hcomm : L.dotI (L.reducedBasis i) (L.reducedBasis j) * c i * c j =
          c i * (c j * L.dotI (L.reducedBasis i) (L.reducedBasis j)) := by
        rw [Int.mul_comm (L.dotI _ _) (c i), Int.mul_assoc, Int.mul_comm (L.dotI _ _) (c j)]
      exact hcomm
    rw [hdot]
    apply L.posDef
    intro h0
    have hz : linCombInt (zeroInt L.reducedRank) L.reducedBasis = zeroInt n := by
      funext i; exact sumFinInt_zero _ (fun _ => by simp [zeroInt])
    exact hc (L.reducedBasis_spec.2.2.2 c (zeroInt L.reducedRank) (h0.trans hz.symm))

/-- `L_red` has no unit vectors. -/
theorem reducedLattice_no_units (c : IntVec L.reducedRank) : ¬L.reducedLattice.IsUnit c := by
  intro hu
  have hnorm : L.normI (linCombInt c L.reducedBasis) = 1 := by
    have hdot : L.reducedLattice.normI c = L.normI (linCombInt c L.reducedBasis) := by
      unfold normI dotIntGram reducedLattice
      change _ = L.dotI (linCombInt c L.reducedBasis) (linCombInt c L.reducedBasis)
      rw [L.dotI_linComb_left]
      apply sumFinInt_congr; intro i
      rw [L.dotI_linComb_right, ← sumFinInt_mul_left]
      apply sumFinInt_congr; intro j
      dsimp only
      rw [Int.mul_comm (L.dotI _ _) (c i), Int.mul_assoc, Int.mul_comm (L.dotI _ _) (c j)]
    unfold IsUnit at hu; omega
  have hmem : L.redSubgroup (linCombInt c L.reducedBasis) :=
    (L.reducedBasis_spec.2.2.1 _).mpr ⟨c, rfl⟩
  have h0 := hmem (linCombInt c L.reducedBasis) hnorm
  change L.dotI (linCombInt c L.reducedBasis) (linCombInt c L.reducedBasis) = 1 at hnorm
  omega

/-- Unit-line orthogonal splitting `L ≅ Z^j ⊥ L_red`. -/
theorem unit_splitting_explicit :
    L.unitLinesList.length + L.reducedRank = n ∧
    LatticeEquiv L (orthSum (stdLattice L.unitLinesList.length) L.reducedLattice) := by
  let j := L.unitLinesList.length
  let us : Fin j → IntVec n := fun i => L.unitLinesList.get i
  have hus_unit : ∀ i, L.IsUnit (us i) := fun i => L.unitLinesList_spec.1 _ (List.get_mem _ i)
  have hus_orth : ∀ i k, i ≠ k → L.dotI (us i) (us k) = 0 := L.unitLinesList_spec.2.1
  -- Forward map `v ↦ ( (v · u_i)_i , coords_red (v - ∑ (v · u_i) u_i) )`
  let projUnit (v : IntVec n) : IntVec n := linCombInt (fun i => L.dotI (us i) v) us
  have hproj_red : ∀ v : IntVec n, L.redSubgroup (subInt v (projUnit v)) := by
    intro v w hw
    obtain ⟨u, hu_mem, hu_eq⟩ := L.unitLinesList_spec.2.2 w hw
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hu_mem
    have hdot_uk : L.dotI (us k) (subInt v (projUnit v)) = 0 := by
      rw [L.dotI_sub_right]
      have hp : L.dotI (us k) (projUnit v) = L.dotI (us k) v := by
        unfold projUnit
        rw [L.dotI_linComb_right]
        rw [sumFinInt_congr (g := fun i : Fin j => if i = k then L.dotI (us i) v else 0) (fun i => by
          by_cases hik : i = k
          · subst hik
            have h1 : L.dotI (us i) (us i) = 1 := hus_unit i
            rw [h1]; simp
          · rw [hus_orth k i (fun h => hik h.symm)]; simp [hik])]
        rw [sumFinInt_single]
      rw [hp]; omega
    rcases hu_eq with rfl | rfl
    · exact hdot_uk
    · rw [L.dotI_neg_left, hdot_uk]; omega
  let getRed (v : IntVec n) : IntVec L.reducedRank :=
    Classical.choose ((L.reducedBasis_spec.2.2.1 _).mp (hproj_red v))
  have hgetRed : ∀ v, subInt v (projUnit v) = linCombInt (getRed v) L.reducedBasis :=
    fun v => Classical.choose_spec ((L.reducedBasis_spec.2.2.1 _).mp (hproj_red v))
  let φ : IntVec n → IntVec (j + L.reducedRank) := fun v idx =>
    if h : idx.val < j then L.dotI (us ⟨idx.val, h⟩) v
    else getRed v ⟨idx.val - j, by omega⟩
  let ψ : IntVec (j + L.reducedRank) → IntVec n := fun w =>
    addInt (linCombInt (fun i : Fin j => w ⟨i.val, by omega⟩) us)
           (linCombInt (fun i : Fin L.reducedRank => w ⟨j + i.val, by omega⟩) L.reducedBasis)
  have hleft : ∀ v, ψ (φ v) = v := by
    intro v
    have h1 : (fun i : Fin j => φ v ⟨i.val, by omega⟩) = (fun i : Fin j => L.dotI (us i) v) := by
      funext i; simp [φ, i.isLt]
    have h2 : (fun i : Fin L.reducedRank => φ v ⟨j + i.val, by omega⟩) = getRed v := by
      funext i
      have hnot : ¬(j + i.val < j) := by omega
      simp only [φ, hnot, dite_false]
      congr 1; exact Fin.ext (by simp)
    simp only [ψ, h1, h2, ← hgetRed v]
    funext t; simp [addInt, subInt, projUnit]; omega
  have hright : ∀ w, φ (ψ w) = w := by
    intro w
    let a : IntVec j := fun i => w ⟨i.val, by omega⟩
    let b : IntVec L.reducedRank := fun i => w ⟨j + i.val, by omega⟩
    have hdot_us : ∀ i : Fin j, L.dotI (us i) (ψ w) = a i := by
      intro i
      simp only [ψ]
      rw [L.dotI_add_right]
      have hred0 : L.dotI (us i) (linCombInt b L.reducedBasis) = 0 :=
        ((L.reducedBasis_spec.2.2.1 _).mpr ⟨b, rfl⟩) (us i) (hus_unit i)
      rw [hred0, Int.add_zero, L.dotI_linComb_right]
      rw [sumFinInt_congr (g := fun k : Fin j => if k = i then a k else 0) (fun k => by
        by_cases hki : k = i
        · subst hki; have h1 : L.dotI (us k) (us k) = 1 := hus_unit k; rw [h1]; simp; rfl
        · rw [hus_orth i k (fun h => hki h.symm)]; simp [hki])]
      rw [sumFinInt_single]
    have hred_eq : getRed (ψ w) = b := by
      apply L.reducedBasis_spec.2.2.2
      rw [← hgetRed (ψ w)]
      have hp : projUnit (ψ w) = linCombInt a us := by
        unfold projUnit; congr 1; funext i; exact hdot_us i
      rw [hp]; simp only [ψ]
      funext t; dsimp only [a, b, addInt, subInt]; omega
    funext idx
    by_cases h : idx.val < j
    · simp only [φ, h, dite_true, hdot_us ⟨idx.val, h⟩, a]
    · simp only [φ, h, dite_false, hred_eq, b]
      congr 1; exact Fin.ext (by simp; omega)
  have hadd : ∀ v₁ v₂, φ (addInt v₁ v₂) = addInt (φ v₁) (φ v₂) := by
    intro v₁ v₂
    have hred_add : getRed (addInt v₁ v₂) = addInt (getRed v₁) (getRed v₂) := by
      apply L.reducedBasis_spec.2.2.2
      rw [← hgetRed (addInt v₁ v₂)]
      have hcomb_add : linCombInt (addInt (getRed v₁) (getRed v₂)) L.reducedBasis =
          addInt (linCombInt (getRed v₁) L.reducedBasis) (linCombInt (getRed v₂) L.reducedBasis) := by
        funext t; unfold linCombInt addInt; rw [← sumFinInt_add]
        apply sumFinInt_congr; intro k; exact Int.add_mul _ _ _
      rw [hcomb_add, ← hgetRed v₁, ← hgetRed v₂]
      have hproj_add : projUnit (addInt v₁ v₂) = addInt (projUnit v₁) (projUnit v₂) := by
        funext t; unfold projUnit linCombInt
        change sumFinInt (fun k => L.dotI (us k) (addInt v₁ v₂) * us k t) =
          sumFinInt (fun k => L.dotI (us k) v₁ * us k t) + sumFinInt (fun k => L.dotI (us k) v₂ * us k t)
        rw [← sumFinInt_add]
        apply sumFinInt_congr; intro k; rw [L.dotI_add_right, Int.add_mul]
      rw [hproj_add]
      funext t; simp [addInt, subInt]; omega
    funext idx
    by_cases h : idx.val < j
    · simp only [φ, h, dite_true, addInt, L.dotI_add_right]
    · simp only [φ, h, dite_false, addInt, hred_add]
  have hdot_eq : ∀ u₁ u₂, (orthSum (stdLattice j) L.reducedLattice).dotI (φ u₁) (φ u₂) = L.dotI u₁ u₂ := by
    intro u₁ u₂
    -- Compute LHS:
    have hlhs : (orthSum (stdLattice j) L.reducedLattice).dotI (φ u₁) (φ u₂) =
        sumFinInt (fun i : Fin j => L.dotI (us i) u₁ * L.dotI (us i) u₂) +
        L.dotI (linCombInt (getRed u₁) L.reducedBasis) (linCombInt (getRed u₂) L.reducedBasis) := by
      unfold dotI dotIntGram orthSum
      rw [sumFinInt_split]
      congr 1
      · apply sumFinInt_congr; intro i
        rw [sumFinInt_split]
        have hp2 : sumFinInt (fun k : Fin L.reducedRank =>
            (if hi : (⟨i.val, by omega⟩ : Fin (j + L.reducedRank)).val < j then
              if hk : (⟨j + k.val, by omega⟩ : Fin (j + L.reducedRank)).val < j then
                (stdLattice j).gram ⟨(⟨i.val, by omega⟩ : Fin (j + L.reducedRank)).val, hi⟩
                                    ⟨(⟨j + k.val, by omega⟩ : Fin (j + L.reducedRank)).val, hk⟩
              else 0
            else
              if hk : (⟨j + k.val, by omega⟩ : Fin (j + L.reducedRank)).val < j then 0
              else L.reducedLattice.gram ⟨(⟨i.val, by omega⟩ : Fin (j + L.reducedRank)).val - j, by omega⟩
                                         ⟨(⟨j + k.val, by omega⟩ : Fin (j + L.reducedRank)).val - j, by omega⟩) *
            φ u₁ ⟨i.val, by omega⟩ * φ u₂ ⟨j + k.val, by omega⟩) = 0 :=
          sumFinInt_zero _ (fun k => by
            have hnot : ¬(j + k.val < j) := by omega
            simp only [i.isLt, hnot, dite_true, dite_false, Int.zero_mul])
        rw [hp2, Int.add_zero]
        rw [sumFinInt_congr (g := fun k : Fin j => if k = i then L.dotI (us k) u₁ * L.dotI (us k) u₂ else 0) (fun k => by
          simp only [i.isLt, k.isLt, dite_true, stdLattice, φ]
          by_cases hki : k = i
          · subst hki; simp
          · have h' : i ≠ k := fun h => hki h.symm
            simp [hki, h'])]
        rw [sumFinInt_single]; rfl
      · -- Second summand = `dotI (linCombInt (getRed u₁) reducedBasis) (linCombInt (getRed u₂) reducedBasis)`
        have hpart : sumFinInt (fun i : Fin L.reducedRank =>
            sumFinInt (fun k : Fin (j + L.reducedRank) =>
              (if hi : (⟨j + i.val, by omega⟩ : Fin (j + L.reducedRank)).val < j then
                if hk : k.val < j then (stdLattice j).gram ⟨(⟨j + i.val, by omega⟩ : Fin (j + L.reducedRank)).val, hi⟩ ⟨k.val, hk⟩ else 0
              else
                if hk : k.val < j then 0
                else L.reducedLattice.gram ⟨(⟨j + i.val, by omega⟩ : Fin (j + L.reducedRank)).val - j, by omega⟩ ⟨k.val - j, by omega⟩) *
              φ u₁ ⟨j + i.val, by omega⟩ * φ u₂ k)) =
            sumFinInt (fun i : Fin L.reducedRank =>
              sumFinInt (fun k : Fin L.reducedRank =>
                L.dotI (L.reducedBasis i) (L.reducedBasis k) * getRed u₁ i * getRed u₂ k)) := by
          apply sumFinInt_congr; intro i
          rw [sumFinInt_split]
          have hnoti : ¬(j + i.val < j) := by omega
          have hp1 : sumFinInt (fun k : Fin j =>
              (if hi : (⟨j + i.val, by omega⟩ : Fin (j + L.reducedRank)).val < j then
                if hk : (⟨k.val, by omega⟩ : Fin (j + L.reducedRank)).val < j then
                  (stdLattice j).gram ⟨(⟨j + i.val, by omega⟩ : Fin (j + L.reducedRank)).val, hi⟩
                                      ⟨(⟨k.val, by omega⟩ : Fin (j + L.reducedRank)).val, hk⟩
                else 0
              else
                if hk : (⟨k.val, by omega⟩ : Fin (j + L.reducedRank)).val < j then 0
                else L.reducedLattice.gram ⟨(⟨j + i.val, by omega⟩ : Fin (j + L.reducedRank)).val - j, by omega⟩
                                           ⟨(⟨k.val, by omega⟩ : Fin (j + L.reducedRank)).val - j, by omega⟩) *
              φ u₁ ⟨j + i.val, by omega⟩ * φ u₂ ⟨k.val, by omega⟩) = 0 :=
            sumFinInt_zero _ (fun k => by simp [hnoti, k.isLt])
          rw [hp1, Int.zero_add]
          apply sumFinInt_congr; intro k
          have hnotk : ¬(j + k.val < j) := by omega
          simp only [hnoti, hnotk, dite_false, reducedLattice, φ]
          have hi' : (⟨j + i.val - j, by omega⟩ : Fin L.reducedRank) = i := Fin.ext (by simp)
          have hk' : (⟨j + k.val - j, by omega⟩ : Fin L.reducedRank) = k := Fin.ext (by simp)
          rw [hi', hk']
        rw [hpart]
        change _ = L.dotI (linCombInt (getRed u₁) L.reducedBasis) (linCombInt (getRed u₂) L.reducedBasis)
        rw [L.dotI_linComb_left]
        apply sumFinInt_congr; intro i
        rw [L.dotI_linComb_right, ← sumFinInt_mul_left]
        apply sumFinInt_congr; intro k
        rw [Int.mul_comm (L.dotI _ _) (getRed u₁ i), Int.mul_assoc, Int.mul_comm (L.dotI _ _) (getRed u₂ k)]
    -- Compute RHS `L.dotI u₁ u₂` using `u₁ = projUnit u₁ + red₁` and `u₂ = projUnit u₂ + red₂`
    have hu1 : u₁ = addInt (projUnit u₁) (linCombInt (getRed u₁) L.reducedBasis) := by
      rw [← hgetRed u₁]; funext t; simp [addInt, subInt]; omega
    have hu2 : u₂ = addInt (projUnit u₂) (linCombInt (getRed u₂) L.reducedBasis) := by
      rw [← hgetRed u₂]; funext t; simp [addInt, subInt]; omega
    rw [hlhs]
    conv => rhs; rw [hu1, hu2]
    rw [L.dotI_add_left, L.dotI_add_right, L.dotI_add_right]
    have horth12 : L.dotI (projUnit u₁) (linCombInt (getRed u₂) L.reducedBasis) = 0 := by
      unfold projUnit
      rw [L.dotI_linComb_left]
      apply sumFinInt_zero; intro i
      rw [((L.reducedBasis_spec.2.2.1 _).mpr ⟨getRed u₂, rfl⟩) (us i) (hus_unit i)]; simp
    have horth21 : L.dotI (linCombInt (getRed u₁) L.reducedBasis) (projUnit u₂) = 0 := by
      rw [L.dotI_comm]
      unfold projUnit
      rw [L.dotI_linComb_left]
      apply sumFinInt_zero; intro i
      rw [((L.reducedBasis_spec.2.2.1 _).mpr ⟨getRed u₁, rfl⟩) (us i) (hus_unit i)]; simp
    have hproj_dot : L.dotI (projUnit u₁) (projUnit u₂) =
        sumFinInt (fun i : Fin j => L.dotI (us i) u₁ * L.dotI (us i) u₂) := by
      unfold projUnit
      rw [L.dotI_linComb_left]
      apply sumFinInt_congr; intro i
      rw [L.dotI_linComb_right, ← sumFinInt_mul_left]
      rw [sumFinInt_congr (g := fun k : Fin j => if k = i then L.dotI (us i) u₁ * L.dotI (us k) u₂ else 0) (fun k => by
        by_cases hki : k = i
        · subst hki; have h1 : L.dotI (us k) (us k) = 1 := hus_unit k; rw [h1]; simp
        · rw [hus_orth i k (fun h => hki h.symm)]; simp [hki])]
      rw [sumFinInt_single]
    rw [horth12, horth21, hproj_dot]; omega
  -- Finally prove `j + L.reducedRank = n` from the `Z`-linear bijection `φ, ψ`.
  have hrank : j + L.reducedRank = n := by
    let b : Fin (j + L.reducedRank) → IntVec n := fun k => ψ (unitInt k)
    have hψ_lin : ∀ w : IntVec (j + L.reducedRank), ψ w = linCombInt w b := by
      -- Prove `ψ` is additive first (using `φ` is additive + inverse)
      have hψ_add : ∀ w₁ w₂, ψ (addInt w₁ w₂) = addInt (ψ w₁) (ψ w₂) := by
        intro w₁ w₂
        have := congrArg ψ (by rw [hadd, hright, hright] : φ (addInt (ψ w₁) (ψ w₂)) = addInt w₁ w₂)
        rw [hleft] at this; exact this.symm
      have hψ_smul : ∀ (c : Int) (w : IntVec (j + L.reducedRank)), ψ (smulInt c w) = smulInt c (ψ w) := by
        intro c w
        have hnat : ∀ k : Nat, ψ (smulInt (k : Int) w) = smulInt (k : Int) (ψ w) := by
          intro k; induction k with
          | zero =>
            have hz : ψ (zeroInt (j + L.reducedRank)) = zeroInt n := by
              have h0 := hψ_add (zeroInt _) (zeroInt _)
              have hzz : addInt (zeroInt (j + L.reducedRank)) (zeroInt _) = zeroInt _ := by
                funext i; simp [addInt, zeroInt]
              rw [hzz] at h0
              funext i; have := congrFun h0 i; simp [addInt, zeroInt] at this ⊢; omega
            have h1 : smulInt ((0 : Nat) : Int) w = zeroInt _ := by funext i; simp [smulInt, zeroInt]
            have h2 : smulInt ((0 : Nat) : Int) (ψ w) = zeroInt n := by funext i; simp [smulInt, zeroInt]
            rw [h1, h2, hz]
          | succ k ih =>
            have h1 : smulInt (((k + 1 : Nat) : Int)) w = addInt (smulInt (k : Int) w) w := by
              funext i; simp only [smulInt, addInt]
              have : ((k + 1 : Nat) : Int) = (k : Int) + 1 := rfl
              rw [this, Int.add_mul, Int.one_mul]
            have h2 : smulInt (((k + 1 : Nat) : Int)) (ψ w) = addInt (smulInt (k : Int) (ψ w)) (ψ w) := by
              funext i; simp only [smulInt, addInt]
              have : ((k + 1 : Nat) : Int) = (k : Int) + 1 := rfl
              rw [this, Int.add_mul, Int.one_mul]
            rw [h1, h2, hψ_add, ih]
        by_cases hc : 0 ≤ c
        · have : c = (c.toNat : Int) := by omega
          rw [this]; exact hnat c.toNat
        · have hneg : ∀ x, ψ (negInt x) = negInt (ψ x) := fun x => by
            have h0 := hψ_add x (negInt x)
            have hx : addInt x (negInt x) = zeroInt _ := by funext i; simp [addInt, negInt, zeroInt]; omega
            have hz : ψ (zeroInt _) = zeroInt n := by
              have := hnat 0
              have h1 : smulInt ((0 : Nat) : Int) w = zeroInt _ := by funext i; simp [smulInt, zeroInt]
              have h2 : smulInt ((0 : Nat) : Int) (ψ w) = zeroInt n := by funext i; simp [smulInt, zeroInt]
              rw [h1, h2] at this; exact this
            rw [hx, hz] at h0
            funext i; have := congrFun h0 i; simp [addInt, negInt, zeroInt] at this ⊢; omega
          have h1 : smulInt c w = negInt (smulInt ((-c).toNat : Int) w) := by
            funext i; simp only [smulInt, negInt]
            have : ((-c).toNat : Int) = -c := by omega
            rw [this, Int.neg_mul, Int.neg_neg]
          have h2 : smulInt c (ψ w) = negInt (smulInt ((-c).toNat : Int) (ψ w)) := by
            funext i; simp only [smulInt, negInt]
            have : ((-c).toNat : Int) = -c := by omega
            rw [this, Int.neg_mul, Int.neg_neg]
          rw [h1, h2, hneg, hnat]
      intro w
      have hw : w = fun idx => sumFinInt fun k => w k * unitInt k idx := by
        funext idx
        rw [sumFinInt_congr (g := fun k => if k = idx then w k else 0) (fun k => by
          unfold unitInt
          by_cases h : k = idx
          · subst h; simp
          · have h' : idx ≠ k := fun heq => h heq.symm
            simp [h, h'])]
        exact (sumFinInt_single idx w).symm
      have go : ∀ l : List (Fin (j + L.reducedRank)),
          ψ (fun idx => sumListInt (l.map fun k => w k * unitInt k idx)) =
          fun t => sumListInt (l.map fun k => w k * b k t) := by
        intro l; induction l with
        | nil =>
          have h0 := hψ_smul 0 w
          have h1 : smulInt 0 w = zeroInt _ := by funext i; simp [smulInt, zeroInt]
          have h2 : smulInt 0 (ψ w) = zeroInt n := by funext i; simp [smulInt, zeroInt]
          rw [h1, h2] at h0; exact h0
        | cons a l ih =>
          simp only [List.map_cons, sumListInt_cons]
          have heq : (fun idx => w a * unitInt a idx + sumListInt (l.map fun k => w k * unitInt k idx)) =
              addInt (smulInt (w a) (unitInt a)) (fun idx => sumListInt (l.map fun k => w k * unitInt k idx)) := rfl
          rw [heq, hψ_add, hψ_smul, ih]; rfl
      conv => lhs; rw [hw]
      exact go (List.finRange _)
    have hle : j + L.reducedRank ≤ n := by
      apply Classical.byContradiction; intro hgt
      let vs : Fin (n + 1) → RatVec n := fun k => ofInt (b ⟨k.val, by omega⟩)
      obtain ⟨c, hcne, hc0⟩ := linear_dep_succ n vs
      obtain ⟨den, cZ, hdenpos, hcden⟩ := clear_denoms c
      have hcZ_ne : cZ ≠ zeroInt (n + 1) := by
        intro h0; rw [h0, ofInt_zero] at hcden
        apply hcne; funext k
        have hk := congrFun hcden k; simp [smulRat, zeroRat] at hk
        have hdnz : (den : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
        have := congrArg ((den : Rat)⁻¹ * ·) hk
        rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hdnz, Rat.one_mul, Rat.mul_zero] at this
        exact this
      let w : IntVec (j + L.reducedRank) := fun k => if h : k.val < n + 1 then cZ ⟨k.val, h⟩ else 0
      have hψw : ψ w = zeroInt n := by
        rw [hψ_lin w]
        funext i
        apply Rat.intCast_inj.mp
        simp only [linCombInt, sumFinInt_cast_rat, Rat.intCast_mul, zeroInt]
        have htr := sumFinRat_truncate (A := n + 1) (B := j + L.reducedRank) (by omega)
          (fun k => (w k : Rat) * (b k i : Rat))
          (fun k hk => by
            have hnot : ¬(k.val < n + 1) := by omega
            have hw0 : w k = 0 := by simp [w, hnot]
            rw [hw0]; simp)
        rw [htr]
        have hi0 := congrFun hc0 i
        simp only [linCombRat, vs, ofInt, zeroRat] at hi0
        have hmul := congrArg ((den : Rat) * ·) hi0
        rw [← sumFinRat_mul_left] at hmul
        have hcongr : sumFinRat (fun k : Fin (n + 1) => (den : Rat) * (c k * (b ⟨k.val, by omega⟩ i : Rat))) =
            sumFinRat (fun k : Fin (n + 1) => (w ⟨k.val, by omega⟩ : Rat) * (b ⟨k.val, by omega⟩ i : Rat)) := by
          apply sumFinRat_congr; intro k
          have hk := congrFun hcden k
          simp only [smulRat, ofInt] at hk
          simp only [w, k.isLt, dite_true]
          rw [← Rat.mul_assoc, hk]
        rw [hcongr] at hmul
        have h0 : (den : Rat) * 0 = ((0 : Int) : Rat) := by grind
        rw [h0] at hmul; exact hmul
      have hw0 : w = zeroInt (j + L.reducedRank) := by
        have h0 := congrArg φ hψw
        rw [hright] at h0
        have hφ0 : φ (zeroInt n) = zeroInt (j + L.reducedRank) := by
          have := hadd (zeroInt n) (zeroInt n)
          have hz : addInt (zeroInt n) (zeroInt n) = zeroInt n := by funext i; simp [addInt, zeroInt]
          rw [hz] at this
          funext i; have := congrFun this i; simp [addInt, zeroInt] at this ⊢; omega
        rw [hφ0] at h0; exact h0
      apply hcZ_ne; funext k
      have := congrFun hw0 ⟨k.val, by omega⟩
      simp [w, k.isLt, zeroInt] at this; exact this
    exact int_basis_full_rank hle ⟨1, Nat.one_pos, fun v => ⟨φ v, by
      have h1 : smulInt ((1 : Nat) : Int) v = v := by funext i; simp [smulInt]
      rw [h1, ← hψ_lin (φ v), hleft v]⟩⟩
  exact ⟨hrank, φ, ψ, hleft, hright, hadd, hdot_eq⟩

theorem unitLinesList_length_add_reducedRank :
    L.unitLinesList.length + L.reducedRank = n :=
  L.unit_splitting_explicit.1

theorem unit_splitting :
    ∃ j : Nat, j + L.reducedRank = n ∧
      LatticeEquiv L (orthSum (stdLattice j) L.reducedLattice) :=
  ⟨_, L.unit_splitting_explicit⟩

/-! ### Classes mod `2L`, Shortest Lifts `X_w`, Parts `Pset_w`, and Partition Substitution -/

def SameMod2 (w v : IntVec n) : Prop :=
  ∃ p : IntVec n, v = subInt w (smulInt 2 p)

theorem SameMod2.refl (w : IntVec n) : SameMod2 w w :=
  ⟨zeroInt n, by funext i; simp [subInt, smulInt, zeroInt]⟩

theorem SameMod2.symm {w v : IntVec n} (h : SameMod2 w v) : SameMod2 v w := by
  obtain ⟨p, rfl⟩ := h
  refine ⟨negInt p, ?_⟩
  funext i; simp [subInt, smulInt, negInt]; omega

theorem SameMod2.trans {u v w : IntVec n} (h1 : SameMod2 u v) (h2 : SameMod2 v w) : SameMod2 u w := by
  obtain ⟨p, rfl⟩ := h1; obtain ⟨q, rfl⟩ := h2
  refine ⟨addInt p q, ?_⟩
  funext i; simp [subInt, smulInt, addInt]; omega

theorem SameMod2.add {u₁ v₁ u₂ v₂ : IntVec n} (h1 : SameMod2 u₁ v₁) (h2 : SameMod2 u₂ v₂) :
    SameMod2 (addInt u₁ u₂) (addInt v₁ v₂) := by
  obtain ⟨p, rfl⟩ := h1; obtain ⟨q, rfl⟩ := h2
  refine ⟨addInt p q, ?_⟩
  funext i; simp [subInt, smulInt, addInt]; omega

theorem SameMod2.neg {w v : IntVec n} (h : SameMod2 w v) : SameMod2 w (negInt v) := by
  obtain ⟨p, rfl⟩ := h
  refine ⟨subInt w p, ?_⟩
  funext i; simp [subInt, smulInt, negInt]; omega

def IsShortest (w : IntVec n) : Prop :=
  ∀ v : IntVec n, SameMod2 w v → L.normI w ≤ L.normI v

theorem IsShortest.neg {w : IntVec n} (hw : L.IsShortest w) : L.IsShortest (negInt w) := by
  intro v hv
  have hv' : SameMod2 w v := SameMod2.trans (SameMod2.neg (SameMod2.refl w)) hv
  rw [L.normI_neg]; exact hw v hv'

theorem IsShortest.of_sameMod2_eq_norm {w v : IntVec n} (hw : L.IsShortest w)
    (hs : SameMod2 w v) (hn : L.normI v = L.normI w) : L.IsShortest v := by
  intro u hu; rw [hn]; exact hw u (SameMod2.trans hs hu)

/-- Key identity: `(w - 2p)^2 = w^2 + 4(p^2 - w · p)`. -/
theorem normI_sub_two_mul (w p : IntVec n) :
    L.normI (subInt w (smulInt 2 p)) = L.normI w + 4 * (L.normI p - L.dotI w p) := by
  rw [L.normI_sub, L.dotI_smul_right, L.normI_smul]; omega

theorem isShortest_iff_parts (w : IntVec n) :
    L.IsShortest w ↔ ∀ p : IntVec n, L.dotI w p ≤ L.normI p := by
  constructor
  · intro hw p
    have h := hw (subInt w (smulInt 2 p)) ⟨p, rfl⟩
    rw [L.normI_sub_two_mul] at h; omega
  · intro hp v ⟨p, hv⟩
    rw [hv, L.normI_sub_two_mul]; have := hp p; omega

/-- `p` is a part of `w` (`p ∈ Pset_w`): `w · p = p^2`, equivalently `w = p + (w - p)` is orthogonal. -/
def IsPart (w p : IntVec n) : Prop := L.dotI w p = L.normI p

theorem isPart_iff_orth (w p : IntVec n) :
    L.IsPart w p ↔ L.dotI p (subInt w p) = 0 := by
  unfold IsPart
  rw [L.dotI_sub_right, L.dotI_comm p w]
  change L.dotI w p = L.dotI p p ↔ L.dotI w p - L.dotI p p = 0
  omega

theorem isPart_complement {w p : IntVec n} (hp : L.IsPart w p) :
    L.IsPart w (subInt w p) := by
  unfold IsPart at *
  rw [L.dotI_sub_right, L.normI_sub, hp]
  change L.normI w - L.normI p = L.normI w - 2 * L.normI p + L.normI p
  omega

theorem parts_dot_nonneg {w p q : IntVec n} (hw : L.IsShortest w)
    (hp : L.IsPart w p) (hq : L.IsPart w q) : 0 ≤ L.dotI p q := by
  have h := (L.isShortest_iff_parts w).mp hw (addInt p q)
  rw [L.dotI_add_right, L.normI_add] at h
  unfold IsPart at hp hq; omega

/-- Finite `Nodup` list of shortest lifts `X_w`. -/
noncomputable def shortestLifts (w : IntVec n) : List (IntVec n) :=
  (L.ballList (L.normNat w)).filter fun v => decide (SameMod2 w v ∧ L.normI v = L.normI w)

theorem shortestLifts_nodup (w : IntVec n) : (L.shortestLifts w).Nodup :=
  (L.ballList_nodup _).filter _

theorem mem_shortestLifts {w v : IntVec n} :
    v ∈ L.shortestLifts w ↔ SameMod2 w v ∧ L.normI v = L.normI w := by
  unfold shortestLifts
  simp only [List.mem_filter, decide_eq_true_eq, L.mem_ballList, L.normNat_cast]
  constructor
  · exact fun h => h.2
  · intro ⟨hs, hn⟩; exact ⟨by omega, hs, hn⟩

theorem self_mem_shortestLifts (w : IntVec n) : w ∈ L.shortestLifts w :=
  L.mem_shortestLifts.mpr ⟨SameMod2.refl w, rfl⟩

/-- Finite `Nodup` list of parts `Pset_w`. -/
noncomputable def partsOf (w : IntVec n) : List (IntVec n) :=
  (L.ballList (L.normNat w)).filter fun p => decide (L.IsPart w p)

theorem partsOf_nodup (w : IntVec n) : (L.partsOf w).Nodup :=
  (L.ballList_nodup _).filter _

theorem mem_partsOf {w p : IntVec n} :
    p ∈ L.partsOf w ↔ L.IsPart w p := by
  unfold partsOf
  simp only [List.mem_filter, decide_eq_true_eq, L.mem_ballList, L.normNat_cast]
  constructor
  · exact fun h => h.2
  · intro hp
    refine ⟨?_, hp⟩
    have hcomp := L.normI_nonneg (subInt w p)
    rw [L.normI_sub] at hcomp
    unfold IsPart at hp; omega

/-- Bijection between `Pset_w` and `X_w`: `p ↦ w - 2p`. -/
theorem part_to_lift_iff {w p : IntVec n} :
    L.IsPart w p ↔ L.normI (subInt w (smulInt 2 p)) = L.normI w := by
  unfold IsPart; rw [L.normI_sub_two_mul]; omega

/-- Partition substitution property (Section 1.2):
if `w = a + b` is an orthogonal partition of a shortest lift, then `a` and `b` are shortest,
and ANY `a' ∈ X_a`, `b' ∈ X_b` satisfy `a' ⊥ b'` and `a' + b' ∈ X_w`. -/
theorem partition_sub_shortest_left {a b : IntVec n}
    (hw : L.IsShortest (addInt a b)) (horth : L.dotI a b = 0) : L.IsShortest a := by
  intro a' ha'
  have h1 := hw (addInt a' b) (SameMod2.add ha' (SameMod2.refl b))
  have h2 := hw (subInt a' b) (by
    have : subInt a' b = addInt a' (negInt b) := by funext i; simp [subInt, addInt, negInt]; omega
    rw [this]; exact SameMod2.add ha' (SameMod2.neg (SameMod2.refl b)))
  rw [L.normI_add, horth] at h1 h2
  rw [L.normI_add] at h1
  rw [L.normI_sub] at h2
  omega

theorem partition_sub_shortest_right {a b : IntVec n}
    (hw : L.IsShortest (addInt a b)) (horth : L.dotI a b = 0) : L.IsShortest b := by
  have hcomm : addInt a b = addInt b a := by funext i; simp [addInt]; omega
  rw [hcomm] at hw
  exact L.partition_sub_shortest_left hw (L.dotI_comm a b ▸ horth)

theorem partition_sub_orth {a b a' b' : IntVec n}
    (hw : L.IsShortest (addInt a b)) (horth : L.dotI a b = 0)
    (ha' : a' ∈ L.shortestLifts a) (hb' : b' ∈ L.shortestLifts b) :
    L.dotI a' b' = 0 ∧ addInt a' b' ∈ L.shortestLifts (addInt a b) := by
  obtain ⟨hsa, hna⟩ := L.mem_shortestLifts.mp ha'
  obtain ⟨hsb, hnb⟩ := L.mem_shortestLifts.mp hb'
  have h1 := hw (addInt a' b') (SameMod2.add hsa hsb)
  have h2 := hw (subInt a' b') (by
    have : subInt a' b' = addInt a' (negInt b') := by funext i; simp [subInt, addInt, negInt]; omega
    rw [this]; exact SameMod2.add hsa (SameMod2.neg hsb))
  rw [L.normI_add, horth] at h1 h2
  rw [L.normI_add, hna, hnb] at h1
  rw [L.normI_sub, hna, hnb] at h2
  have hd0 : L.dotI a' b' = 0 := by omega
  refine ⟨hd0, L.mem_shortestLifts.mpr ⟨SameMod2.add hsa hsb, ?_⟩⟩
  rw [L.normI_add, L.normI_add, hna, hnb, horth, hd0]

/-! ### Polynomial Functions, Polarization, and Signed Moment Order -/

/-- Polynomial functions of degree at most `d` on `RatVec n`. -/
inductive PolyFun (n : Nat) : Nat → (RatVec n → Rat) → Prop
  | const (d : Nat) (c : Rat) : PolyFun n d (fun _ => c)
  | coord (d : Nat) (hd : 1 ≤ d) (i : Fin n) : PolyFun n d (fun x => x i)
  | add {d : Nat} {f g : RatVec n → Rat} : PolyFun n d f → PolyFun n d g → PolyFun n d (fun x => f x + g x)
  | smul {d : Nat} (c : Rat) {f : RatVec n → Rat} : PolyFun n d f → PolyFun n d (fun x => c * f x)
  | mul {d₁ d₂ : Nat} {f g : RatVec n → Rat} :
      PolyFun n d₁ f → PolyFun n d₂ g → PolyFun n (d₁ + d₂) (fun x => f x * g x)
  | mono {d₁ d₂ : Nat} (h : d₁ ≤ d₂) {f : RatVec n → Rat} : PolyFun n d₁ f → PolyFun n d₂ f

theorem PolyFun.sub {n d : Nat} {f g : RatVec n → Rat}
    (hf : PolyFun n d f) (hg : PolyFun n d g) : PolyFun n d (fun x => f x - g x) := by
  have : (fun x => f x - g x) = (fun x => f x + (-1) * g x) := by funext x; grind
  rw [this]; exact PolyFun.add hf (PolyFun.smul (-1) hg)

theorem PolyFun.finSum {n m d : Nat} (f : Fin m → RatVec n → Rat)
    (hf : ∀ k, PolyFun n d (f k)) : PolyFun n d (fun x => sumFinRat fun k => f k x) := by
  have go : ∀ l : List (Fin m), PolyFun n d (fun x => sumListRat (l.map fun k => f k x)) := by
    intro l; induction l with
    | nil => exact PolyFun.const d 0
    | cons a l ih =>
      simp only [List.map_cons, sumListRat_cons]
      exact PolyFun.add (hf a) ih
  exact go (List.finRange m)

theorem PolyFun.listProd {n : Nat} {α : Type _} (l : List α) (f : α → RatVec n → Rat)
    (hf : ∀ a ∈ l, PolyFun n 1 (f a)) :
    PolyFun n l.length (fun x => l.foldr (fun a acc => f a x * acc) 1) := by
  induction l with
  | nil => exact PolyFun.const 0 1
  | cons a l ih =>
    simp only [List.length_cons, List.foldr_cons]
    have h1 := hf a (by simp)
    have h2 := ih (fun b hb => hf b (by simp [hb]))
    have hmul := PolyFun.mul h1 h2
    have hadd : 1 + l.length = l.length + 1 := Nat.add_comm 1 l.length
    rw [hadd] at hmul; exact hmul

theorem PolyFun.dot_form {n : Nat} (B : SymBilin n) (u : RatVec n) :
    PolyFun n 1 (fun x => B.dot x u) := by
  have : (fun x => B.dot x u) = (fun x => sumFinRat fun i => (sumFinRat fun j => B.mat i j * u j) * x i) := by
    funext x; unfold SymBilin.dot dotRatGram
    apply sumFinRat_congr; intro i
    rw [← sumFinRat_mul_right]
    apply sumFinRat_congr; intro j; grind
  rw [this]
  exact PolyFun.finSum _ (fun i => PolyFun.smul _ (PolyFun.coord 1 (Nat.le_refl 1) i))

theorem PolyFun.pow {n d : Nat} {f : RatVec n → Rat} (hf : PolyFun n d f) (k : Nat) :
    PolyFun n (k * d) (fun x => (f x) ^ k) := by
  induction k with
  | zero =>
    rw [Nat.zero_mul]
    have h0 : (fun x => f x ^ 0) = (fun _ => (1 : Rat)) := funext fun _ => Rat.pow_zero _
    rw [h0]; exact PolyFun.const 0 1
  | succ k ih =>
    have hpow : (fun x => f x ^ (k + 1)) = (fun x => f x ^ k * f x) := by
      funext x; exact Rat.pow_succ _ _
    rw [hpow, Nat.succ_mul]
    exact PolyFun.mul ih hf

theorem PolyFun.binom_comp {n : Nat} {f : RatVec n → Rat} (hf : PolyFun n 1 f) (k : Nat) :
    PolyFun n k (fun x => binomRat (f x) k) := by
  have hfall : ∀ m : Nat, PolyFun n m (fun x => fallingRat (f x) m) := by
    intro m; induction m with
    | zero => exact PolyFun.const 0 1
    | succ m ih =>
      simp only [fallingRat]
      exact PolyFun.mul ih (PolyFun.sub hf (PolyFun.const 1 (m : Rat)))
  unfold binomRat
  have : (fun x => fallingRat (f x) k / (factNat k : Rat)) =
      (fun x => (factNat k : Rat)⁻¹ * fallingRat (f x) k) := by
    funext x; rw [Rat.div_def, Rat.mul_comm]
  rw [this]
  exact PolyFun.smul _ (hfall k)

theorem PolyFun.comp_add {n d : Nat} (a : RatVec n) {f : RatVec n → Rat} (hf : PolyFun n d f) :
    PolyFun n d (fun x => f (addRat x a)) := by
  induction hf with
  | const d c => exact PolyFun.const d c
  | coord d hd i =>
    exact PolyFun.add (PolyFun.coord d hd i) (PolyFun.const d (a i))
  | add _ _ ih1 ih2 => exact PolyFun.add ih1 ih2
  | smul c _ ih => exact PolyFun.smul c ih
  | mul _ _ ih1 ih2 => exact PolyFun.mul ih1 ih2
  | mono h _ ih => exact PolyFun.mono h ih

theorem PolyFun.comp_lin {n m d : Nat} (T : Fin m → RatVec n) {f : RatVec m → Rat}
    (hf : PolyFun m d f) :
    PolyFun n d (fun x => f (fun j => sumFinRat fun i => T j i * x i)) := by
  induction hf with
  | const d c => exact PolyFun.const d c
  | coord d hd j =>
    exact PolyFun.finSum _ (fun i => PolyFun.smul (T j i) (PolyFun.coord d hd i))
  | add _ _ ih1 ih2 => exact PolyFun.add ih1 ih2
  | smul c _ ih => exact PolyFun.smul c ih
  | mul _ _ ih1 ih2 => exact PolyFun.mul ih1 ih2
  | mono h _ ih => exact PolyFun.mono h ih

/-- Polarization identity over `Rat`: for any `k` rationals `a : Fin k → Rat`,
`k! * ∏_i a_i` is an explicit signed sum of `k`-th powers of subset sums. -/
def allBools : (k : Nat) → List (Fin k → Bool)
  | 0 => [fun i => Fin.elim0 i]
  | k + 1 =>
    (allBools k).map (fun s => Fin.cases false s) ++
    (allBools k).map (fun s => Fin.cases true s)

def boolCount {k : Nat} (s : Fin k → Bool) : Nat :=
  ((List.finRange k).filter fun i => s i).length

def finProdRat {k : Nat} (a : Fin k → Rat) : Rat :=
  ((List.finRange k).map a).foldr (· * ·) 1

theorem polarization_identity (k : Nat) (a : Fin k → Rat) :
    (factNat k : Rat) * finProdRat a =
    sumListRat ((allBools k).map fun s =>
      (-1 : Rat) ^ (k - boolCount s) * (sumFinRat fun i => if s i then a i else 0) ^ k) := by
  -- Prove the slightly more general identity: for any `c : Rat` and `k` variables `a`,
  -- `∑_{s ∈ {0,1}^k} (-1)^{k - |s|} (c + ∑_{s i} a_i)^m = 0` for `m < k`, and `= k! * ∏ a_i` for `m = k`.
  have hgen : ∀ (k : Nat) (m : Nat) (c : Rat) (a : Fin k → Rat),
      m ≤ k →
      sumListRat ((allBools k).map fun s =>
        (-1 : Rat) ^ (k - boolCount s) * (c + sumFinRat fun i => if s i then a i else 0) ^ m) =
      if m = k then (factNat k : Rat) * finProdRat a else 0 := by
    intro k
    induction k with
    | zero =>
      intro m c a hm
      have hm0 : m = 0 := by omega
      subst hm0
      simp [allBools, boolCount, factNat, finProdRat, sumFinRat, List.finRange]; grind
    | succ k ih =>
      intro m c a hm
      -- Split `allBools (k + 1)` into `s 0 = false` and `s 0 = true`.
      simp only [allBools, List.map_append, sumListRat_append, List.map_map]
      have hcnt_f : ∀ s : Fin k → Bool, boolCount (Fin.cases (motive := fun _ => Bool) false s) = boolCount s := by
        intro s; unfold boolCount; rw [List.finRange_succ, List.filter_cons]
        simp only [Fin.cases_zero, Bool.false_eq_true, ite_false, List.filter_map, List.length_map]
        rfl
      have hcnt_t : ∀ s : Fin k → Bool, boolCount (Fin.cases (motive := fun _ => Bool) true s) = boolCount s + 1 := by
        intro s; unfold boolCount; rw [List.finRange_succ, List.filter_cons]
        simp only [Fin.cases_zero, ite_true, List.length_cons, List.filter_map, List.length_map]
        rfl
      have hcnt_le : ∀ s : Fin k → Bool, boolCount s ≤ k := by
        intro s; unfold boolCount
        calc ((List.finRange k).filter fun i => s i).length ≤ (List.finRange k).length := List.length_filter_le _ _
          _ = k := List.length_finRange
      -- Rewrite the `false` and `true` sums using `(c + a 0 + tail)^m - (c + tail)^m`.
      have hf : sumListRat ((allBools k).map fun s =>
          (-1 : Rat) ^ (k + 1 - boolCount (Fin.cases (motive := fun _ => Bool) false s)) *
          (c + sumFinRat fun i => if Fin.cases (motive := fun _ => Bool) false s i then a i else 0) ^ m) =
          -sumListRat ((allBools k).map fun s =>
            (-1 : Rat) ^ (k - boolCount s) * (c + sumFinRat fun i => if s i then a i.succ else 0) ^ m) := by
        rw [← sumListRat_map_neg]
        apply sumListRat_map_congr; intro s _
        rw [hcnt_f s, sumFinRat_succ]
        have hsub : k + 1 - boolCount s = (k - boolCount s) + 1 := by have := hcnt_le s; omega
        rw [hsub, Rat.pow_succ]
        have hsum_eq : (if Fin.cases (motive := fun _ => Bool) false s 0 = true then a 0 else 0) +
            sumFinRat (fun i : Fin k => if Fin.cases (motive := fun _ => Bool) false s i.succ = true then a i.succ else 0) =
            sumFinRat (fun i : Fin k => if s i = true then a i.succ else 0) := by
          simp only [Fin.cases_zero, Fin.cases_succ, Bool.false_eq_true, ite_false, Rat.zero_add]; rfl
        rw [hsum_eq]; grind
      have ht : sumListRat ((allBools k).map fun s =>
          (-1 : Rat) ^ (k + 1 - boolCount (Fin.cases (motive := fun _ => Bool) true s)) *
          (c + sumFinRat fun i => if Fin.cases (motive := fun _ => Bool) true s i then a i else 0) ^ m) =
          sumListRat ((allBools k).map fun s =>
            (-1 : Rat) ^ (k - boolCount s) * ((c + a 0) + sumFinRat fun i => if s i then a i.succ else 0) ^ m) := by
        apply sumListRat_map_congr; intro s _
        rw [hcnt_t s, sumFinRat_succ]
        have hsub : k + 1 - (boolCount s + 1) = k - boolCount s := by omega
        rw [hsub]
        have hsum_eq : c + ((if Fin.cases (motive := fun _ => Bool) true s 0 = true then a 0 else 0) +
            sumFinRat (fun i : Fin k => if Fin.cases (motive := fun _ => Bool) true s i.succ = true then a i.succ else 0)) =
            (c + a 0) + sumFinRat (fun i : Fin k => if s i = true then a i.succ else 0) := by
          simp only [Fin.cases_zero, Fin.cases_succ, ite_true]; grind
        rw [hsum_eq]
      change sumListRat ((allBools k).map fun s =>
          (-1 : Rat) ^ (k + 1 - boolCount (Fin.cases (motive := fun _ => Bool) false s)) *
          (c + sumFinRat fun i => if Fin.cases (motive := fun _ => Bool) false s i then a i else 0) ^ m) +
        sumListRat ((allBools k).map fun s =>
          (-1 : Rat) ^ (k + 1 - boolCount (Fin.cases (motive := fun _ => Bool) true s)) *
          (c + sumFinRat fun i => if Fin.cases (motive := fun _ => Bool) true s i then a i else 0) ^ m) = _
      rw [hf, ht]
      -- Expand `(a 0 + (c + tail))^m` by binomial theorem.
      have hdiff : -sumListRat ((allBools k).map fun s =>
          (-1 : Rat) ^ (k - boolCount s) * (c + sumFinRat fun i => if s i then a i.succ else 0) ^ m) +
          sumListRat ((allBools k).map fun s =>
            (-1 : Rat) ^ (k - boolCount s) * ((c + a 0) + sumFinRat fun i => if s i then a i.succ else 0) ^ m) =
          sumListRat ((allBools k).map fun s =>
            (-1 : Rat) ^ (k - boolCount s) *
            (((c + a 0) + sumFinRat fun i => if s i then a i.succ else 0) ^ m -
             (c + sumFinRat fun i => if s i then a i.succ else 0) ^ m)) := by
        have hrearr : -sumListRat ((allBools k).map fun s =>
            (-1 : Rat) ^ (k - boolCount s) * (c + sumFinRat fun i => if s i then a i.succ else 0) ^ m) +
            sumListRat ((allBools k).map fun s =>
              (-1 : Rat) ^ (k - boolCount s) * ((c + a 0) + sumFinRat fun i => if s i then a i.succ else 0) ^ m) =
            sumListRat ((allBools k).map fun s =>
              (-1 : Rat) ^ (k - boolCount s) * ((c + a 0) + sumFinRat fun i => if s i then a i.succ else 0) ^ m) -
            sumListRat ((allBools k).map fun s =>
              (-1 : Rat) ^ (k - boolCount s) * (c + sumFinRat fun i => if s i then a i.succ else 0) ^ m) := by grind
        rw [hrearr, ← sumListRat_map_sub]
        apply sumListRat_map_congr; intro s _; grind
      rw [hdiff]
      cases m with
      | zero =>
        simp only [Nat.zero_ne_add_one, ite_false]
        apply sumListRat_map_zero; intro s _; simp; grind
      | succ m' =>
        -- Use binomial expansion: `(a 0 + X)^(m'+1) - X^(m'+1) = ∑_{j=0}^{m'} C(m'+1, j) a0^(m'+1-j) X^j`.
        have hbin : ∀ X : Rat, (a 0 + X) ^ (m' + 1) - X ^ (m' + 1) =
            sumFinRat (fun j : Fin (m' + 1) =>
              (binomNat (m' + 1) j.val : Rat) * X ^ j.val * a 0 ^ (m' + 1 - j.val)) := by
          intro X
          rw [Rat.add_comm (a 0) X, rat_pow_add X (a 0) (m' + 1), sumFinRat_succ_last]
          simp only [Fin.last, binomNat_self, Nat.sub_self]; grind
        have hrew : sumListRat ((allBools k).map fun s =>
            (-1 : Rat) ^ (k - boolCount s) *
            (((c + a 0) + sumFinRat fun i => if s i then a i.succ else 0) ^ (m' + 1) -
             (c + sumFinRat fun i => if s i then a i.succ else 0) ^ (m' + 1))) =
            sumFinRat (fun j : Fin (m' + 1) =>
              (binomNat (m' + 1) j.val : Rat) * a 0 ^ (m' + 1 - j.val) *
              sumListRat ((allBools k).map fun s =>
                (-1 : Rat) ^ (k - boolCount s) *
                (c + sumFinRat fun i => if s i then a i.succ else 0) ^ j.val)) := by
          have h1 : ∀ s : Fin k → Bool,
              (-1 : Rat) ^ (k - boolCount s) *
              (((c + a 0) + sumFinRat fun i => if s i then a i.succ else 0) ^ (m' + 1) -
               (c + sumFinRat fun i => if s i then a i.succ else 0) ^ (m' + 1)) =
              sumFinRat (fun j : Fin (m' + 1) =>
                (binomNat (m' + 1) j.val : Rat) * a 0 ^ (m' + 1 - j.val) *
                ((-1 : Rat) ^ (k - boolCount s) *
                 (c + sumFinRat fun i => if s i then a i.succ else 0) ^ j.val)) := by
            intro s
            have hadd_eq : (c + a 0) + sumFinRat (fun i => if s i then a i.succ else 0) =
                a 0 + (c + sumFinRat fun i => if s i then a i.succ else 0) := by grind
            rw [hadd_eq, hbin, ← sumFinRat_mul_left]
            apply sumFinRat_congr; intro j; grind
          rw [sumListRat_map_congr _ (fun s _ => h1 s)]
          unfold sumFinRat
          rw [sumListRat_map_swap]
          apply sumListRat_map_congr; intro j _
          rw [sumListRat_map_mul_left]
        rw [hrew]
        -- Apply IH to each `j ≤ m' ≤ k`.
        rw [sumFinRat_congr (fun j : Fin (m' + 1) => by
          rw [ih j.val c (fun i => a i.succ) (by omega)])]
        by_cases hmk : m' = k
        · subst hmk
          rw [if_pos rfl]
          rw [sumFinRat_congr (g := fun j : Fin (m' + 1) =>
              if j = Fin.last m' then ((m' + 1 : Nat) : Rat) * a 0 * ((factNat m' : Rat) * finProdRat (fun i => a i.succ)) else 0) (fun j => by
            by_cases hj : j = Fin.last m'
            · subst hj
              simp only [Fin.last, ite_true]
              have hbin1 : binomNat (m' + 1) m' = m' + 1 := by
                have go : ∀ t : Nat, binomNat (t + 1) t = t + 1 := by
                  intro t; induction t with
                  | zero => rfl
                  | succ t iht =>
                    have h0 : binomNat t (t + 1) = 0 := binomNat_gt (Nat.lt_succ_self t)
                    simp only [binomNat, iht, h0, binomNat_self]
                exact go m'
              have hsub1 : m' + 1 - m' = 1 := by omega
              rw [hbin1, hsub1]; simp
            · have hne : j.val ≠ m' := fun hv => hj (Fin.ext hv)
              simp [hj, hne])]
          rw [sumFinRat_single]
          have hfp : finProdRat a = a 0 * finProdRat (fun i => a i.succ) := by
            unfold finProdRat; rw [List.finRange_succ, List.map_cons, List.foldr_cons, List.map_map]; rfl
          have hfact : (factNat (m' + 1) : Rat) = ((m' + 1 : Nat) : Rat) * (factNat m' : Rat) := by
            simp only [factNat, Rat.natCast_mul]
          rw [hfp, hfact]; grind
        · have hne : m' + 1 ≠ k + 1 := by omega
          rw [if_neg hne]
          apply sumFinRat_zero; intro j
          have hjne : j.val ≠ k := by omega
          simp [hjne]
  have h0 := hgen k k 0 a (Nat.le_refl k)
  rw [if_pos rfl] at h0
  rw [← h0]
  apply sumListRat_map_congr; intro s _; grind

/-- Vanishing of all polynomial moments of degree `< m` on a weighted finite list. -/
def VanishesUpTo {n : Nat} (xs : List (RatVec n)) (μ : RatVec n → Rat) (m : Nat) : Prop :=
  ∀ d < m, ∀ f, PolyFun n d f → sumListRat (xs.map fun x => μ x * f x) = 0

/-- Equivalence between `VanishesUpTo` and vanishing of all directional power moments `(B.dot x z)^d`. -/
theorem vanishesUpTo_iff_pow_dot {n : Nat} (B : SymBilin n) (xs : List (RatVec n)) (μ : RatVec n → Rat) (m : Nat) :
    VanishesUpTo xs μ m ↔
    ∀ d < m, ∀ z : RatVec n, sumListRat (xs.map fun x => μ x * (B.dot x z) ^ d) = 0 := by
  constructor
  · intro hv d hd z
    have hpf : PolyFun n d (fun x => (B.dot x z) ^ d) := by
      have := PolyFun.pow (PolyFun.dot_form B z) d
      rw [Nat.mul_one] at this; exact this
    exact hv d hd _ hpf
  · intro hpow
    -- First show any product of `k < m` coordinates vanishes using polarization.
    have hprod : ∀ (k : Nat) (hk : k < m) (idx : Fin k → Fin n),
        sumListRat (xs.map fun x => μ x * finProdRat (fun r => x (idx r))) = 0 := by
      intro k hk idx
      have hfk : (factNat k : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.ne_of_gt (factNat_pos k))
      have hmul : (factNat k : Rat) * sumListRat (xs.map fun x => μ x * finProdRat (fun r => x (idx r))) = 0 := by
        rw [← sumListRat_map_mul_left]
        have hrew : sumListRat (xs.map fun x => (factNat k : Rat) * (μ x * finProdRat (fun r => x (idx r)))) =
            sumListRat (xs.map fun x => μ x * ((factNat k : Rat) * finProdRat (fun r => x (idx r)))) :=
          sumListRat_map_congr _ (fun x _ => by grind)
        rw [hrew]
        rw [sumListRat_map_congr _ (fun x _ => by rw [polarization_identity k (fun r => x (idx r))])]
        rw [sumListRat_map_congr _ (fun x _ => (sumListRat_map_mul_left _ (μ x) _).symm)]
        rw [sumListRat_map_swap]
        apply sumListRat_map_zero; intro s _
        -- For each `s`, `sumFinRat (fun r => if s r then x (idx r) else 0) = B.dot x u_s`.
        let u_s : RatVec n := fun t => sumFinRat fun r =>
          if s r then Classical.choose (B.exists_coord_dual (idx r)) t else 0
        have hu_s : ∀ x : RatVec n, (sumFinRat fun r => if s r then x (idx r) else 0) = B.dot x u_s := by
          intro x
          have hu_eq : u_s = fun t => sumFinRat fun r =>
              (if s r = true then Classical.choose (B.exists_coord_dual (idx r)) else zeroRat n) t := by
            funext t; apply sumFinRat_congr; intro r
            by_cases hsr : s r = true <;> simp [hsr, zeroRat]
          rw [hu_eq, B.dot_fin_sum_right]
          apply sumFinRat_congr; intro r
          by_cases hsr : s r = true
          · rw [if_pos hsr, if_pos hsr]
            exact (Classical.choose_spec (B.exists_coord_dual (idx r)) x).symm
          · rw [if_neg hsr, if_neg hsr, B.dot_zero_right]
        have hstep : sumListRat (xs.map fun x => μ x * ((-1 : Rat) ^ (k - boolCount s) *
            (sumFinRat fun r => if s r then x (idx r) else 0) ^ k)) =
            (-1 : Rat) ^ (k - boolCount s) * sumListRat (xs.map fun x => μ x * (B.dot x u_s) ^ k) := by
          rw [← sumListRat_map_mul_left]
          apply sumListRat_map_congr; intro x _; rw [hu_s x]; grind
        rw [hstep, hpow k hk u_s]; grind
      have := congrArg ((factNat k : Rat)⁻¹ * ·) hmul
      rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hfk, Rat.one_mul, Rat.mul_zero] at this
      exact this
    -- Express any `PolyFun n d f` as a finite linear combination of coordinate monomials of length `≤ d`
    let evalMon (ms : List (Fin n)) (x : RatVec n) : Rat := (ms.map x).foldr (· * ·) 1
    have hevalMon_append : ∀ (m₁ m₂ : List (Fin n)) (x : RatVec n),
        evalMon (m₁ ++ m₂) x = evalMon m₁ x * evalMon m₂ x := by
      intro m₁ m₂ x; induction m₁ with
      | nil => simp [evalMon]
      | cons a l ih =>
        simp only [evalMon, List.cons_append, List.map_cons, List.foldr_cons]
        change x a * evalMon (l ++ m₂) x = _
        rw [ih]; unfold evalMon; grind
    have hevalMon_finProd : ∀ (ms : List (Fin n)) (x : RatVec n),
        evalMon ms x = finProdRat (fun r : Fin ms.length => x (ms.get r)) := by
      intro ms x; unfold evalMon finProdRat
      congr 1
      have hms : ms = (List.finRange ms.length).map ms.get := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2; simp
      conv => lhs; rw [hms]
      rw [List.map_map]; rfl
    have hpoly_comb : ∀ {d : Nat} {f : RatVec n → Rat}, PolyFun n d f →
        ∃ terms : List (Rat × List (Fin n)),
          (∀ t ∈ terms, t.2.length ≤ d) ∧
          ∀ x : RatVec n, f x = sumListRat (terms.map fun t => t.1 * evalMon t.2 x) := by
      intro d f hf
      induction hf with
      | const d c =>
        refine ⟨[(c, [])], fun t ht => by simp at ht; subst ht; simp, fun x => ?_⟩
        simp [evalMon]; grind
      | coord d hd i =>
        refine ⟨[(1, [i])], fun t ht => by simp at ht; subst ht; simpa using hd, fun x => ?_⟩
        simp [evalMon]; grind
      | add _ _ ih1 ih2 =>
        obtain ⟨t1, ht1, hf1⟩ := ih1
        obtain ⟨t2, ht2, hf2⟩ := ih2
        refine ⟨t1 ++ t2, fun t ht => ?_, fun x => ?_⟩
        · rcases List.mem_append.mp ht with h | h
          · exact ht1 t h
          · exact ht2 t h
        · rw [List.map_append, sumListRat_append, ← hf1 x, ← hf2 x]
      | smul c _ ih =>
        obtain ⟨t1, ht1, hf1⟩ := ih
        refine ⟨t1.map fun t => (c * t.1, t.2), fun t ht => ?_, fun x => ?_⟩
        · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht; exact ht1 s hs
        · dsimp only; rw [hf1 x, ← sumListRat_map_mul_left, List.map_map]
          apply sumListRat_map_congr; intro s _; simp; grind
      | mul _ _ ih1 ih2 =>
        obtain ⟨t1, ht1, hf1⟩ := ih1
        obtain ⟨t2, ht2, hf2⟩ := ih2
        let prodTerms := t1.flatMap fun s1 => t2.map fun s2 => (s1.1 * s2.1, s1.2 ++ s2.2)
        refine ⟨prodTerms, fun t ht => ?_, fun x => ?_⟩
        · obtain ⟨s1, hs1, ht'⟩ := List.mem_flatMap.mp ht
          obtain ⟨s2, hs2, rfl⟩ := List.mem_map.mp ht'
          simp only [List.length_append]
          have := ht1 s1 hs1; have := ht2 s2 hs2; omega
        · dsimp only; rw [hf1 x, hf2 x]
          have hflat : ∀ (l1 : List (Rat × List (Fin n))),
              sumListRat (l1.map fun s1 => s1.1 * evalMon s1.2 x) *
              sumListRat (t2.map fun s2 => s2.1 * evalMon s2.2 x) =
              sumListRat ((l1.flatMap fun s1 => t2.map fun s2 => (s1.1 * s2.1, s1.2 ++ s2.2)).map
                fun t => t.1 * evalMon t.2 x) := by
            intro l1; induction l1 with
            | nil => simp
            | cons s1 l1 ihl =>
              simp only [List.map_cons, sumListRat_cons, List.flatMap_cons, List.map_append,
                sumListRat_append, Rat.add_mul, ihl]
              congr 1
              rw [← sumListRat_map_mul_left, List.map_map]
              apply sumListRat_map_congr; intro s2 _
              simp only [Function.comp, hevalMon_append]; grind
          exact hflat t1
      | mono h _ ih =>
        obtain ⟨t1, ht1, hf1⟩ := ih
        exact ⟨t1, fun t ht => Nat.le_trans (ht1 t ht) h, hf1⟩
    intro d hd f hf
    obtain ⟨terms, hlen, hfeq⟩ := hpoly_comb hf
    rw [sumListRat_map_congr _ (fun x _ => by rw [hfeq x, ← sumListRat_map_mul_left])]
    rw [sumListRat_map_swap]
    apply sumListRat_map_zero; intro t ht
    have hstep : sumListRat (xs.map fun x => μ x * (t.1 * evalMon t.2 x)) =
        t.1 * sumListRat (xs.map fun x => μ x * finProdRat (fun r : Fin t.2.length => x (t.2.get r))) := by
      rw [← sumListRat_map_mul_left]
      apply sumListRat_map_congr; intro x _
      rw [hevalMon_finProd]; grind
    rw [hstep, hprod t.2.length (Nat.lt_of_le_of_lt (hlen t ht) hd) t.2.get]; grind

/-! ### Signed Moment Order `sigma(w)`, Loss `u(w)`, and Twisted Deficit `R_ξ(w)` -/

/-- A sign character `ξ : L → {±1}` (multiplicative homomorphism `IntVec n → {±1}`). -/
structure SignChar (n : Nat) where
  val : IntVec n → Int
  pm : ∀ v, val v = 1 ∨ val v = -1
  add : ∀ u v, val (addInt u v) = val u * val v

namespace SignChar

def trivial (n : Nat) : SignChar n where
  val := fun _ => 1
  pm := fun _ => Or.inl rfl
  add := fun _ _ => rfl

theorem val_zero {n : Nat} (ξ : SignChar n) : ξ.val (zeroInt n) = 1 := by
  have h := ξ.add (zeroInt n) (zeroInt n)
  have hz : addInt (zeroInt n) (zeroInt n) = zeroInt n := by funext i; simp [addInt, zeroInt]
  rw [hz] at h
  rcases ξ.pm (zeroInt n) with h1 | hm
  · exact h1
  · rw [hm] at h; omega

theorem val_neg {n : Nat} (ξ : SignChar n) (u : IntVec n) : ξ.val (negInt u) = ξ.val u := by
  have h := ξ.add u (negInt u)
  have hz : addInt u (negInt u) = zeroInt n := by funext i; simp [addInt, negInt, zeroInt]; omega
  rw [hz, ξ.val_zero] at h
  rcases ξ.pm u with hu | hu <;> rcases ξ.pm (negInt u) with hn | hn <;> rw [hu, hn] at h <;> omega

theorem val_sub {n : Nat} (ξ : SignChar n) (u v : IntVec n) :
    ξ.val (subInt u v) = ξ.val u * ξ.val v := by
  have : subInt u v = addInt u (negInt v) := by funext i; simp [subInt, addInt, negInt]; omega
  rw [this, ξ.add, ξ.val_neg]

theorem val_sq {n : Nat} (ξ : SignChar n) (u : IntVec n) : ξ.val u * ξ.val u = 1 := by
  rcases ξ.pm u with h | h <;> rw [h] <;> decide

theorem val_two_mul {n : Nat} (ξ : SignChar n) (u : IntVec n) : ξ.val (smulInt 2 u) = 1 := by
  have : smulInt 2 u = addInt u u := by funext i; simp [smulInt, addInt]; omega
  rw [this, ξ.add, ξ.val_sq]

end SignChar

/-- Ordinary sign `ε(w - 2p) = (-1)^{p^2}` with reference `w`. -/
def ordinarySign (w v : IntVec n) : Rat :=
  (-1 : Rat) ^ ((L.normI (subInt w v) / 4).toNat)

/-- Twisted sign `ε_ξ(w - 2p) = (-1)^{p^2} ξ(p)` with reference `w`. -/
def twistedSign (ξ : SignChar n) (w v : IntVec n) : Rat :=
  L.ordinarySign w v * (ξ.val (fun i => (w i - v i) / 2) : Rat)

theorem ordinarySign_part (w p : IntVec n) :
    L.ordinarySign w (subInt w (smulInt 2 p)) = (-1 : Rat) ^ (L.normNat p) := by
  unfold ordinarySign normNat
  have hsub : subInt w (subInt w (smulInt 2 p)) = smulInt 2 p := by
    funext i; simp [subInt, smulInt]; omega
  rw [hsub, L.normI_smul]
  have hdiv : (2 * 2 * L.normI p) / 4 = L.normI p := by omega
  rw [hdiv]

theorem twistedSign_part (ξ : SignChar n) (w p : IntVec n) :
    L.twistedSign ξ w (subInt w (smulInt 2 p)) = (-1 : Rat) ^ (L.normNat p) * (ξ.val p : Rat) := by
  unfold twistedSign
  rw [L.ordinarySign_part]
  have harg : (fun i => (w i - subInt w (smulInt 2 p) i) / 2) = p := by
    funext i; simp [subInt, smulInt]; omega
  rw [harg]

/-- For a shortest lift `w` and any sign character `ξ`, the twisted sum is NOT identically zero
and has a nonvanishing polynomial moment of degree at most `w^2`. -/
theorem exists_twisted_moment {w : IntVec n} (hw : L.IsShortest w) (ξ : SignChar n) :
    ∃ d : Nat, d ≤ L.normNat w ∧ ∃ f, PolyFun n d f ∧
      sumListRat (((L.shortestLifts w).map ofInt).map fun x =>
        L.twistedSign ξ w (fun i => (x i).num) * f x) ≠ 0 := by
  -- For v = w − 2p, the value w · v = w² − 2p² determines the face at w. The product below
  -- vanishes at every other lift.
  let D := L.normNat w
  let F : RatVec n → Rat := fun x =>
    (List.range D).foldr (fun j acc => (L.dotQ x (ofInt w) - (D : Rat) + 2 * ((j + 1 : Nat) : Rat)) * acc) 1
  have hF_poly : PolyFun n D F := by
    have h := PolyFun.listProd (List.range D)
      (fun j x => L.dotQ x (ofInt w) - (D : Rat) + 2 * ((j + 1 : Nat) : Rat))
      (fun j _ => PolyFun.add (PolyFun.sub (PolyFun.dot_form L.bilin (ofInt w)) (PolyFun.const 1 (D : Rat)))
        (PolyFun.const 1 _))
    simpa [F, List.length_range] using h
  refine ⟨D, Nat.le_refl D, F, hF_poly, ?_⟩
  -- Evaluate `F (ofInt v)` for `v ∈ X_w`: zero for `v ≠ w`, positive for `v = w`.
  have hFw : 0 < F (ofInt w) := by
    have go : ∀ l : List Nat, 0 < l.foldr (fun j acc => (L.dotQ (ofInt w) (ofInt w) - (D : Rat) + 2 * ((j + 1 : Nat) : Rat)) * acc) 1 := by
      intro l; induction l with
      | nil => simp; decide
      | cons j l ih =>
        simp only [List.foldr_cons]
        have hpos : (0 : Rat) < L.dotQ (ofInt w) (ofInt w) - (D : Rat) + 2 * ((j + 1 : Nat) : Rat) := by
          have hdot : L.dotQ (ofInt w) (ofInt w) = (D : Rat) := by
            rw [L.dotQ_ofInt]; change (L.normI w : Rat) = (D : Rat); rw [← L.normNat_cast w]; rfl
          rw [hdot]
          have := rat_natCast_pos (Nat.succ_pos j); grind
        exact Rat.mul_pos hpos ih
    exact go (List.range D)
  have hFne : ∀ v ∈ L.shortestLifts w, v ≠ w → F (ofInt v) = 0 := by
    intro v hv hne
    obtain ⟨⟨p, rfl⟩, hnorm⟩ := L.mem_shortestLifts.mp hv
    have hp_part : L.IsPart w p := L.part_to_lift_iff.mpr hnorm
    have hp_pos : 0 < L.normNat p := by
      apply Classical.byContradiction; intro h0
      have hp0 : L.normI p = 0 := by rw [← L.normNat_cast p]; omega
      have pz := (L.normI_eq_zero_iff p).mp hp0
      apply hne; rw [pz]; funext i; simp [subInt, smulInt, zeroInt]
    have hp_le : L.normNat p ≤ D := by
      have hcomp := L.normI_nonneg (subInt w p)
      rw [L.normI_sub] at hcomp
      have h1 := L.normNat_cast p
      have h2 := L.normNat_cast w
      unfold IsPart at hp_part; omega
    have hdot : L.dotQ (ofInt (subInt w (smulInt 2 p))) (ofInt w) = (D : Rat) - 2 * (L.normNat p : Rat) := by
      rw [L.dotQ_ofInt, L.dotI_sub_left, L.dotI_smul_left, L.dotI_comm p w]
      unfold IsPart at hp_part
      have h1 := L.normNat_cast p
      have h2 := L.normNat_cast w
      have heq : L.dotI w w - 2 * L.dotI w p = (D : Int) - 2 * (L.normNat p : Int) := by
        change L.normI w - 2 * L.dotI w p = _; omega
      rw [heq, Rat.intCast_sub, Rat.intCast_mul]; rfl
    have hmem : L.normNat p - 1 ∈ List.range D := by rw [List.mem_range]; omega
    have hzero_factor : ∀ l : List Nat, L.normNat p - 1 ∈ l →
        l.foldr (fun j acc => (L.dotQ (ofInt (subInt w (smulInt 2 p))) (ofInt w) - (D : Rat) + 2 * ((j + 1 : Nat) : Rat)) * acc) 1 = 0 := by
      intro l hl; induction l with
      | nil => cases hl
      | cons a l ih =>
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hl with rfl | hl'
        · rw [hdot]
          have ha : L.normNat p - 1 + 1 = L.normNat p := by omega
          rw [ha]; grind
        · rw [ih hl']; grind
    exact hzero_factor (List.range D) hmem
  rw [List.map_map]
  have hsingle : sumListRat ((L.shortestLifts w).map fun v =>
      L.twistedSign ξ w (fun i => ((ofInt v) i).num) * F (ofInt v)) =
      L.twistedSign ξ w w * F (ofInt w) := by
    have hnum : ∀ v : IntVec n, (fun i => ((ofInt v) i).num) = v := fun v => by
      funext i; rfl
    rw [sumListRat_map_congr _ (g := fun v => if v = w then L.twistedSign ξ w w * F (ofInt w) else 0) (fun v hv => by
      rw [hnum v]
      by_cases hvw : v = w
      · subst hvw; simp
      · simp [hvw, hFne v hv hvw])]
    rw [sumListRat_map_single _ (L.shortestLifts_nodup w) w _, if_pos (L.self_mem_shortestLifts w)]
  have hcomp : sumListRat ((L.shortestLifts w).map
      ((fun x => L.twistedSign ξ w (fun i => (x i).num) * F x) ∘ ofInt)) =
      sumListRat ((L.shortestLifts w).map fun v =>
        L.twistedSign ξ w (fun i => ((ofInt v) i).num) * F (ofInt v)) :=
    sumListRat_map_congr _ (fun _ _ => rfl)
  rw [hcomp, hsingle]
  have hts : L.twistedSign ξ w w = 1 := by
    have h0 : w = subInt w (smulInt 2 (zeroInt n)) := by funext i; simp [subInt, smulInt, zeroInt]
    conv => lhs; arg 4; rw [h0]
    rw [L.twistedSign_part, ξ.val_zero]
    have hzn : L.normNat (zeroInt n) = 0 := by
      have := L.normI_eq_zero_iff (zeroInt n) |>.mpr rfl
      unfold normNat; omega
    rw [hzn]; simp
  rw [hts, Rat.one_mul]; grind

/-- Existence of a minimum degree nonvanishing twisted moment for a shortest lift. -/
theorem exists_min_twisted_moment {w : IntVec n} (hw : L.IsShortest w) (ξ : SignChar n) :
    ∃ m : Nat, (∃ f, PolyFun n m f ∧
      sumListRat ((L.shortestLifts w).map fun v => L.twistedSign ξ w v * f (ofInt v)) ≠ 0) ∧
      ∀ k < m, ¬∃ f, PolyFun n k f ∧
      sumListRat ((L.shortestLifts w).map fun v => L.twistedSign ξ w v * f (ofInt v)) ≠ 0 := by
  apply exists_min_nat (fun d => ∃ f, PolyFun n d f ∧
    sumListRat ((L.shortestLifts w).map fun v => L.twistedSign ξ w v * f (ofInt v)) ≠ 0)
  obtain ⟨d, _, f, hf, hne⟩ := L.exists_twisted_moment hw ξ
  refine ⟨d, f, hf, ?_⟩
  rw [List.map_map] at hne
  have hcongr : sumListRat ((L.shortestLifts w).map fun v => L.twistedSign ξ w v * f (ofInt v)) =
      sumListRat ((L.shortestLifts w).map ((fun x => L.twistedSign ξ w (fun i => (x i).num) * f x) ∘ ofInt)) := by
    apply sumListRat_map_congr; intro v _
    have hnum : (fun i => ((ofInt v) i).num) = v := funext fun _ => rfl
    simp only [Function.comp, hnum]
  rw [hcongr]; exact hne

/-- The twisted moment order `ρ_ξ(w)` (defined for any `w` with `IsShortest L w`, and `0` otherwise). -/
noncomputable def twistedOrder (ξ : SignChar n) (w : IntVec n) : Nat :=
  if hw : L.IsShortest w then
    Classical.choose (L.exists_min_twisted_moment hw ξ)
  else 0

/-- Twisted deficit `R_ξ(w) = w^2 - ρ_ξ(w)`. -/
noncomputable def twistedDeficit (ξ : SignChar n) (w : IntVec n) : Nat :=
  L.normNat w - L.twistedOrder ξ w

/-- Ordinary signed moment order `σ(w) = ρ_1(w)`. -/
noncomputable def sigma (w : IntVec n) : Nat :=
  L.twistedOrder (SignChar.trivial n) w

/-- Loss `u(w) = (w^2 - σ(w)) / 2`. -/
noncomputable def loss (w : IntVec n) : Nat :=
  (L.normNat w - L.sigma w) / 2

/-- No unit part condition for a shortest lift `w`. -/
def NoUnitPart (w : IntVec n) : Prop :=
  ∀ p : IntVec n, L.IsPart w p → L.normI p ≠ 1

/-- `a` is external for `w`: `a + w` is an orthogonal partition of a shortest lift with `u(a + w) = u(a)`. -/
def ExternalFor (a w : IntVec n) : Prop :=
  L.IsShortest (addInt a w) ∧ L.dotI a w = 0 ∧ L.loss (addInt a w) = L.loss a

theorem twistedOrder_le_norm {w : IntVec n} (hw : L.IsShortest w) (ξ : SignChar n) :
    L.twistedOrder ξ w ≤ L.normNat w := by
  unfold twistedOrder
  rw [dif_pos hw]
  obtain ⟨d, hdle, f, hf, hne⟩ := L.exists_twisted_moment hw ξ
  have hmin := (Classical.choose_spec (L.exists_min_twisted_moment hw ξ)).2
  apply Classical.byContradiction; intro hgt
  have hne' : sumListRat ((L.shortestLifts w).map fun v => L.twistedSign ξ w v * f (ofInt v)) ≠ 0 := by
    rw [List.map_map] at hne
    have hcongr : sumListRat ((L.shortestLifts w).map fun v => L.twistedSign ξ w v * f (ofInt v)) =
        sumListRat ((L.shortestLifts w).map ((fun x => L.twistedSign ξ w (fun i => (x i).num) * f x) ∘ ofInt)) := by
      apply sumListRat_map_congr; intro v _
      have hnum : (fun i => ((ofInt v) i).num) = v := funext fun _ => rfl
      simp only [Function.comp, hnum]
    rw [hcongr]; exact hne
  exact hmin d (by omega) ⟨f, hf, hne'⟩

theorem twistedOrder_vanishes {w : IntVec n} (hw : L.IsShortest w) (ξ : SignChar n)
    {d : Nat} (hd : d < L.twistedOrder ξ w) {f : RatVec n → Rat} (hf : PolyFun n d f) :
    sumListRat ((L.shortestLifts w).map fun v => L.twistedSign ξ w v * f (ofInt v)) = 0 := by
  unfold twistedOrder at hd
  rw [dif_pos hw] at hd
  have hmin := (Classical.choose_spec (L.exists_min_twisted_moment hw ξ)).2 d hd
  exact Classical.byContradiction fun hne => hmin ⟨f, hf, hne⟩

theorem exists_twistedOrder_witness {w : IntVec n} (hw : L.IsShortest w) (ξ : SignChar n) :
    ∃ f, PolyFun n (L.twistedOrder ξ w) f ∧
      sumListRat ((L.shortestLifts w).map fun v => L.twistedSign ξ w v * f (ofInt v)) ≠ 0 := by
  unfold twistedOrder
  rw [dif_pos hw]
  exact (Classical.choose_spec (L.exists_min_twisted_moment hw ξ)).1

theorem twistedOrder_le_of_nonzero {w : IntVec n} (hw : L.IsShortest w) (ξ : SignChar n)
    {d : Nat} {f : RatVec n → Rat} (hf : PolyFun n d f)
    (hne : sumListRat ((L.shortestLifts w).map fun v => L.twistedSign ξ w v * f (ofInt v)) ≠ 0) :
    L.twistedOrder ξ w ≤ d := by
  apply Classical.byContradiction; intro hgt
  exact hne (L.twistedOrder_vanishes hw ξ (by omega) hf)

/-! ### Lemma 1.1 (`lem:order`): Parity and Monotonicity of `u(w)` -/

theorem twistedSign_neg_lift {w v : IntVec n} (ξ : SignChar n) (hv : v ∈ L.shortestLifts w) :
    L.twistedSign ξ w (negInt v) =
    (-1 : Rat) ^ (L.normNat w) * (ξ.val w : Rat) * L.twistedSign ξ w v := by
  obtain ⟨⟨p, rfl⟩, hnorm⟩ := L.mem_shortestLifts.mp hv
  have hp : L.IsPart w p := L.part_to_lift_iff.mpr hnorm
  have hneg : negInt (subInt w (smulInt 2 p)) = subInt w (smulInt 2 (subInt w p)) := by
    funext i; simp [negInt, subInt, smulInt]; omega
  rw [hneg, L.twistedSign_part, L.twistedSign_part, ξ.val_sub, Rat.intCast_mul]
  have hnorm_sub : L.normNat (subInt w p) + L.normNat p = L.normNat w := by
    have h1 := L.normI_sub w p
    have h2 := L.normNat_cast (subInt w p)
    have h3 := L.normNat_cast p
    have h4 := L.normNat_cast w
    unfold IsPart at hp; omega
  have hpow : (-1 : Rat) ^ (L.normNat (subInt w p)) = (-1 : Rat) ^ (L.normNat w) * (-1 : Rat) ^ (L.normNat p) := by
    have hsq : (-1 : Rat) ^ (L.normNat p) * (-1 : Rat) ^ (L.normNat p) = 1 := by
      induction (L.normNat p) with
      | zero => simp
      | succ k ih => rw [Rat.pow_succ]; grind
    rw [← hnorm_sub, rat_pow_add_exp, Rat.mul_assoc, hsq, Rat.mul_one]
  rw [hpow]; grind

theorem ordinarySign_neg_lift {w v : IntVec n} (hv : v ∈ L.shortestLifts w) :
    L.ordinarySign w (negInt v) = (-1 : Rat) ^ (L.normNat w) * L.ordinarySign w v := by
  have h := L.twistedSign_neg_lift (SignChar.trivial n) hv
  simp [twistedSign, SignChar.trivial] at h
  exact h

/-- Parity of `sigma(w)`: `sigma(w) ≡ w^2 (mod 2)`, hence `2 * u(w) + sigma(w) = w^2`. -/
theorem sigma_parity {w : IntVec n} (hw : L.IsShortest w) :
    L.sigma w % 2 = L.normNat w % 2 ∧ 2 * L.loss w + L.sigma w = L.normNat w := by
  -- Pair opposite lifts. Only homogeneous terms of the same parity as the norm can survive.
  have hle : L.sigma w ≤ L.normNat w := L.twistedOrder_le_norm hw (SignChar.trivial n)
  have hpar : L.sigma w % 2 = L.normNat w % 2 := by
    apply Classical.byContradiction; intro hne
    -- Show every directional power `(L.dotQ (ofInt v) z)^d` for `d ≤ L.sigma w` has sum 0.
    have hpow0 : ∀ d < L.sigma w + 1, ∀ z : RatVec n,
        sumListRat (((L.shortestLifts w).map ofInt).map fun x =>
          L.ordinarySign w (fun i => (x i).num) * (L.dotQ x z) ^ d) = 0 := by
      intro d hd z
      by_cases hlt : d < L.sigma w
      · have hv := L.twistedOrder_vanishes hw (SignChar.trivial n) hlt
          (by have := PolyFun.pow (PolyFun.dot_form L.bilin z) d; rw [Nat.mul_one] at this; exact this)
        rw [List.map_map]
        have hcongr : sumListRat ((L.shortestLifts w).map
            ((fun x => L.ordinarySign w (fun i => (x i).num) * (L.dotQ x z) ^ d) ∘ ofInt)) =
            sumListRat ((L.shortestLifts w).map fun v =>
              L.twistedSign (SignChar.trivial n) w v * (L.dotQ (ofInt v) z) ^ d) := by
          apply sumListRat_map_congr; intro v _
          have hnum : (fun i => ((ofInt v) i).num) = v := funext fun _ => rfl
          simp only [Function.comp, hnum, twistedSign, SignChar.trivial]; grind
        rw [hcongr]; exact hv
      · have hdeq : d = L.sigma w := by omega
        subst hdeq
        rw [List.map_map]
        have hsum_eq : sumListRat ((L.shortestLifts w).map fun v =>
            L.ordinarySign w v * (L.dotQ (ofInt v) z) ^ L.sigma w) =
            -sumListRat ((L.shortestLifts w).map fun v =>
              L.ordinarySign w v * (L.dotQ (ofInt v) z) ^ L.sigma w) := by
          -- Bijection `v ↦ negInt v` on `shortestLifts w`.
          have hbij := sumListRat_map_bij (L.shortestLifts w) (L.shortestLifts w)
            (L.shortestLifts_nodup w) (L.shortestLifts_nodup w)
            negInt negInt
            (fun v hv => by
              obtain ⟨hs, hn⟩ := L.mem_shortestLifts.mp hv
              exact L.mem_shortestLifts.mpr ⟨SameMod2.neg hs, by rw [L.normI_neg]; exact hn⟩)
            (fun v hv => by
              obtain ⟨hs, hn⟩ := L.mem_shortestLifts.mp hv
              exact L.mem_shortestLifts.mpr ⟨SameMod2.neg hs, by rw [L.normI_neg]; exact hn⟩)
            (fun v _ => by funext i; simp [negInt])
            (fun v _ => by funext i; simp [negInt])
            (fun v => L.ordinarySign w v * (L.dotQ (ofInt v) z) ^ L.sigma w)
            (fun v => -(L.ordinarySign w v * (L.dotQ (ofInt v) z) ^ L.sigma w))
            (fun v hv => by
              rw [L.ordinarySign_neg_lift hv, ofInt_neg]
              have hdn : L.dotQ (negRat (ofInt v)) z = -L.dotQ (ofInt v) z := L.bilin.dot_neg_left _ _
              rw [hdn]
              have hneg_pow : (-L.dotQ (ofInt v) z) ^ L.sigma w =
                  (-1 : Rat) ^ L.sigma w * (L.dotQ (ofInt v) z) ^ L.sigma w := by
                induction L.sigma w with
                | zero => simp
                | succ k ih => rw [Rat.pow_succ, Rat.pow_succ, ih]; grind
              rw [hneg_pow]
              have hsign : (-1 : Rat) ^ L.normNat w * (-1 : Rat) ^ L.sigma w = -1 := by
                have hodd : (L.normNat w + L.sigma w) % 2 = 1 := by omega
                rw [← rat_pow_add_exp]
                have hpow_mod : ∀ t : Nat, (-1 : Rat) ^ t = if t % 2 = 0 then 1 else -1 := by
                  intro t; induction t with
                  | zero => simp
                  | succ t iht =>
                    rw [Rat.pow_succ, iht]
                    by_cases h2 : t % 2 = 0
                    · have h2' : (t + 1) % 2 ≠ 0 := by omega
                      rw [if_pos h2, if_neg h2']; grind
                    · have h2' : (t + 1) % 2 = 0 := by omega
                      rw [if_neg h2, if_pos h2']; grind
                rw [hpow_mod, if_neg (by omega)]
              calc
                L.ordinarySign w v * (L.dotQ (ofInt v) z) ^ L.sigma w
                    = -(-1 * (L.ordinarySign w v * (L.dotQ (ofInt v) z) ^ L.sigma w)) := by grind
                _ = -((-1 : Rat) ^ L.normNat w * (-1 : Rat) ^ L.sigma w *
                      (L.ordinarySign w v * (L.dotQ (ofInt v) z) ^ L.sigma w)) := by rw [hsign]
                _ = -((-1 : Rat) ^ L.normNat w * L.ordinarySign w v *
                      ((-1 : Rat) ^ L.sigma w * (L.dotQ (ofInt v) z) ^ L.sigma w)) := by grind)
          conv => lhs; rw [hbij, sumListRat_map_neg]
        have hzero : sumListRat ((L.shortestLifts w).map fun v =>
            L.ordinarySign w v * (L.dotQ (ofInt v) z) ^ L.sigma w) = 0 := by grind
        have hcongr : sumListRat ((L.shortestLifts w).map
            ((fun x => L.ordinarySign w (fun i => (x i).num) * (L.dotQ x z) ^ L.sigma w) ∘ ofInt)) =
            sumListRat ((L.shortestLifts w).map fun v =>
              L.ordinarySign w v * (L.dotQ (ofInt v) z) ^ L.sigma w) := by
          apply sumListRat_map_congr; intro v _
          have hnum : (fun i => ((ofInt v) i).num) = v := funext fun _ => rfl
          simp only [Function.comp, hnum]
        rw [hcongr]; exact hzero
    have hv := (vanishesUpTo_iff_pow_dot L.bilin _ _ (L.sigma w + 1)).mpr hpow0
    obtain ⟨f, hf, hfw⟩ := L.exists_twistedOrder_witness hw (SignChar.trivial n)
    have h0 := hv (L.sigma w) (Nat.lt_succ_self _) f hf
    rw [List.map_map] at h0
    have h0' : sumListRat ((L.shortestLifts w).map fun v =>
        L.twistedSign (SignChar.trivial n) w v * f (ofInt v)) = 0 := by
      rw [← h0]
      apply sumListRat_map_congr; intro v _
      have hnum : (fun i => ((ofInt v) i).num) = v := funext fun _ => rfl
      simp only [Function.comp, hnum, twistedSign, SignChar.trivial]; grind
    exact hfw h0'
  refine ⟨hpar, ?_⟩
  unfold loss; omega

/-- Monotonicity of `u` under orthogonal partition (Lemma 1.1):
if `w = b + d` is an orthogonal partition of a shortest lift, then `u(b) ≤ u(w)`. -/
theorem loss_mono {b d : IntVec n} (hw : L.IsShortest (addInt b d)) (horth : L.dotI b d = 0) :
    L.loss b ≤ L.loss (addInt b d) := by
  have hb : L.IsShortest b := L.partition_sub_shortest_left hw horth
  have hd : L.IsShortest d := L.partition_sub_shortest_right hw horth
  -- Take a witness `f` of degree `sigma b` for `X_b`.
  obtain ⟨f, hf, hfne⟩ := L.exists_twistedOrder_witness hb (SignChar.trivial n)
  let E := L.normNat d
  -- Face indicator `Fd(x) = ∏_{j=1}^E (x · d - E + 2j)` of degree `E` on `X_{b+d}`.
  let Fd : RatVec n → Rat := fun x =>
    (List.range E).foldr (fun j acc => (L.dotQ x (ofInt d) - (E : Rat) + 2 * ((j + 1 : Nat) : Rat)) * acc) 1
  have hFd_poly : PolyFun n E Fd := by
    have h := PolyFun.listProd (List.range E)
      (fun j x => L.dotQ x (ofInt d) - (E : Rat) + 2 * ((j + 1 : Nat) : Rat))
      (fun j _ => PolyFun.add (PolyFun.sub (PolyFun.dot_form L.bilin (ofInt d)) (PolyFun.const 1 (E : Rat)))
        (PolyFun.const 1 _))
    simpa [Fd, List.length_range] using h
  -- Product `g(x) = Fd(x) * f(x - d)` has degree `E + sigma b`.
  let g : RatVec n → Rat := fun x => Fd x * f (addRat x (negRat (ofInt d)))
  have hg_poly : PolyFun n (E + L.sigma b) g :=
    PolyFun.mul hFd_poly (PolyFun.comp_add (negRat (ofInt d)) hf)
  -- For `v ∈ X_{b+d}`, `v · d ∈ {-E, -E + 2, ..., E}` and `v · d = E ↔ v = b' + d` with `b' ∈ X_b`.
  have hFd_const : 0 < Fd (ofInt d) := by
    have go : ∀ l : List Nat, 0 < l.foldr (fun j acc => (L.dotQ (ofInt d) (ofInt d) - (E : Rat) + 2 * ((j + 1 : Nat) : Rat)) * acc) 1 := by
      intro l; induction l with
      | nil => simp; decide
      | cons j l ih =>
        simp only [List.foldr_cons]
        have hpos : (0 : Rat) < L.dotQ (ofInt d) (ofInt d) - (E : Rat) + 2 * ((j + 1 : Nat) : Rat) := by
          have hdot : L.dotQ (ofInt d) (ofInt d) = (E : Rat) := by
            rw [L.dotQ_ofInt]; change (L.normI d : Rat) = (E : Rat); rw [← L.normNat_cast d]; rfl
          rw [hdot]
          have := rat_natCast_pos (Nat.succ_pos j); grind
        exact Rat.mul_pos hpos ih
    exact go (List.range E)
  have hFd_face : ∀ v ∈ L.shortestLifts (addInt b d),
      L.dotI v d = L.normI d → ∃ b' ∈ L.shortestLifts b, v = addInt b' d := by
    intro v hv hvd
    obtain ⟨⟨p, rfl⟩, hnorm⟩ := L.mem_shortestLifts.mp hv
    have hp : L.IsPart (addInt b d) p := L.part_to_lift_iff.mpr hnorm
    have hpd : L.dotI p d = 0 := by
      rw [L.dotI_sub_left, L.dotI_add_left, horth, L.dotI_smul_left] at hvd
      change 0 + L.normI d - 2 * L.dotI p d = L.normI d at hvd; omega
    let b' := subInt b (smulInt 2 p)
    have hveq : subInt (addInt b d) (smulInt 2 p) = addInt b' d := by
      funext i; simp [b', addInt, subInt, smulInt]; omega
    refine ⟨b', L.mem_shortestLifts.mpr ⟨⟨p, rfl⟩, ?_⟩, hveq⟩
    rw [L.normI_sub_two_mul]
    unfold IsPart at hp
    rw [L.dotI_add_left, L.dotI_comm d p, hpd] at hp; omega
  have hFd_zero : ∀ v ∈ L.shortestLifts (addInt b d), L.dotI v d ≠ L.normI d → Fd (ofInt v) = 0 := by
    intro v hv hne
    obtain ⟨⟨p, rfl⟩, hnorm⟩ := L.mem_shortestLifts.mp hv
    have hp : L.IsPart (addInt b d) p := L.part_to_lift_iff.mpr hnorm
    have hd_part : L.IsPart (addInt b d) d := by
      unfold IsPart; rw [L.dotI_add_left, horth]; change 0 + L.normI d = L.normI d; omega
    have hpd_nn : 0 ≤ L.dotI p d := L.parts_dot_nonneg hw hp hd_part
    have hpd_le : L.dotI p d ≤ L.normI d := by
      have hc := L.parts_dot_nonneg hw (L.isPart_complement hp) hd_part
      rw [L.dotI_sub_left, L.dotI_add_left, horth] at hc
      change 0 ≤ 0 + L.normI d - L.dotI p d at hc; omega
    have hpd_pos : 0 < L.dotI p d := by
      rw [L.dotI_sub_left, L.dotI_add_left, horth, L.dotI_smul_left] at hne
      change 0 + L.normI d - 2 * L.dotI p d ≠ L.normI d at hne; omega
    have hdotQ : L.dotQ (ofInt (subInt (addInt b d) (smulInt 2 p))) (ofInt d) =
        (E : Rat) - 2 * ((L.dotI p d).toNat : Rat) := by
      rw [L.dotQ_ofInt, L.dotI_sub_left, L.dotI_add_left, horth, L.dotI_smul_left]
      have hE : (E : Int) = L.normI d := L.normNat_cast d
      have heq : 0 + L.dotI d d - 2 * L.dotI p d = (E : Int) - 2 * ((L.dotI p d).toNat : Int) := by
        change 0 + L.normI d - 2 * L.dotI p d = _; omega
      rw [heq, Rat.intCast_sub, Rat.intCast_mul]; rfl
    have hmem : (L.dotI p d).toNat - 1 ∈ List.range E := by
      rw [List.mem_range]; have := L.normNat_cast d; omega
    have go : ∀ l : List Nat, (L.dotI p d).toNat - 1 ∈ l →
        l.foldr (fun j acc => (L.dotQ (ofInt (subInt (addInt b d) (smulInt 2 p))) (ofInt d) - (E : Rat) + 2 * ((j + 1 : Nat) : Rat)) * acc) 1 = 0 := by
      intro l hl; induction l with
      | nil => cases hl
      | cons a l ih =>
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hl with rfl | hl'
        · rw [hdotQ]
          have ha : (L.dotI p d).toNat - 1 + 1 = (L.dotI p d).toNat := by omega
          rw [ha]; grind
        · rw [ih hl']; grind
    exact go (List.range E) hmem
  -- Now evaluate the signed sum of `g` on `X_{b+d}`: it equals `Fd(d) * (signed sum of f on X_b) ≠ 0`.
  have hsum_eq : sumListRat ((L.shortestLifts (addInt b d)).map fun v =>
      L.twistedSign (SignChar.trivial n) (addInt b d) v * g (ofInt v)) =
      Fd (ofInt d) * sumListRat ((L.shortestLifts b).map fun b' =>
        L.twistedSign (SignChar.trivial n) b b' * f (ofInt b')) := by
    let face := (L.shortestLifts (addInt b d)).filter fun v => decide (L.dotI v d = L.normI d)
    have hfilt : sumListRat ((L.shortestLifts (addInt b d)).map fun v =>
        L.twistedSign (SignChar.trivial n) (addInt b d) v * g (ofInt v)) =
        sumListRat (face.map fun v =>
          L.twistedSign (SignChar.trivial n) (addInt b d) v * g (ofInt v)) := by
      have go : ∀ l : List (IntVec n),
          (∀ v ∈ l, L.dotI v d ≠ L.normI d → L.twistedSign (SignChar.trivial n) (addInt b d) v * g (ofInt v) = 0) →
          sumListRat (l.map fun v => L.twistedSign (SignChar.trivial n) (addInt b d) v * g (ofInt v)) =
          sumListRat ((l.filter fun v => decide (L.dotI v d = L.normI d)).map fun v =>
            L.twistedSign (SignChar.trivial n) (addInt b d) v * g (ofInt v)) := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons a l ih =>
          intro hz
          by_cases ha : L.dotI a d = L.normI d
          · simp [ha, ih (fun v hv => hz v (by simp [hv]))]
          · simp only [List.map_cons, sumListRat_cons, List.filter_cons, decide_eq_false ha]
            rw [hz a (by simp) ha, ih (fun v hv => hz v (by simp [hv]))]; grind
      exact go (L.shortestLifts (addInt b d)) (fun v hv hne => by simp only [g, hFd_zero v hv hne]; grind)
    rw [hfilt, ← sumListRat_map_mul_left]
    apply sumListRat_map_bij face (L.shortestLifts b)
      ((L.shortestLifts_nodup _).filter _) (L.shortestLifts_nodup b)
      (fun v => subInt v d) (fun b' => addInt b' d)
      (fun v hv => by
        simp only [face, List.mem_filter, decide_eq_true_eq] at hv
        obtain ⟨b', hb', rfl⟩ := hFd_face v hv.1 hv.2
        have : subInt (addInt b' d) d = b' := by funext i; simp [addInt, subInt]
        rw [this]; exact hb')
      (fun b' hb' => by
        have ⟨horth', hmem'⟩ := L.partition_sub_orth hw horth hb' (L.self_mem_shortestLifts d)
        simp only [face, List.mem_filter, decide_eq_true_eq]
        refine ⟨hmem', ?_⟩
        rw [L.dotI_add_left, horth']; change 0 + L.normI d = L.normI d; omega)
      (fun v _ => by funext i; simp [addInt, subInt])
      (fun b' _ => by funext i; simp [addInt, subInt])
    intro v hv
    simp only [face, List.mem_filter, decide_eq_true_eq] at hv
    obtain ⟨b', hb', rfl⟩ := hFd_face v hv.1 hv.2
    have hsub : subInt (addInt b' d) d = b' := by funext i; simp [addInt, subInt]
    rw [hsub]
    have hsubQ : addRat (ofInt (addInt b' d)) (negRat (ofInt d)) = ofInt b' := by
      funext i; simp only [addRat, negRat, ofInt, addInt, Rat.intCast_add]; grind
    have hdot_eq : L.dotQ (ofInt (addInt b' d)) (ofInt d) = L.dotQ (ofInt d) (ofInt d) := by
      rw [L.dotQ_ofInt, L.dotQ_ofInt, hv.2]
    have hFd_eq : Fd (ofInt (addInt b' d)) = Fd (ofInt d) := by
      simp only [Fd, hdot_eq]
    have hsign_eq : L.twistedSign (SignChar.trivial n) (addInt b d) (addInt b' d) =
        L.twistedSign (SignChar.trivial n) b b' := by
      simp only [twistedSign, SignChar.trivial, ordinarySign]
      have hdiff : subInt (addInt b d) (addInt b' d) = subInt b b' := by
        funext i; simp [addInt, subInt]; omega
      rw [hdiff]
    simp only [g, hsubQ, hFd_eq, hsign_eq]; grind
  have hgne : sumListRat ((L.shortestLifts (addInt b d)).map fun v =>
      L.twistedSign (SignChar.trivial n) (addInt b d) v * g (ofInt v)) ≠ 0 := by
    rw [hsum_eq]
    intro h0
    have hnz : Fd (ofInt d) ≠ 0 := by grind
    have := congrArg ((Fd (ofInt d))⁻¹ * ·) h0
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hnz, Rat.one_mul, Rat.mul_zero] at this
    exact hfne this
  have hle : L.sigma (addInt b d) ≤ E + L.sigma b :=
    L.twistedOrder_le_of_nonzero hw (SignChar.trivial n) hg_poly hgne
  have hnorm_sum : L.normNat (addInt b d) = L.normNat b + E := by
    have h1 := L.normI_add b d
    have h2 := L.normNat_cast (addInt b d)
    have h3 := L.normNat_cast b
    have h4 := L.normNat_cast d
    rw [horth] at h1; omega
  have hp1 := (L.sigma_parity hb).2
  have hp2 := (L.sigma_parity hw).2
  omega

end IntLattice

end FJ.Lattices.LongShadows
