import FJ.Combinatorics.PartialHadamards.SignsCongruences

/-!
# An integral lattice for a fixed code

We use the integer basis theorem for subgroups of ℤⁿ, then divide the
Gram entries by the width. The coordinate tests for unimodularity are
`n eᵢ`, `n(eᵢ-eⱼ)/2`, the all-ones vector, and four times every lift.
-/

namespace FJ.Combinatorics.PartialHadamards

open FJ.Lattices.LongShadows Classical

variable {m n r : Nat} {E : ModCode m n} {U : IntLattice r} {P : IntVec n → Prop}

/-- Integral coordinates for a lattice whose ambient pairing is `x·y/n`. -/
structure ScaledModel (P : IntVec n → Prop) (U : IntLattice r) where
  vec : IntVec r → IntVec n
  add : ∀ u v, vec (addInt u v) = addInt (vec u) (vec v)
  smul : ∀ c v, vec (smulInt c v) = smulInt c (vec v)
  mem : ∀ v, P (vec v)
  onto : ∀ {x}, P x → ∃ v, vec v = x
  inj : ∀ {u v}, vec u = vec v → u = v
  dot : ∀ u v, dotI (vec u) (vec v) = (n : Int) * U.dotI u v

namespace ScaledModel

variable (M : ScaledModel P U)

theorem zero : M.vec (zeroInt r) = zeroInt n := by
  have h {k : Nat} (x : IntVec k) : smulInt 0 x = zeroInt k := funext fun _ => Int.zero_mul _
  simpa only [h] using M.smul 0 (zeroInt r)

theorem neg (v : IntVec r) : M.vec (negInt v) = negInt (M.vec v) := by
  have h {k : Nat} (x : IntVec k) : smulInt (-1) x = negInt x := funext fun _ => Int.neg_one_mul _
  simpa only [h] using M.smul (-1) v

theorem sub (u v : IntVec r) : M.vec (subInt u v) = subInt (M.vec u) (M.vec v) := by
  have h := M.add u (negInt v)
  rw [M.neg] at h
  have hs {k : Nat} (x y : IntVec k) : addInt x (negInt y) = subInt x y :=
    funext fun _ => Int.sub_eq_add_neg.symm
  simpa only [hs] using h

theorem linComb {k : Nat} (a : IntVec k) (v : Fin k → IntVec r) :
    M.vec (linCombInt a v) = linCombInt a (fun i => M.vec (v i)) := by
  induction k with
  | zero => exact M.zero
  | succ k ih =>
    have step {s : Nat} (w : Fin (k+1) → IntVec s) :
        linCombInt a w = addInt (smulInt (a 0) (w 0))
          (linCombInt (fun i => a i.succ) (fun i => w i.succ)) := by
      funext j
      exact sumFinInt_succ _
    rw [step, step (fun i => M.vec (v i)), M.add, M.smul, ih]

theorem norm (v : IntVec r) : dotI (M.vec v) (M.vec v) = (n : Int) * U.normI v :=
  M.dot v v

theorem isUnit_iff (hn : 0 < n) (v : IntVec r) :
    U.IsUnit v ↔ dotI (M.vec v) (M.vec v) = n := by
  rw [M.norm]
  constructor
  · intro h
    rw [show U.normI v = 1 from h, Int.mul_one]
  · intro h
    apply Int.eq_of_mul_eq_mul_left (show (n : Int) ≠ 0 by omega)
    rw [h, Int.mul_one]

/-- Divide the Gram matrix of an integral subgroup by the ambient width.
No rank assumption on the subgroup is needed. -/
theorem exists_model (hP : IsIntSubgroup P) (hn : 0 < n)
    (hint : ∀ {x y}, P x → P y → (n : Int) ∣ dotI x y) :
    ∃ r : Nat, ∃ U : IntLattice r, ∃ M : ScaledModel P U,
      r ≤ n ∧ ∃ b : Fin r → IntVec n, ∀ v, M.vec v = linCombInt v b := by
  obtain ⟨r, b, hr, hb, hspan, hinj⟩ := exists_int_basis n P hP
  let G := fun i j => dotI (b i) (b j) / (n : Int)
  have hg (i j : Fin r) : (n : Int) * G i j = dotI (b i) (b j) :=
    Int.mul_ediv_cancel' (hint (hb i) (hb j))
  have hd (u v : IntVec r) :
      dotI (linCombInt u b) (linCombInt v b) = (n : Int) * dotIntGram G u v := by
    rw [dotI_linComb_left]
    unfold dotIntGram
    rw [← sumFinInt_mul_left]
    apply sumFinInt_congr
    intro i
    rw [dotI_linComb_right, ← sumFinInt_mul_left, ← sumFinInt_mul_left]
    apply sumFinInt_congr
    intro j
    rw [← hg i j]
    grind
  let V : IntLattice r := {
    gram := G
    symm := fun i j => by unfold G; rw [dotI_comm]
    posDef := fun u hu => by
      have hne : linCombInt u b ≠ zeroInt n := by
        intro h
        apply hu
        apply hinj
        rw [h]
        funext i
        exact (sumFinInt_zero _ (fun j => Int.zero_mul (b j i))).symm
      have hpos : 0 < dotI (linCombInt u b) (linCombInt u b) := by
        rw [dotI_std]
        exact (IntLattice.stdLattice _).posDef _ hne
      rw [hd] at hpos
      exact Int.pos_of_mul_pos_right hpos (by omega)
  }
  let M : ScaledModel P V := {
    vec := fun u => linCombInt u b
    add := by
      intro u v
      funext i
      simp only [linCombInt, addInt, Int.add_mul, sumFinInt_add]
    smul := by
      intro c u
      funext i
      simp only [linCombInt, smulInt, Int.mul_assoc, sumFinInt_mul_left]
    mem := fun u => hP.linComb_mem u b hb
    onto := by
      intro x hx
      obtain ⟨u, hu⟩ := (hspan x).mp hx
      exact ⟨u, hu.symm⟩
    inj := fun h => hinj _ _ h
    dot := hd
  }
  exact ⟨r, V, M, hr, b, fun _ => rfl⟩

end ScaledModel

namespace ModCode.IsCode

theorem exists_lattice (hE : E.IsCode) (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) :
    ∃ U : IntLattice n, Nonempty (ScaledModel E.L U) := by
  obtain ⟨r, V, M, hr, b, hb⟩ :=
    ScaledModel.exists_model E.L_subgroup (by omega) (hE.L_integral hn hm hodd)
  have hrn : r = n := by
    apply int_basis_full_rank (b := b) hr
    refine ⟨n, by omega, fun v => ?_⟩
    obtain ⟨u, hu⟩ := M.onto (E.multiple_mem_L hn v)
    exact ⟨u, hu.symm.trans (hb u)⟩
  subst r
  exact ⟨V, ⟨M⟩⟩

noncomputable def lattice (hE : E.IsCode) (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) :
    IntLattice n := choose (hE.exists_lattice hn hm hodd)

noncomputable def model (hE : E.IsCode) (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) :
    ScaledModel E.L (hE.lattice hn hm hodd) :=
  choice (choose_spec (hE.exists_lattice hn hm hodd))

/-- The integral vectors pairing integrally with `L(E)` in scaled
coordinates already belong to it. -/
theorem mem_L_of_pairings (hE : E.IsCode) (hn : n = 4*m) (hm : 3 ≤ m)
    {x : IntVec n} (hp : ∀ y, E.L y → (n : Int) ∣ dotI x y) : E.L x := by
  have he : (n : Int) = 4*m := by omega
  refine ⟨hE.mem_iff.mpr ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨k, hk⟩ := hp _ (hE.four_mem_L hn ha)
    rw [dotI_smul_right, he, Int.mul_assoc] at hk
    exact ⟨k, Int.eq_of_mul_eq_mul_left (by decide : (4 : Int) ≠ 0) hk⟩
  · rw [← dotI_ones_right]
    exact hp _ hE.ones_mem_L
  · intro i j
    obtain ⟨k, hk⟩ := hp _ (E.halfDiff_mem_L i j)
    rw [halfDiff, dotI_smul_right, dotI_sub_right, dotI_unit_right, dotI_unit_right, he] at hk
    have h : x i - x j = 2*k := by
      apply Int.eq_of_mul_eq_mul_left (show (2*m : Int) ≠ 0 by omega)
      rw [hk]
      grind
    omega

end ModCode.IsCode

namespace ScaledModel

variable (M : ScaledModel E.L U)

/-- Coordinates in the dual are integral by testing on the vectors `n eᵢ`.
Their pairings with all vectors of the model are then ordinary dot products. -/
theorem dual_vector (hn : n = 4*m) (a : IntVec r) :
    ∃ x : IntVec n, ∀ v, dotI x (M.vec v) = (n : Int) * dotI a v := by
  let f := fun i : Fin n => choose (M.onto (E.multiple_mem_L hn (unitInt i)))
  have hf (i : Fin n) : M.vec (f i) = smulInt (n : Int) (unitInt i) :=
    choose_spec (M.onto (E.multiple_mem_L hn (unitInt i)))
  have hexp (v : IntVec r) : linCombInt (M.vec v) f = smulInt (n : Int) v := by
    apply M.inj
    rw [M.linComb, M.smul]
    funext j
    unfold linCombInt
    rw [sumFinInt_congr (g := fun i => if i = j then (n : Int) * M.vec v i else 0)
      (fun i => by
        dsimp only
        rw [hf]
        by_cases h : i = j
        · subst i; simp [unitInt, smulInt, Int.mul_comm]
        · simp [unitInt, smulInt, h, Ne.symm h]), sumFinInt_single]
    rfl
  refine ⟨fun i => dotI a (f i), fun v => ?_⟩
  rw [← dotI_smul_right, ← hexp, dotI_linComb_right]
  exact sumFinInt_congr fun _ => Int.mul_comm _ _

theorem unimodular (M : ScaledModel E.L U) (hE : E.IsCode) (hn : n = 4*m) (hm : 3 ≤ m) :
    U.IsUnimodular := by
  intro y hy
  obtain ⟨a, rfl⟩ := (U.dualMem_iff_exists_dualOfInt y).mp hy
  obtain ⟨x, hx⟩ := M.dual_vector hn a
  have hxL : E.L x := by
    apply hE.mem_L_of_pairings hn hm
    intro z hz
    obtain ⟨v, rfl⟩ := M.onto hz
    exact ⟨_, hx v⟩
  obtain ⟨u, hu⟩ := M.onto hxL
  have hpair (v : IntVec r) : dotI a v = U.dotI u v := by
    apply Int.eq_of_mul_eq_mul_left (show (n : Int) ≠ 0 by omega)
    rw [← hx, ← M.dot, hu]
  refine ⟨u, ?_⟩
  rw [U.dual_coords_expand (U.dualOfInt a), U.dual_coords_expand (ofInt u)]
  funext k
  apply sumFinRat_congr
  intro i
  rw [U.dualOfInt_dot, U.dotQ_ofInt, ← hpair]
  rfl

end ScaledModel

theorem ModCode.IsCode.lattice_unimodular (hE : E.IsCode)
    (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) :
    (hE.lattice hn hm hodd).IsUnimodular :=
  (hE.model hn hm hodd).unimodular hE hn hm

end FJ.Combinatorics.PartialHadamards
