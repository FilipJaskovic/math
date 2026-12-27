import FJ.Combinatorics.PartialHadamards.SignsLattice
import FJ.Lattices.LongShadows.SplitMap

/-!
# Recognition in the scaled coordinates

An integral self-dual subgroup for the pairing divided by the width
can be recognized by integer pairings alone. The key observation is
that a vector orthogonal to its residues has four times that vector
in the subgroup. Oddness of the modulus recovers the original residue.
-/

namespace FJ.Combinatorics.PartialHadamards

open FJ.Lattices.LongShadows

variable {m n : Nat} {P : IntVec n → Prop} {U : IntLattice n}

/-- Lemma 3.2, stated directly using scaled duality in the integer coordinates. -/
theorem recognize (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1)
    (hdual : ∀ x, P x ↔ ∀ y, P y → (n : Int) ∣ dotI x y)
    (hone : P (ones n)) (hpar : ∀ x, P x → ConstParity x) :
    (ModCode.span m P).IsCode ∧ (ModCode.span m P).L = P := by
  let E := ModCode.span m P
  have he : (n : Int) = 4 * m := by omega
  have hi : E.IsIsotropic := ModCode.span_isIsotropic (fun {x y} hx hy =>
    Int.dvd_trans (show (m : Int) ∣ n by rw [he]; exact Int.dvd_mul_left _ _)
      ((hdual x).mp hx y hy))
  have hE : E.IsCode := by
    refine ⟨ModCode.le_antisymm ?_ hi, ModCode.mem_span m hone⟩
    intro x hx
    apply E.cancel_two hodd
    apply E.cancel_two hodd
    rw [show smulInt 2 (smulInt 2 x) = smulInt 4 x by
      funext i; simp only [smulInt]; omega]
    apply ModCode.mem_span
    apply (hdual _).mpr
    intro y hy
    obtain ⟨k, hk⟩ := hx (ModCode.mem_span m hy)
    exact ⟨k, by rw [dotI_smul_left, hk, he, Int.mul_assoc]⟩
  have hsub (x) (hx : P x) : E.L x := by
    refine ⟨ModCode.mem_span m hx, ?_, hpar x hx⟩
    rw [← dotI_ones_right]
    exact (hdual x).mp hx _ hone
  refine ⟨hE, funext fun x => propext ⟨fun hx => ?_, hsub x⟩⟩
  exact (hdual x).mpr fun y hy => hE.L_integral hn hm hodd hx (hsub y hy)

/-- Clear denominators in a rational dependence. -/
theorem int_dependence (v : Fin (n+1) → IntVec n) :
    ∃ c : IntVec (n+1), c ≠ zeroInt (n+1) ∧ linCombInt c v = zeroInt n := by
  obtain ⟨a, ha, hdep⟩ := linear_dep_succ n (fun i => ofInt (v i))
  obtain ⟨d, c, hd, he⟩ := clear_denoms a
  refine ⟨c, ?_, ?_⟩
  · intro hc
    rw [hc, ofInt_zero] at he
    apply ha
    funext i
    have hi : (d : Rat) * a i = 0 := congrFun he i
    exact (Rat.mul_eq_zero.mp hi).resolve_left (rat_natCast_ne_zero (Nat.ne_of_gt hd))
  · funext j
    apply Rat.intCast_inj.mp
    change (sumFinInt (fun i => c i * v i j) : Rat) = 0
    rw [sumFinInt_cast_rat]
    have hj : sumFinRat (fun i => a i * (v i j : Rat)) = 0 := congrFun hdep j
    calc
      _ = (d : Rat) * sumFinRat (fun i => a i * (v i j : Rat)) := by
        rw [← sumFinRat_mul_left]
        apply sumFinRat_congr
        intro i
        have hi : (d : Rat) * a i = (c i : Rat) := congrFun he i
        rw [Rat.intCast_mul, ← hi, Rat.mul_assoc]
      _ = 0 := by rw [hj, Rat.mul_zero]

/-- A vector perpendicular to a full independent system is zero. -/
theorem orthogonal_basis_zero (U : IntLattice n) (b : Fin n → IntVec n)
    (hi : ∀ c, linCombInt c b = zeroInt n → c = zeroInt n)
    {z : IntVec n} (hz : ∀ i, U.dotI z (b i) = 0) : z = zeroInt n := by
  apply Classical.byContradiction
  intro hne
  let v : Fin (n+1) → IntVec n := Fin.cases z b
  obtain ⟨c, hc, hdep⟩ := int_dependence v
  let a := fun i : Fin n => c i.succ
  have hcomb : addInt (smulInt (c 0) z) (linCombInt a b) = zeroInt n := by
    rw [← hdep]
    funext j
    unfold addInt smulInt linCombInt
    rw [sumFinInt_succ (n := n)]
    simp only [v, Fin.cases_zero, Fin.cases_succ, a]
  have h0 := congrArg (U.dotI z) hcomb
  rw [U.dotI_add_right, U.dotI_smul_right, U.dotI_linComb_right,
    sumFinInt_zero _ (fun i => by rw [hz, Int.mul_zero]), U.dotI_zero_right,
    Int.add_zero] at h0
  have hc0 := (Int.mul_eq_zero.mp h0).resolve_right (fun h => hne ((U.normI_eq_zero_iff z).mp h))
  have ha : a = zeroInt n := by
    apply hi
    funext j
    have := congrFun hcomb j
    simpa [addInt, smulInt, hc0] using this
  apply hc
  funext i
  exact Fin.cases hc0 (fun j => congrFun ha j) i

namespace ScaledModel

variable (M : ScaledModel P U)

/-- Full rank lets us check equality of ambient vectors by pairings with
the images of the coordinate basis. -/
theorem eq_of_pairings {x y : IntVec n}
    (h : ∀ i, dotI x (M.vec (unitInt i)) = dotI y (M.vec (unitInt i))) : x = y := by
  have hz : subInt x y = zeroInt n := by
    apply orthogonal_basis_zero (IntLattice.stdLattice n) (fun i => M.vec (unitInt i))
    · intro c hc
      apply M.inj
      rw [← M.linComb, IntLattice.linCombInt_basis] at hc
      rw [M.zero, hc]
    · intro i
      rw [← dotI_std, dotI_sub_left, h, Int.sub_self]
  funext i
  have := congrFun hz i
  simp only [subInt, zeroInt] at this
  omega

/-- Unimodularity of the full-rank model gives the required integer duality test. -/
theorem pairing_iff (M : ScaledModel P U) (hU : U.IsUnimodular) (x : IntVec n) :
    P x ↔ ∀ y, P y → (n : Int) ∣ dotI x y := by
  constructor
  · intro hx y hy
    obtain ⟨u, rfl⟩ := M.onto hx
    obtain ⟨v, rfl⟩ := M.onto hy
    exact ⟨_, M.dot u v⟩
  · intro h
    let a := fun i => dotI x (M.vec (unitInt i)) / (n : Int)
    obtain ⟨u, hu⟩ := hU (U.dualOfInt a) ((U.dualMem_iff_exists_dualOfInt _).mpr ⟨a, rfl⟩)
    have he : x = M.vec u := by
      apply M.eq_of_pairings
      intro i
      have hdot := U.dualOfInt_dot_unit a i
      rw [hu, U.dotQ_ofInt] at hdot
      rw [M.dot, Rat.intCast_inj.mp hdot]
      exact (Int.mul_ediv_cancel' (h _ (M.mem _))).symm
    rw [he]
    exact M.mem u

/-- Recognition for a full-rank integral unimodular lattice in scaled coordinates. -/
theorem recognize (M : ScaledModel P U) (hU : U.IsUnimodular) (hn : n = 4*m)
    (hm : 3 ≤ m) (hodd : m%2 = 1) (hone : P (ones n))
    (hpar : ∀ x, P x → ConstParity x) :
    (ModCode.span m P).IsCode ∧ (ModCode.span m P).L = P :=
  PartialHadamards.recognize hn hm hodd (M.pairing_iff hU) hone hpar

end ScaledModel

end FJ.Combinatorics.PartialHadamards
