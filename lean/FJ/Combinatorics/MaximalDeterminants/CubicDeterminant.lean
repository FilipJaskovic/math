import FJ.Combinatorics.MaximalDeterminants.ThirdPivot

/-! A rational cubic log-determinant inequality. The free parameter
keeps a nonnegative fourth-order correction when needed. -/

namespace FJ.MaxDet

variable {α : Type} {A B : Matrix α α} {I : List α}

theorem Symmetric.sub (h : Symmetric A) (s : Symmetric B) : Symmetric (subM A B) := by
  intro i j
  rw [subM,subM,h i j,s i j]

theorem loss_congr (e : ∀ i ∈ I, ∀ j ∈ I, A i j = B i j) :
    pivotLoss I A = pivotLoss I B := by
  rw [pivotLoss,pivotLoss,tr,total_congr (g := fun i => B i i) (fun i hi => e i hi i hi),
    upperSum,pivot_congr e]; rfl

variable [DecidableEq α]

theorem Symmetric.addId' (s : Symmetric A) : Symmetric (addId A) := by
  intro i j
  rw [addId,addM,addM,δ_symm,s i j]

theorem cubic_det_step (s : Symmetric A) (d : I.Nodup) (h : PD (addId A) I) (c : Rat) :
    LogLE (det (addId A) I)
      (cubicTrace I A - c*pivotLoss I (addId A) + I.length*(c*c)/2) := by
  induction I generalizing A with
  | nil =>
    rw [det_nil]
    refine LogLE.one.weaken ?_
    simp only [cubicTrace,trCube,tripleTrace,energy,pivotLoss,tr,upperSum,pivots,List.length_nil,
      total_nil,show ((0 : Nat) : Rat) = 0 from rfl]; grind
  | cons i I ih =>
    obtain ⟨ni,d⟩ := List.nodup_cons.mp d
    obtain ⟨p,h⟩ := (pd_cons _ _ _).mp h
    have q : addId A i i = 1+A i i := by simp [addId,addM]
    have o : 0 < 1+A i i := q ▸ p
    have e := addId_schur ni A
    rw [s.transposed] at e
    have f : ∀ j ∈ I, addId A i j = A i j := fun j hj => by
      rw [addId,addM,δ_zero (show i ≠ j by grind),Rat.zero_add]
    have u := ih (s.sub (symmetric_spike (A i) (1+A i i))) d (h.congr e)
    have z := (LogLE.cubic_bound o).mul u
    rw [det,pivot _ _ _ _ _ (Rat.ne_of_gt p),minor_congr e,q,
      loss_cons s.addId',loss_congr e,dot_congr f f,q,
      List.length_cons,Rat.natCast_add,Rat.natCast_ofNat]
    refine z.weaken ?_
    have b := cube_drop s i I o
    dsimp only at b
    have y := sq_nonneg ((1+A i i)⁻¹*dot I (A i) (A i)-c)
    grind

theorem cubic_det (s : Symmetric A) (d : I.Nodup) (h : PD (addId A) I) :
    LogLE (det (addId A) I) (cubicTrace I A) :=
  (cubic_det_step s d h 0).weaken (by grind)

theorem cubic_det_strict (s : Symmetric A) (d : I.Nodup) (h : PD (addId A) I)
    (p : 0 < pivotLoss I (addId A)) (n : 0 < I.length) :
    ∃ b < cubicTrace I A, LogLE (det (addId A) I) b := by
  let L := pivotLoss I (addId A)
  have f := Rat.natCast_pos.mpr n
  let c := L/(I.length : Rat)
  refine ⟨_,?_,cubic_det_step s d h c⟩
  have g : (I.length : Rat)*c = L := by unfold c; grind
  have w : 0 < c := div_pos p f
  have r := Rat.mul_pos w p
  rw [show (I.length : Rat)*(c*c) = c*L by rw [← Rat.mul_assoc,g,Rat.mul_comm]]
  unfold L at *
  grind

end FJ.MaxDet
