import FJ.Combinatorics.MaximalDeterminants.ShearCost

/-! A logarithmic bound for every nonempty exceptional class. -/

namespace FJ.MaxDet.Band

variable {α β : Type} [DecidableEq α] {I K T : List α} {J : List β} {H : Matrix α β}
  {n : Rat}

def shearFactor (n m E : Rat) := 1-4*n⁻¹*n⁻¹*m+n⁻¹*n⁻¹*n⁻¹*E

theorem Split.shear_factor (t : Split I J H K T) (g : Shape I J H n)
    (z : det (normalizedGram J H) I ≠ 0) (v : 0 < K.length) :
    let a := shearFactor n T.length (FJ.MaxDet.energy T T (dev J H n))
    0 < a ∧ det (normalizedGram J H) I ≤ det (normalizedGram J H) T * a^K.length := by
  let C := fun x y => n⁻¹*signedRow J H x y
  let a := shearFactor n T.length (FJ.MaxDet.energy T T (dev J H n))
  have b : ∀ i ∈ K, normalizedGram J (shiftRows T H C) i i ≤ a := fun _ hi => t.shear_bound g hi
  have q : (T++K).Perm I := List.perm_append_comm.trans t.perm
  have w : det (normalizedGram J (shiftRows T H C)) (T++K) ≠ 0 := by
    rwa [normalized_shift (q.symm.nodup g.rows) g.cols (q.length_eq.trans g.equal),simultaneous_perm q]
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil K (by intro u; simp [u] at v)
  have f := (normalized_pd g.width_pos w).diagonal (normalized_symm J _) (List.mem_append_right T hi)
  have r := shift_bound g.rows g.cols g.width_pos g.equal t.perm z C (f := fun _ => a) b
  rw [prod_const] at r
  exact ⟨by have := b i hi; change 0 < a; grind,r⟩

theorem Split.ordinary_log (t : Split I J H K T) (g : Shape I J H n)
    (l : LogLE (det (normalizedGram J H) I)⁻¹ (cutoff n)) :
    LogLE (det (normalizedGram J H) T)
      (-(41/90)*n⁻¹*n⁻¹*FJ.MaxDet.energy T T (dev J H n)) := by
  have z := Rat.ne_of_gt (Rat.inv_pos.mp l.pos)
  have d := (t.nodup g).2.1
  have s := normalized_symm J H
  have e := (normalized_pd g.width_pos z).perm s
    (show I.Perm (T++K) from t.perm.symm.trans List.perm_append_comm)
  have b := t.bound g
  have v := g.small (.inl l)
  have w := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 8)
    (show 0 ≤ (K.length : Rat) from Rat.natCast_nonneg))
    (show 0 ≤ (T.length : Rat) from Rat.natCast_nonneg)
  have u := Rat.mul_le_mul_of_nonneg_left
    (show FJ.MaxDet.energy T T (dev J H n) ≤ 2*n/15*(2*n/15) by grind) (sq_nonneg n⁻¹)
  have r : FJ.MaxDet.energy T T (subM (normalizedGram J H) δ) =
      n⁻¹*n⁻¹*FJ.MaxDet.energy T T (dev J H n) := by
    change FJ.MaxDet.energy T T (normalizedError J H) = _
    rw [g.scaled,energy_scaled]
  have p := g.pos
  rw [show n⁻¹*n⁻¹*(2*n/15*(2*n/15)) = (2/15)*(2/15) by grind] at u
  have v₁ := (cube_control s.subId (by grind : (0 : Rat) ≤ 2/15)
    (show FJ.MaxDet.energy T T (subM (normalizedGram J H) δ) ≤ (2/15)*(2/15) by rw [r]; grind)).2
  have h := e.append_left.cubic_unit s d (fun i hi => g.correlation i (t.right hi))
  exact h.weaken (by rw [r] at v₁ ⊢; grind)

theorem Split.log_bound (t : Split I J H K T) (g : Shape I J H n)
    (l : LogLE (det (normalizedGram J H) I)⁻¹ (cutoff n)) (v : 0 < K.length) :
    let E := FJ.MaxDet.energy T T (dev J H n)
    let a := shearFactor n T.length E
    0 < a ∧ 0 ≤ -(41/90)*n⁻¹*n⁻¹*E + K.length*cubic (a-1) + cutoff n := by
  have z := Rat.inv_pos.mp l.pos
  obtain ⟨p,u⟩ := t.shear_factor g (Rat.ne_of_gt z) v
  exact ⟨p,(((t.ordinary_log g l).mul ((LogLE.cubic_pos p).pow K.length)).of_le z u).compare l⟩

end FJ.MaxDet.Band
