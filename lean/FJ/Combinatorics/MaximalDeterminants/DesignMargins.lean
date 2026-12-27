import FJ.Combinatorics.MaximalDeterminants.BarbaDesign

/-! The two Gram matrices, margins, line products and determinant of the design. -/

namespace FJ.MaxDet

variable {α β : Type}

theorem RankOneGram.dual [DecidableEq α] [DecidableEq β] {I : List α} {J : List β}
    {A : Matrix α β} {a s : Rat} (h : RankOneGram I J A a) (d : I.Nodup) (e : J.Nodup)
    (len : I.length = J.length) (ha : a ≠ 0) (hs : s ≠ 0)
    (f : ∀ i ∈ I, rowSum J A i = s) (diag : ∀ j ∈ J, gram I (transpose A) j j = a+1) :
    RankOneGram J I (transpose A) a ∧ ∀ j ∈ J, colSum I A j = s := by
  have inv := (h.inverse ha hs f).symm d e len
  have step (i : β) (hi : i ∈ J) (j : β) (hj : j ∈ J) :
      gram I (transpose A) i j - (1/s)*colSum I A j = a*δ i j := by
    have z := inv i hi j hj
    rw [mm,total_congr (g := fun l => (A l i*A l j - (1/s)*A l j)*a⁻¹)
        (fun l _ => by unfold regularInverse; rw [Rat.div_def]; grind),
      total_mul,total_sub,mul_total] at z
    unfold gram mm transpose colSum rowSum; unfold transpose
    grind
  have g : ∀ j ∈ J, colSum I A j = s := by
    intro j hj
    have z := step j hj j hj
    rw [diag j hj,δ_self] at z
    grind
  refine ⟨?_,g⟩
  intro i hi j hj
  have z := step i hi j hj
  rw [g j hj] at z
  grind

theorem odd_negatives {I : List α} {x : α → Rat} {t : Int} (s : ∀ i ∈ I, Sign (x i))
    (h : total I x = I.length-2*(2*(t : Rat)+1)) : prod I x = -1 := by
  rcases prod_sign s with e|e
  · have u : prod I (fun _ => 1) = 1 := by
      clear s h e; induction I <;> simp only [prod_nil,prod_cons,Rat.one_mul] <;> grind
    obtain ⟨z,g⟩ := (signs_mod_four s (y := fun _ => 1) (fun _ _ => .inl rfl)).mp (e.trans u.symm)
    rw [total_const,Rat.mul_one,h] at g
    have f : (4 : Int)*(z+t) = -2 := by
      apply Rat.intCast_inj.mp
      rw [Rat.intCast_mul,Rat.intCast_add,Rat.intCast_neg,Rat.intCast_ofNat,Rat.intCast_ofNat]
      grind
    omega
  · exact e

namespace Design

variable [DecidableEq α] {I : List α} {B : Matrix α α}

theorem design_dual (h : SkewCore I B) (d : I.Nodup) (p : 0 < I.length) :
    RankOneGram (columns I) (rows I) (transpose (matrix B)) (2*I.length*(I.length+1)) ∧
    ∀ j ∈ columns I, colSum (rows I) (matrix B) j = 2*I.length+1 := by
  have a := Rat.natCast_pos.mpr p
  apply (design_gram h d).dual (row_unique d) (col_unique d)
    ((row_count I).trans (col_count I).symm) (Rat.ne_of_gt
    (Rat.mul_pos (Rat.mul_pos (by decide) a) (by grind))) (by grind) (margin h d)
  intro j hj
  rw [(signs h).transposed.diag hj,row_count]
  simp only [order,Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat]

omit [DecidableEq α] in
theorem line_product {J : List β} {x : β → Rat} (s : ∀ j ∈ J, Sign (x j))
    (l : J.length = order I.length) (o : I.length%2 = 1)
    (g : total J x = 2*I.length+1) : prod J x = -1 := by
  have z : (I.length : Rat) = 2*((I.length/2 : Nat) : Rat)+1 := by
    rw [← Rat.natCast_ofNat (a := 2),← Rat.natCast_mul,← Rat.natCast_ofNat (a := 1),
      ← Rat.natCast_add]
    exact congrArg (fun n : Nat => (n : Rat)) (show I.length = 2*(I.length/2)+1 by omega)
  apply odd_negatives (t := 2*(I.length/2 : Nat)*((I.length/2 : Nat)+1 : Int)) s
  rw [g,l]
  simp only [order,Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat,Rat.intCast_add,
    Rat.intCast_mul,Rat.intCast_ofNat,Rat.intCast_natCast]
  grind

theorem full_products (h : SkewCore I B) (d : I.Nodup) (o : I.length%2 = 1) :
    (∀ i ∈ rows I, rowSign (columns I) (matrix B) i = -1) ∧
    ∀ j ∈ columns I, rowSign (rows I) (transpose (matrix B)) j = -1 := by
  have a := (design_dual h d (by omega)).2
  exact ⟨fun i hi => line_product ((signs h) i hi) (col_count I) o (margin h d i hi),
    fun j hj => line_product ((signs h).transposed j hj) (row_count I) o (a j hj)⟩

theorem design_det (h : SkewCore I B) (d : I.Nodup) (p : 0 < I.length) :
    let a := 2*(I.length : Rat)*(I.length+1)
    let v := order I.length
    minor (matrix B) (rows I) (columns I)*minor (matrix B) (rows I) (columns I) =
      a^v*(1+(v : Rat)/a) := by
  have z := Rat.natCast_pos.mpr p
  rw [(design_gram h d).det_sq (row_unique d) (col_unique d)
    ((row_count I).trans (col_count I).symm) (Rat.ne_of_gt
    (Rat.mul_pos (Rat.mul_pos (by decide) z) (by grind))),row_count]
  dsimp; simp only [Rat.div_def,Rat.one_mul]

end Design
end FJ.MaxDet
