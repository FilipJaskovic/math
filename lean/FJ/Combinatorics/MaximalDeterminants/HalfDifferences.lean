import FJ.Combinatorics.MaximalDeterminants.ProjectionMinor

/-! Dividing selected row and column differences by two. -/

namespace FJ.MaxDet

variable {α β : Type} {I : List α} {i : α} {K : List β} {k : β}

def relativeRows (A : Matrix α β) (i : α) (s : α → Rat) : Matrix α β :=
  fun j l => s j * A j l + (s j-1)*A i l

def relativeBoth (A : Matrix α α) (i : α) (s : α → Rat) :=
  relativeRows (transpose (relativeRows A i s)) i s

theorem relative_det [DecidableEq α] (d : I.Nodup) (hi : i ∈ I) (A : Matrix α α)
    (s : α → Rat) (u : ∀ j ∈ I, s j ≠ 0) (v : s i = 1) :
    det (relativeRows A i s) I = prod I s * det A I := by
  let B : Matrix α α := fun j l => diag s j l + (s j-1)*δ i l
  have t : det B I = prod I s := by
    unfold B
    rw [det_diagonal_update d s (fun j => s j-1) (δ i) u,
      total_congr (g := fun j => δ i j*((s j-1)/s j)) (fun _ _ => Rat.mul_comm _ _),
      total_δ d hi (fun j => (s j-1)/s j),v]; grind
  have q : ∀ j ∈ I, ∀ l ∈ I, relativeRows A i s j l = mm I B A j l := by
    intro j hj l _
    unfold B relativeRows mm diag
    simp only [Rat.add_mul,Rat.mul_assoc,total_add,mul_total]
    rw [total_δ d hj (fun a => A a l),total_δ d hi (fun a => A a l)]
  rw [det,minor_congr q,← det,det_mm d,t]

theorem relative_both_det [DecidableEq α] (d : I.Nodup) (hi : i ∈ I) (A : Matrix α α)
    (s : α → Rat) (u : ∀ j ∈ I, s j ≠ 0) (v : s i = 1) :
    det (relativeBoth A i s) I = prod I s * (prod I s * det A I) := by
  rw [relativeBoth,relative_det d hi _ s u v,det_transpose,relative_det d hi A s u v]

theorem last_nodup (d : K.Nodup) : (lastIndex K).Nodup := by
  simp only [lastIndex,List.nodup_append]
  exact ⟨nodup_map (by simp) d,by simp,by simp⟩

@[simp] theorem last_some : some k ∈ lastIndex K ↔ k ∈ K := by simp [lastIndex]

variable [DecidableEq β]

def halfOther (k : β) : Option β → Rat
  | none => 1
  | some l => if l = k then 1 else 1/2

theorem half_product (d : (k::K).Nodup) :
    prod (lastIndex (k::K)) (halfOther k) = (1/2 : Rat)^K.length := by
  have f : ∀ j ∈ K, halfOther k (some j) = 1/2 := by
    intro j hj
    have r : j ≠ k := fun e => (List.nodup_cons.mp d).1 (e ▸ hj)
    simp [halfOther,r]
  rw [lastIndex,prod_append,prod_map,prod_cons,prod_congr f,prod_const]
  simp [halfOther,Rat.one_mul,Rat.mul_one]

theorem power_product (a b : Rat) (m : Nat) : (a*b)^m = a^m*b^m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Rat.pow_succ,Rat.pow_succ,Rat.pow_succ,ih]; grind

theorem power_inverse (a : Rat) (m : Nat) : (a⁻¹)^m = (a^m)⁻¹ := by
  induction m with
  | zero => simp; grind
  | succ m ih => rw [Rat.pow_succ,Rat.pow_succ,ih,Rat.inv_mul_rev,Rat.mul_comm]

theorem fringe_divided (d : (k::K).Nodup) (A : Matrix (Option β) (Option β)) :
    det (relativeBoth A (some k) (halfOther k)) (lastIndex (k::K)) =
      det A (lastIndex (k::K)) / (4:Rat)^K.length := by
  rw [relative_both_det (last_nodup d) (last_some.mpr (by simp)) A (halfOther k)
    (by rintro (_|j) _ <;> simp only [halfOther] <;> grind) (by simp [halfOther]),half_product d,
    ← Rat.mul_assoc,← power_product,show (1/2:Rat)*(1/2) = 4⁻¹ by grind,power_inverse,Rat.div_def,
    Rat.mul_comm]

end FJ.MaxDet
