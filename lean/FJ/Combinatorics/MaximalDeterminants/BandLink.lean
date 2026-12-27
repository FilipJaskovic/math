import FJ.Combinatorics.MaximalDeterminants.BandLattice

/-! The two quarter-scaled errors satisfy AH = HB. -/

namespace FJ.MaxDet.Band

variable {α β : Type} {I : List α} {J : List β} {H : Matrix α β} {n : Rat}

structure Both (I : List α) (J : List β) (H : Matrix α β) (n : Rat) : Prop extends Shape I J H n where
  rowU : Uniform I J H
  colU : Uniform J I (transpose H)

theorem Both.transposed (g : Both I J H n) : Both J I (transpose H) n :=
  ⟨g.toShape.transposed,g.colU,g.rowU⟩

def rowCost (I : List β) (A : Matrix α β) (i : α) := dot I (A i) (A i)

theorem cost_nonneg (I : List α) (A : Matrix α α) (i : α) : 0 ≤ rowCost I A i :=
  dot_nonneg _ _

theorem cost_sum (I : List α) (A : Matrix α α) :
    total I (rowCost I A) = energy I I A := rfl

variable [DecidableEq α]

def transport (I : List α) (J : List β) (H : Matrix α β) (n : Rat) :=
  mm I (quarter J H n) H

theorem Shape.expand_transport (g : Shape I J H n) {i : α} (hi : i ∈ I) (j : β) :
    transport I J H n i j = (mm I (gram J H) H i j-n*H i j)/4 := by
  have e : mm I (diag fun _ => n) H i j = n*H i j := by
    unfold mm diag
    simp only [Rat.mul_assoc,mul_total,total_δ g.rows hi (fun k => H k j)]
  rw [← e,transport]
  unfold quarter dev subM mm
  rw [← total_sub,Rat.div_def,← total_mul]
  exact total_congr fun _ _ => by grind

theorem Shape.gram_decomp (_g : Shape I J H n) (i j : α) :
    gram J H i j = n*δ i j + 4*quarter J H n i j := by
  unfold quarter dev subM diag
  grind

theorem Shape.conjugate (g : Shape I J H n) (i : α) {k : α} (hk : k ∈ I) :
    mm J (transport I J H n) (transpose H) i k =
      n*quarter J H n i k + 4*gram I (quarter J H n) i k := by
  let A := quarter J H n
  rw [transport,mm_assoc]
  have e (l : α) (_ : l ∈ I) : A i l * gram J H l k =
      n*(δ k l * A i l) + 4*(A i l*A k l) := by
    rw [g.gram_decomp,δ_symm l k,quarter_symm J H n l k]
    unfold A; grind
  change total I (fun l => A i l * gram J H l k) = _
  rw [total_congr e,total_add,mul_total,mul_total,total_δ g.rows hk]
  rfl

theorem Shape.gain_row (g : Shape I J H n) (i : α) :
    let A := quarter J H n
    rowCost J (transport I J H n) i = n*rowCost I A i + 4*form I A (A i) := by
  let A := quarter J H n
  have e : transport I J H n i = mv I (transpose H) (A i) := by
    funext j; exact dot_comm I (A i) (transpose H j)
  rw [rowCost,e,show dot J (mv I (transpose H) (A i)) (mv I (transpose H) (A i))
      = gain I J H (A i) from rfl,← form_gram]
  have f (k : α) (hk : k ∈ I) : mv I (gram J H) (A i) k =
      n*A i k + 4*mv I A (A i) k := by
    rw [mv,dot,total_congr (g := fun j => n*(δ k j*A i j)+4*(A k j*A i j))
      (fun j _ => by rw [g.gram_decomp]; unfold A; grind),
      total_add,mul_total,mul_total,total_δ g.rows hk]
    rfl
  rw [form,dot_congr f (y := A i) (fun _ _ => rfl),dot_add,dot_smul,dot_smul]
  rfl

theorem Shape.transport_energy (g : Shape I J H n) :
    energy I J (transport I J H n) = n*energy I I (quarter J H n) + 4*trCube I (quarter J H n) := by
  have f := total_congr (l := I) (fun i _ => g.gain_row i)
  rw [total_add,mul_total,mul_total,cost_sum,← cube_lines (quarter_symm J H n)] at f
  exact f

variable [DecidableEq β]

theorem Shape.link (g : Shape I J H n) {i : α} {j : β} (hi : i ∈ I) (hj : j ∈ J) :
    transport I J H n i j = transport J I (transpose H) n j i := by
  rw [g.expand_transport hi,g.transposed.expand_transport hj]
  have e : mm I (gram J H) H = transpose (mm J (gram I (transpose H)) (transpose H)) := by
    rw [mm_transpose,Symmetric.transposed (gram_symm I (transpose H)),gram,mm_assoc]
    rfl
  rw [e]; rfl

theorem Shape.energy_dual (g : Shape I J H n) :
    energy J J (quarter I (transpose H) n) = energy I I (quarter J H n) := by
  have t := g.transpose_Q
  rw [quarter_energy,quarter_energy] at t
  grind

end FJ.MaxDet.Band
