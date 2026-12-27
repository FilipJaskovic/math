import FJ.Combinatorics.MaximalDeterminants.ThirdTrace
import FJ.Combinatorics.MaximalDeterminants.Correlation

/-! The cubic trace potential decreases by at least the contribution
of the scalar pivot. The error is a sum of squares. -/

namespace FJ.MaxDet

variable {α : Type} {A : Matrix α α} {I : List α}

theorem cube_cons (s : Symmetric A) (i : α) (I : List α) :
    trCube (i::I) A = trCube I A + A i i ^ 3 +
      3*A i i*dot I (A i) (A i) + 3*dot I (mv I A (A i)) (A i) := by
  have f : total I (fun j => total I (fun k => A i j * A j k * A k i)) =
      dot I (mv I A (A i)) (A i) := by
    simp only [dot,mv,← total_mul]
    apply total_congr
    intro j _
    apply total_congr
    intro k _
    rw [s k i]; grind
  have g : total I (fun j => total I (fun k => A j i * A i k * A k j)) =
      dot I (mv I A (A i)) (A i) := by
    refine Eq.trans ?_ f
    apply total_congr
    intro j _
    apply total_congr
    intro k _
    rw [s j i,s i k,s k j]; grind
  have h : total I (fun j => total I (fun k => A j k * A k i * A i j)) =
      dot I (mv I A (A i)) (A i) := by
    refine Eq.trans ?_ f
    exact total_congr fun _ _ => total_congr fun _ _ => by grind
  have u : total I (fun j => A i i * A i j * A j i) = A i i*dot I (A i) (A i) := by
    rw [dot,← mul_total]
    exact total_congr fun j _ => by rw [s j i]; grind
  have v : total I (fun j => A i j * A j i * A i i) = A i i*dot I (A i) (A i) :=
    (total_congr fun j _ => show A i j * A j i * A i i = A i i * A i j * A j i by grind).trans u
  have w : total I (fun j => A j i * A i i * A i j) = A i i*dot I (A i) (A i) :=
    (total_congr fun j _ => show A j i * A i i * A i j = A i i * A i j * A j i by grind).trans u
  simp only [trCube,triple_entries,total_cons,total_add,f,g,h,u,v,w]
  grind

def cubicTrace (I : List α) (A : Matrix α α) := tr I A-energy I I A/2+trCube I A/3

theorem cube_drop_identity (s : Symmetric A) (i : α) (I : List α) (p : 0 < 1+A i i) :
    let a := A i i
    let x := A i
    let z := (1+a)⁻¹
    let w := z*dot I x x
    let y := fun j => mv I A x j+((a-w)/2)*x j
    cubicTrace (i::I) A - cubic a - cubicTrace I (subM A (spike x x (1+a))) =
      z*dot I y y + w*((3*a+w)*(3*a+w)/12) + w*w/2 := by
  intro a x z w y
  have e : transpose A i = A i := by rw [s.transposed]
  have f : dot I y y = dot I (mv I A x) (mv I A x) + (a-w)*dot I (mv I A x) x
      + ((a-w)/2)*((a-w)/2)*dot I x x := by
    unfold y
    rw [dot_add,dot_comm I (mv I A x),dot_add,dot_smul,dot_smul,
      dot_comm I x (fun j => mv I A x j + (a-w)/2*x j),dot_add,dot_smul,
      dot_comm I x (mv I A x)]
    grind
  rw [cubicTrace,cubicTrace,show tr (i::I) A = A i i + tr I A from rfl,energy_cons,e,
    cube_cons s,tr_sub,spike_trace,energy_sub,inner_spike,spike_energy,cube_remove I x _ s,f]
  unfold w z a x cubic
  grind

theorem cube_drop (s : Symmetric A) (i : α) (I : List α) (p : 0 < 1+A i i) :
    let a := A i i
    let x := A i
    let w := (1+a)⁻¹*dot I x x
    cubic a + cubicTrace I (subM A (spike x x (1+a))) + w*w/2 ≤ cubicTrace (i::I) A := by
  intro a x w
  have e := cube_drop_identity s i I p
  let y := fun j => mv I A x j+((a-w)/2)*x j
  have b := Rat.le_of_lt (Rat.inv_pos.mpr p)
  have f := Rat.mul_nonneg b (dot_nonneg I y)
  have g : 0 ≤ w := Rat.mul_nonneg b (dot_nonneg I x)
  have z := Rat.mul_nonneg g (sq_nonneg (3*a+w))
  dsimp only at e
  unfold y w a x at *
  grind

end FJ.MaxDet
