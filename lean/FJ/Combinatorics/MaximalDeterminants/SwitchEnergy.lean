import FJ.Combinatorics.MaximalDeterminants.SwitchPair

/-! Exact Gram energy in terms of changed entries and their pairwise interactions. -/

namespace FJ.MaxDet

variable {α β : Type} {I : List α} {J : List β} {H R : Matrix α β}

def crossGram (J : List β) (D H : Matrix α β) := mm J D (transpose H)

theorem switch_square (J : List β) (H R : Matrix α β) (i j : α) :
    let D := switchPart H R
    let B := crossGram J D H
    let C := crossGram J D R
    let Z := gram J D
    let X := subM (gram J R) (gram J H)
    X i j * X i j = 4*(B i j * B i j + B j i * B j i) +
      8*(C i j * C j i - 2*(Z i j * Z i j)) := by
  let D := switchPart H R
  let B := crossGram J D H
  let C := crossGram J D R
  let Z := gram J D
  let X := subM (gram J R) (gram J H)
  have f (i j : α) : C i j = B i j - 2 * Z i j := by
    unfold B C Z crossGram gram mm transpose
    rw [← mul_total,← total_sub]
    apply total_congr
    intro k _; unfold D switchPart; grind
  have g : X i j = 4*Z i j - 2*(B i j + B j i) := by
    unfold X B Z subM crossGram gram mm transpose
    rw [← total_sub,← total_add,← mul_total,← mul_total,← total_sub]
    apply total_congr
    intro k _; unfold D switchPart; grind
  change X i j * X i j = 4*(B i j*B i j+B j i*B j i) + 8*(C i j*C j i-2*(Z i j*Z i j))
  rw [g,f,f,show Z j i = Z i j from gram_symm _ _ _ _]
  grind

theorem interaction_sum (J : List β) (D R : Matrix α β) (i j : α) :
    total J (fun a => total J (fun b => interaction D R (i,a) (j,b))) =
      crossGram J D R i j * crossGram J D R j i - 2*(gram J D i j * gram J D i j) := by
  simp only [interaction,total_sub,mul_total J 2,
    mul_total J _ (fun b => D j b*R i b),mul_total J _ (fun b => D i b*D j b),total_mul]
  rfl

theorem switch_interactions (I : List α) (J : List β) (H R : Matrix α β) :
    let D := switchPart H R
    let C := crossGram J D R
    let Z := gram J D
    let K := switches I J H R
    total I (fun i => total I (fun j => C i j*C j i-2*(Z i j*Z i j))) =
      total K (fun p => total K (interaction D R p)) := by
  let D := switchPart H R
  have g : total (pairs I J) (fun p => total (pairs I J) (interaction D R p)) =
      total (switches I J H R) (fun p => total (switches I J H R) (interaction D R p)) := by
    rw [sum_switches (H := H) (R := R) (by
      intro p _ z; rw [total_congr (g := fun _ => 0) (by intro q _; unfold interaction D; rw [z]; grind),total_const,Rat.mul_zero])]
    apply total_congr
    intro p _
    exact sum_switches (H := H) (R := R) (by intro q _ z; unfold interaction D; rw [z]; grind)
  refine Eq.trans ?_ g
  simp only [total_pairs]
  apply total_congr
  intro i _
  rw [total_comm J I (fun a j => total J (fun b => interaction D R (i,a) (j,b)))]
  exact total_congr fun j _ => (interaction_sum J D R i j).symm

theorem switch_formula (I : List α) (J : List β) (H R : Matrix α β) :
    let D := switchPart H R
    let K := switches I J H R
    energy I I (subM (gram J R) (gram J H)) =
      8*energy I I (crossGram J D H)+8*total K (fun p => total K (interaction D R p)) := by
  let D := switchPart H R
  let B := crossGram J D H
  let f := fun i j => B i j * B i j
  have a : total I (fun i => total I (fun j => f j i)) = energy I I B :=
    (total_comm I I f).symm
  dsimp only
  rw [energy_sum,total_congr (fun i _ => total_congr (l := I) (fun j _ => switch_square J H R i j))]
  simp only [total_add,mul_total I 4,mul_total I 8]
  rw [switch_interactions I J H R]
  change 4*(energy I I B+total I (fun i => total I (fun j => f j i))) + _ = 8*energy I I B + _
  rw [a]; grind

theorem cross_energy [DecidableEq β] (e : J.Nodup) {t : Rat}
    (h : Orthogonal J I (transpose H) t) (D : Matrix α β) :
    energy I I (crossGram J D H) = t*energy I J D := by
  rw [energy_sum,energy_sum,← mul_total]
  apply total_congr
  intro i _
  have f : crossGram J D H i = mv J H (D i) := funext fun j => dot_comm J (D i) (H j)
  simp only [f]
  exact h.gain e (D i)

end FJ.MaxDet
