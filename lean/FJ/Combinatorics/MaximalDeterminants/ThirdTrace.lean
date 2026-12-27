import FJ.Combinatorics.MaximalDeterminants.LogCubic

/-! The cubic trace and rank-one updates. -/

namespace FJ.MaxDet

variable {α : Type} {A B C : Matrix α α} {I : List α}

def tripleTrace (I : List α) (A B C : Matrix α α) := tr I (mm I A (mm I B C))
def trCube (I : List α) (A : Matrix α α) := tripleTrace I A A A

theorem triple_cycle (I : List α) (A B C : Matrix α α) :
    tripleTrace I A B C = tripleTrace I B C A := by
  rw [tripleTrace,tr_mm,mm_assoc]; rfl

theorem triple_entries (I : List α) (A B C : Matrix α α) :
    tripleTrace I A B C = total I fun i => total I fun j => total I fun k =>
      A i j*B j k*C k i := by
  unfold tripleTrace tr mm
  simp only [Rat.mul_assoc,mul_total]

theorem triple_sub (I : List α) (A B C D : Matrix α α) :
    tripleTrace I (subM A B) C D = tripleTrace I A C D - tripleTrace I B C D := by
  unfold tripleTrace subM
  rw [mm_sub_left]
  exact tr_sub _ _ _

theorem cube_difference (I : List α) (A B : Matrix α α) :
    trCube I (subM A B) = trCube I A - 3*tripleTrace I B A A +
      3*tripleTrace I A B B - trCube I B := by
  unfold trCube
  rw [triple_sub,triple_cycle I A,triple_cycle I B,triple_sub,triple_sub,
      triple_cycle I A (subM A B),triple_cycle I B (subM A B),
      triple_cycle I A (subM A B),triple_cycle I B (subM A B)]
  simp only [triple_sub]
  have f := triple_cycle I A A B
  have g := triple_cycle I A B A
  have h := triple_cycle I B A B
  have k := triple_cycle I B B A
  grind

theorem triple_spike (I : List α) (x : α → Rat) (p : Rat) (A B : Matrix α α) :
    tripleTrace I (spike x x p) A B =
    p⁻¹*dot I (mv I (transpose A) x) (mv I B x) := by
  rw [triple_cycle,triple_cycle,triple_entries]
  simp only [spike,transpose,mv,dot,← mul_total,← total_mul]
  apply total_congr
  intro i _
  apply total_congr
  intro j _
  apply total_congr
  intro k _
  grind

theorem mv_spike (I : List α) (x : α → Rat) (p : Rat) :
    mv I (spike x x p) x = fun i => p⁻¹*dot I x x*x i := by
  funext i
  simp only [mv,dot,spike,Rat.mul_assoc,mul_total]
  grind

theorem symmetric_spike (x : α → Rat) (p : Rat) : Symmetric (spike x x p) := by
  intro i j; unfold spike; grind

theorem Symmetric.transposed (h : Symmetric A) : transpose A = A :=
  funext fun _ => funext fun _ => h _ _

theorem cube_spike (I : List α) (x : α → Rat) (p : Rat) :
    trCube I (spike x x p) = (p⁻¹*dot I x x)^3 := by
  rw [trCube,triple_spike,(symmetric_spike x p).transposed,mv_spike,dot_smul,
    dot_comm I x (fun i => p⁻¹*dot I x x*x i),dot_smul]
  grind

theorem cube_remove (I : List α) (x : α → Rat) (p : Rat) (h : Symmetric A) :
    let w := p⁻¹*dot I x x
    let y := mv I A x
    trCube I (subM A (spike x x p)) =
      trCube I A - 3*(p⁻¹*dot I y y) + 3*(p⁻¹*w*dot I y x) - w^3 := by
  rw [cube_difference,triple_spike,h.transposed,triple_cycle I A,triple_spike,
    (symmetric_spike x p).transposed,mv_spike,dot_smul,dot_comm I x (mv I A x),cube_spike]
  dsimp only; grind

theorem inner_spike (I : List α) (A : Matrix α α) (x : α → Rat) (p : Rat) :
    innerM I I A (spike x x p) = p⁻¹*dot I (mv I A x) x := by
  simp only [inner_sum,spike,dot,mv,← mul_total,← total_mul]
  apply total_congr
  intro i _
  apply total_congr
  intro j _
  grind

end FJ.MaxDet
