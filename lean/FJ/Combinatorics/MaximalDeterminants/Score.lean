import FJ.Combinatorics.MaximalDeterminants.SmallClasses

/-! The symmetric multiaffine objective for the reduced class-three kernel. -/

namespace FJ.MaxDet

def factor (x : Rat) := 1 + 4*x
def part (x : Rat) := x / factor x
def score (l : List Rat) := prod l factor * (1 - total l part)
def mass (l : List Rat) := total l id
def PositiveList (l : List Rat) := ∀ x ∈ l, 0 < x

def level (s : Rat) (k : Nat) :=
  (1 + 4 * (s / k)) ^ (k-1) * (1 + 4 * (s / k) - s)

@[simp] theorem mass_cons (x : Rat) (l : List Rat) : mass (x :: l) = x + mass l := rfl
@[simp] theorem mass_nil : mass [] = 0 := rfl
@[simp] theorem score_nil : score [] = 1 := by simp [score,Rat.sub_eq_add_neg,Rat.add_zero]

variable {x y s : Rat} {l t : List Rat}

theorem factor_pos (h : 0 < x) : 0 < factor x := by unfold factor; grind

theorem part_lt (h : 0 < x) : 4 * part x < 1 := by
  apply Rat.lt_of_mul_lt_mul_right (c := factor x) _ (Rat.le_of_lt (factor_pos h))
  rw [part, Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt (factor_pos h)),Rat.one_mul]
  unfold factor; grind

theorem prod_factor_pos (h : PositiveList l) : 0 < prod l factor :=
  prod_pos fun i hi => factor_pos (h i hi)

theorem score_perm (p : l.Perm t) : score l = score t := by
  unfold score; rw [prod_perm p,total_perm p]

theorem mass_perm (p : l.Perm t) : mass l = mass t := total_perm p _

theorem PositiveList.perm (h : PositiveList l) (p : l.Perm t) : PositiveList t :=
  fun i hi => h i (p.mem_iff.mpr hi)

theorem PositiveList.cons_iff : PositiveList (x::l) ↔ 0 < x ∧ PositiveList l := by
  simp [PositiveList]

theorem score_one (h : 0 < x) (t : List Rat) :
    score (x::t) = prod t factor * (1 - total t part + x*(3 - 4*total t part)) := by
  have e : factor x * part x = x := by
    rw [part,Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt (factor_pos h))]
  simp only [score,prod_cons,total_cons]
  have f : factor x = 1 + 4*x := rfl
  grind

theorem score_pair (hx : 0 < x) (hy : 0 < y) (t : List Rat) :
    score (x::y::t) = prod t factor *
      (1-total t part + (x+y)*(3-4*total t part) + 8*x*y*(1-2*total t part)) := by
  have e : factor y * part y = y := by
    rw [part,Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt (factor_pos hy))]
  rw [score_one hx,prod_cons,total_cons]
  have f : factor y = 1 + 4*y := rfl
  grind

theorem score_endpoint (hx : 0 < x) (hy : 0 < y) (h : PositiveList t)
    (b : 1 ≤ 2*total t part) : score (x::y::t) ≤ score ((x+y)::t) := by
  rw [score_pair hx hy,score_one (show 0 < x+y by grind)]
  apply Rat.mul_le_mul_of_nonneg_left _ (Rat.le_of_lt (prod_factor_pos h))
  have p := Rat.mul_nonneg (Rat.le_of_lt (Rat.mul_pos (show 0 < 8*x by grind) hy))
    (show 0 ≤ 2*total t part - 1 by grind)
  rw [show 8*x*y*(1-2*total t part) = -(8*x*y*(2*total t part-1)) by grind]
  grind

theorem score_balance {u : Rat} (hx : 0 < x) (hy : 0 < y) (h : PositiveList t)
    (b : 2*total t part < 1) (a : x < u) (c : u < y) :
    score (x::y::t) < score (u::(x+y-u)::t) := by
  rw [score_pair hx hy,score_pair (show 0 < u by grind) (show 0 < x+y-u by grind)]
  apply Rat.mul_lt_mul_of_pos_left _ (prod_factor_pos h)
  rw [show u+(x+y-u) = x+y by grind]
  have d := Rat.mul_pos (show 0 < u-x by grind) (show 0 < y-u by grind)
  have f : 8*x*y < 8*u*(x+y-u) := by
    rw [show 8*u*(x+y-u) = 8*x*y+8*((u-x)*(y-u)) by grind]
    grind
  exact Rat.add_lt_add_left.mpr
    (Rat.mul_lt_mul_of_pos_right f (show 0 < 1-2*total t part by grind))

theorem score_extend (hx : 0 < x) (h : PositiveList t) (b : 4*total t part < 3)
    {z : Rat} (e : x < z) : score (x::t) < score (z::t) := by
  rw [score_one hx,score_one (show 0 < z by grind)]
  exact Rat.mul_lt_mul_of_pos_left
    (Rat.add_lt_add_left.mpr (Rat.mul_lt_mul_of_pos_right e (by grind))) (prod_factor_pos h)

theorem score_uniform (h : PositiveList l) (s : Rat) (b : mass l = s)
    (p : 0 < l.length) (unif : ∀ x ∈ l, x = s / l.length) :
    score l = level s l.length := by
  let u := s / (l.length : Rat)
  have hu : 0 < u := by
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil l (by intro a; simp [a] at p)
    unfold u; rw [← unif i hi]; exact h i hi
  have te : total l part = (l.length : Rat) * part u :=
    (total_congr (fun i hi => congrArg part (unif i hi))).trans (total_const l (part u))
  have pe : prod l factor = (factor u) ^ l.length :=
    (prod_congr (fun i hi => congrArg factor (unif i hi))).trans (prod_const l (factor u))
  have fe : factor u * part u = u := by
    rw [part,Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt (factor_pos hu))]
  have ms : s = (l.length : Rat) * u := b.symm.trans
    ((total_congr (f := id) (g := fun _ => u) unif).trans (total_const l u))
  have fp : (factor u)^l.length = (factor u)^(l.length-1) * factor u :=
    (congrArg (fun n : Nat => (factor u)^n) (show l.length = l.length-1+1 by omega)).trans
      (Rat.pow_succ _ _)
  rw [score,te,pe,fp]
  change _ = (factor u)^(l.length-1)*(factor u-s)
  grind

theorem reduced_score {α : Type} [DecidableEq α] {I : List α} {w : α → Rat}
    {C : Matrix α α} (h : Valid w C I) (d : ∀ i ∈ I, C i i = 3)
    (e : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → C i j = -1) :
    weighted w C I = score (I.map w) := by
  rw [weighted_eq h.positive]
  have m : det (fun i j => δ i j + w i * C i j) I =
      det (fun i j => diag (fun k => factor (w k)) i j + w i * (-1)) I := by
    apply minor_congr
    intro i hi j hj
    unfold diag factor
    by_cases ne : i = j
    · subst j; rw [δ_self,d i hi]; grind
    rw [δ_zero ne,e i hi j hj ne]; grind
  rw [m,det_diagonal_update h.distinct (fun k => factor (w k)) w (fun _ => -1)
    (fun i hi => Rat.ne_of_gt (factor_pos (h.positive i hi)))]
  simp only [score,prod_map,total_map,part,total_mul]
  grind

end FJ.MaxDet
