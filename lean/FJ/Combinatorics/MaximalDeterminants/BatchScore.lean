import FJ.Combinatorics.MaximalDeterminants.Independent

/-! A rational version of majority decoding. A batch that misses the
interval of radius 3/8 incurs a factor 16. -/

namespace FJ.MaxDet.Recovery

variable {α : Type} {q t u x y : Rat}

def miss (q t x : Rat) : Rat :=
  if -(3*q/8) ≤ t+q*x ∧ t+q*x ≤ 3*q/8 then 1 else 16

theorem miss_pos (q t x : Rat) : 0 < miss q t x := by unfold miss; split <;> decide

theorem miss_far (p : 0 < q) (e : AbsLe (u+q*x) (q/4))
    (h : ¬AbsLe (t+q*x) (3*q/8)) : q*q ≤ 64*((t-u)*(t-u)) := by
  unfold AbsLe at e h
  by_cases a : t-u < 0
  · have s : q ≤ 8*(u-t) := by grind
    have := mul_mono (Rat.le_of_lt p) (Rat.le_of_lt p) s s
    grind
  have s : q ≤ 8*(t-u) := by grind
  have := mul_mono (Rat.le_of_lt p) (Rat.le_of_lt p) s s
  grind

theorem miss_bound (p : 0 < q) (e : AbsLe (u+q*x) (q/4)) (t : Rat) :
    (q*q)*miss q t x ≤ q*q+960*((t-u)*(t-u)) := by
  unfold miss
  split
  · have := sq_nonneg (t-u); grind
  have := miss_far (t := t) p e (by assumption)
  grind

theorem miss_separate (p : 0 < q) (a : Integral x) (b : Integral y) (d : x ≠ y) (t : Rat) :
    16 ≤ miss q t x * miss q t y := by
  have f : 1 ≤ x-y ∨ x-y ≤ -1 := by
    rcases a with ⟨i,rfl⟩
    rcases b with ⟨j,rfl⟩
    have e : i ≠ j := by grind
    rw [← Rat.intCast_sub]
    rcases Int.lt_or_gt_of_ne e with lt|lt
    · exact .inr (by simpa using Rat.intCast_le_intCast.mpr (show i-j ≤ -1 by omega))
    exact .inl (by simpa using Rat.intCast_le_intCast.mpr (show 1 ≤ i-j by omega))
  unfold miss
  split <;> split
  · rcases f with w|w <;> have := Rat.mul_le_mul_of_nonneg_left w (Rat.le_of_lt p) <;> grind
  all_goals grind

def scoreOf (q : Rat) (L : List α) (f : α → Rat) (x : Rat) :=
  prod L (fun i => miss q (f i) x)

theorem score_separate (p : 0 < q) (a : Integral x) (b : Integral y) (d : x ≠ y)
    (L : List α) (f : α → Rat) :
    (4 : Rat)^L.length * (4 : Rat)^L.length ≤ scoreOf q L f x * scoreOf q L f y := by
  induction L with
  | nil => simp [scoreOf]
  | cons i L ih =>
    have t := mul_mono (by decide) (sq_nonneg _) (miss_separate p a b d (f i)) ih
    rw [List.length_cons,Rat.pow_succ]
    unfold scoreOf at *
    rw [prod_cons,prod_cons]
    grind

def accepts (q : Rat) (L : List α) (f : α → Rat) (x : Rat) :=
  Integral x ∧ scoreOf q L f x < (4 : Rat)^L.length

noncomputable def decode (q : Rat) (L : List α) (f : α → Rat) : Rat := by
  classical
  exact if h : ∃ x, accepts q L f x then Classical.choose h else 0

theorem decode_eq (p : 0 < q) {L : List α} {f : α → Rat} (h : accepts q L f x) :
    decode q L f = x := by
  have t := show ∃ x, accepts q L f x from ⟨x,h⟩
  rw [decode,dif_pos t]
  let y := Classical.choose t
  have a : accepts q L f y := Classical.choose_spec t
  by_cases d : y = x
  · exact d
  have v := score_separate p a.1 h.1 d L f
  have z : 0 < scoreOf q L f y := prod_pos fun _ _ => miss_pos _ _ _
  have s := Rat.mul_lt_mul_of_pos_left h.2 z
  have r := Rat.mul_lt_mul_of_pos_right a.2 (Rat.pow_pos (n := L.length) (show (0 : Rat) < 4 by decide))
  change y = x; grind

end FJ.MaxDet.Recovery
