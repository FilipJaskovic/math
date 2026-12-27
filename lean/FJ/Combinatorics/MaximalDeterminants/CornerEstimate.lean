import FJ.Combinatorics.MaximalDeterminants.Entrywise
import FJ.Combinatorics.MaximalDeterminants.Retained

/-! Quantitative estimates for a rectangular corner, including an explicit
remainder for arbitrary regular Barba matrices. -/

namespace FJ.MaxDet

variable {α β : Type}

def eraseCorner [DecidableEq α] [DecidableEq β] (A : Matrix α β)
    (K : List α) (L : List β) := fun i j => if i ∈ K ∧ j ∈ L then 0 else A i j

def cornerSum (K : List α) (L : List β) (A : Matrix α β) := total K fun i => total L (A i)

def area (K : List α) (L : List β) : Rat := K.length*L.length

variable {I K : List α} {J L : List β} {A : Matrix α β} {B : Matrix β α} {a s c : Rat}

theorem corner_trace (h : Signs A K L) (a s : Rat) :
    tr L (fun i j => -mm K (regularInverse A a s) A i j) =
      -(area K L - cornerSum K L A / s)/a := by
  let g := fun j i => (-1/a) + A i j * (1/s/a)
  have f (j : β) (hj : j ∈ L) :
      -mm K (regularInverse A a s) A j j = total K (g j) := by
    rw [mm,show -total K (fun i => regularInverse A a s j i*A i j) =
      (-1)*total K (fun i => regularInverse A a s j i*A i j) by grind,← mul_total]
    apply total_congr
    intro i hi
    have := (h i hi j hj).square
    unfold g regularInverse; grind
  rw [tr,total_congr f,total_comm L K g]
  simp only [g,total_add,total_const,total_mul,area,cornerSum]
  grind

theorem inverse_cell (h : Sign a) {w : Rat} (p : 0 < w) (t : 0 < s) :
    AbsLe ((a-1/s)/w) ((1+1/s)/w) :=
  (h.absLe.sub (.self (Rat.le_of_lt (div_pos (by decide) t)))).div p

variable [DecidableEq α] [DecidableEq β]

theorem Inverse.corner_bound (h : Inverse I J A B) (d : I.Nodup) (e : J.Nodup)
    (len : I.length = J.length) (dk : K.Nodup) (dl : L.Nodup) (rk : K ⊆ I) (cl : L ⊆ J)
    (g : Signs A K L) (f : ∀ j ∈ L, ∀ i ∈ K, AbsLe (B j i) c) (small : area K L * c < 1) :
    ∃ r : Rat, minor (eraseCorner A K L) I J = minor A I J * r ∧ 1-area K L*c ≤ r ∧
      AbsLe (r - (1+tr L (fun i j => -mm K B A i j))) (detRemainder (area K L*c)) := by
  let E := fun i j => -mm K B A i j
  let u := fun _ : β => (K.length : Rat)*c
  let v := fun _ : β => (1 : Rat)
  have t : dot L u v = area K L*c := by
    unfold u v dot area; rw [total_const]; grind
  have b (j : β) (hj : j ∈ L) (l : β) (hl : l ∈ L) : AbsLe (E j l) (u j*v l) := by
    have z := (AbsLe.mm (f j hj) (fun i hi => (g i hi l hl).absLe)).neg
    simp only [Rat.mul_one] at z
    unfold E u v; rwa [Rat.mul_one]
  have z := determinant_envelope dl b (by rwa [t])
  rw [t] at z
  refine ⟨det (addId E) L,?_,z⟩
  unfold eraseCorner; rw [h.zero_corner d e len dk dl rk cl]
  apply congrArg (minor A I J * ·)
  exact minor_congr fun _ _ _ _ => by unfold addId addM E; grind

theorem RankOneGram.corner_bound (h : RankOneGram I J A a) (p : 0 < a) (t : 0 < s)
    (f : ∀ i ∈ I, rowSum J A i = s) (d : I.Nodup) (e : J.Nodup)
    (len : I.length = J.length) (dk : K.Nodup) (dl : L.Nodup) (rk : K ⊆ I) (cl : L ⊆ J)
    (g : Signs A I J) (small : area K L * ((1+1/s)/a) < 1) :
    let b := area K L*((1+1/s)/a)
    ∃ r : Rat, minor (eraseCorner A K L) I J = minor A I J * r ∧ 1-b ≤ r ∧
      AbsLe (r - (1-(area K L-cornerSum K L A/s)/a)) (detRemainder b) := by
  have v : Signs A K L := fun i hi j hj => g i (rk hi) j (cl hj)
  have z := (h.inverse (Rat.ne_of_gt p) (Rat.ne_of_gt t) f).corner_bound d e len dk dl rk cl
    v (fun j hj i hi => inverse_cell (v i hi j hj) p t) small
  rw [corner_trace v] at z
  rw [show -(area K L-cornerSum K L A/s)/a = -((area K L-cornerSum K L A/s)/a) by grind,
    ← Rat.sub_eq_add_neg] at z
  exact z

end FJ.MaxDet
