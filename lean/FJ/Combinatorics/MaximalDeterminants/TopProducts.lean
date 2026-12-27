import FJ.Combinatorics.MaximalDeterminants.EvenGroups

/-! Taking the ratio at two top rows detects the parity of the number
of copies of each index. -/

namespace FJ.MaxDet.Design

variable {α : Type} [DecidableEq α] {I : List α} {B : Matrix α α} {s : Rat}
  {T : List (Item α)} {x y z j : α}

def localOdd (I : List α) (T : List (Item α)) (j : α) :=
  I.filter fun x => decide ((slice (slice T block (some x)) indexOf j).length%2 = 1)

def rowRatio (B : Matrix α α) (y z x : α) := signCore B x y * signCore B x z

theorem finite_ratio (h : SkewCore I B) (hx : x ∈ I) (hj : j ∈ I)
    (hy : y ∈ I) (hz : z ∈ I) {v : Item α} (e : block v = some x) (t : indexOf v ∈ I) :
    topValue B j y v * topValue B j z v =
      rowRatio B y z x * (if indexOf v = j then rowRatio B y z x else 1) := by
  obtain ⟨b,w,i⟩ := v
  change w = some x at e
  subst w
  simp only [topValue,upper,indexOf,rowRatio]
  by_cases q : i = j
  · subst i
    have := (core_signs h x hx y hy).square
    have := (core_signs h x hx z hz).square
    rw [skew_diag h hj,δ_self]
    grind
  have := (h.off i t j hj q).square
  rw [δ_zero q]
  grind

theorem Selection.local_ratio (a : Selection I B T s) (h : SkewCore I B)
    (hx : x ∈ I) (hj : j ∈ I) (hy : y ∈ I) (hz : z ∈ I)
    (m : (slice T block (some x)).length%2 = 0) :
    prod (slice T block (some x)) (fun v => topValue B j y v * topValue B j z v) =
      if (slice (slice T block (some x)) indexOf j).length%2 = 1 then rowRatio B y z x else 1 := by
  let G := slice T block (some x)
  let r := rowRatio B y z x
  have p : Sign r := (core_signs h x hx y hy).mul (core_signs h x hx z hz)
  have f (v : Item α) (hv : v ∈ G) :
      topValue B j y v * topValue B j z v = r * (if indexOf v = j then r else 1) :=
    finite_ratio h hx hj hy hz (mem_slice.mp hv).2 (a.inside _ (mem_slice.mp hv).1).2
  have u : prod G (fun v => if indexOf v = j then r else 1) = r^(slice G indexOf j).length := by
    rw [← prod_const _ r,slice,prod_filter]; simp only [decide_eq_true_eq]
  rw [prod_congr f,prod_times G (fun _ => r) (fun v => if indexOf v = j then r else 1),
    prod_const,p.even_pow m,Rat.one_mul,u]
  split
  · exact p.odd_pow (by assumption)
  · exact p.even_pow (by unfold G; omega)

theorem Selection.ratio (a : Selection I B T s) (h : SkewCore I B) (d : I.Nodup)
    (hj : j ∈ I) (hy : y ∈ I) (hz : z ∈ I)
    (m : ∀ i ∈ I, (slice T block (some i)).length%2 = 0) :
    prod (localOdd I T j) (rowRatio B y z) =
      prod (slice T block none) (fun v => rowRatio B y z (indexOf v)) := by
  have p : Sign (prod T (topValue B j z)) := prod_sign fun v hv =>
    upper_sign h _ (mem_pairs.mpr ⟨hj,hz⟩) _ (mem_pairs.mpr (a.inside v hv))
  have g : prod T (fun v => topValue B j y v * topValue B j z v) = 1 := by
    rw [prod_times,a.top j hj y hy z hz,p.square]
  rw [parts_prod (extend_unique d) a.uniq (fun v hv => (a.inside v hv).1),extend,prod_cons,prod_map] at g
  have r (v : Item α) (hv : v ∈ slice T block none) :
      topValue B j y v * topValue B j z v = rowRatio B y z (indexOf v) := by
    obtain ⟨b,w,i⟩ := v
    have e : w = none := (mem_slice.mp hv).2
    subst w
    simp only [topValue,upper,rowRatio,indexOf]; grind
  have q (x : α) (hx : x ∈ I) : Sign (rowRatio B y z x) :=
    (core_signs h x hx y hy).mul (core_signs h x hx z hz)
  have l : Sign (prod (slice T block none) (fun v => rowRatio B y z (indexOf v))) :=
    prod_sign fun _ hv => q _ (a.inside _ (mem_slice.mp hv).1).2
  have t : Sign (prod (localOdd I T j) (rowRatio B y z)) :=
    prod_sign fun _ hx => q _ (List.mem_filter.mp hx).1
  apply Eq.symm
  apply (signs_same l t).mp
  rw [prod_congr r,prod_congr (fun _ hx => a.local_ratio h hx hj hy hz (m _ hx))] at g
  rw [localOdd,prod_filter]; simp only [decide_eq_true_eq]
  exact g

end FJ.MaxDet.Design
