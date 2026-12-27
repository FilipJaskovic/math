import FJ.Combinatorics.MaximalDeterminants.BandDegrees

/-! A signed three-index inequality from the two Gram matrices. -/

namespace FJ.MaxDet.Band

variable {α β : Type} {I : List α} {J : List β} {H : Matrix α β} {n : Rat}

theorem four_signs {a b c d : Rat} (ha : Sign a) (hb : Sign b) (hc : Sign c) (hd : Sign d) :
    AbsLe (a*c+b*c+b*d-a*d) 2 := by
  by_cases q : a = b
  · have := ha.mul hc
    unfold Sign at this; subst b; unfold AbsLe; grind
  have t : b = -a := by unfold Sign at ha hb; grind
  have := ha.mul hd
  unfold Sign at this; subst b; unfold AbsLe; grind

theorem signed_sum {f g h k : β → Rat} {r : β → Rat}
    (a : ∀ j ∈ J, AbsLe (f j+g j+h j-k j) (2*r j)) :
    AbsLe (total J f+total J g+total J h-total J k) (2*total J r) := by
  rw [← total_add,← total_add,← total_sub,← mul_total]
  exact AbsLe.total a

variable [DecidableEq α] [DecidableEq β]

def coupling (I : List α) (J : List β) (H : Matrix α β) (n : Rat) :=
  mm J (transport I J H n) (transpose H)

theorem Shape.entry_sum (g : Shape I J H n) {i : α} (hi : i ∈ I) (k : α) (a : Rat) :
    a * coupling I J H n i k =
      total J fun j => total J fun l =>
        a*(quarter I (transpose H) n j l*H i l*H k j) := by
  rw [coupling,mm,← mul_total]
  apply total_congr
  intro j hj
  rw [g.link hi hj,transport,mm,← total_mul,← mul_total]
  rfl

theorem Both.triangle_cut (g : Both I J H n) {i k l : α} (hi : i ∈ I) (hk : k ∈ I) (hl : l ∈ I)
    {a b : Rat} (u : Sign a) (v : Sign b) :
    let M := coupling I J H n
    AbsLe (a*M i k+a*b*M l k+b*M l i-M i i) (2*energy I I (quarter J H n)) := by
  dsimp only
  rw [show coupling I J H n i i = 1*coupling I J H n i i from (Rat.one_mul _).symm,
    g.entry_sum hi k,g.entry_sum hl k,g.entry_sum hl i,g.entry_sum hi i,← g.energy_dual,energy_sum]
  apply signed_sum
  intro j hj
  apply signed_sum
  intro t ht
  have f := four_signs (g.signs i hi t ht) (v.mul (g.signs l hl t ht))
    (u.mul (g.signs k hk j hj)) (g.signs i hi j hj)
  have e := int_abs (g.transposed.quarter_integral g.colU j hj t ht)
  have p := f.mul e
  refine Eq.mpr (congrArg (fun x => AbsLe x _) ?_) p
  grind

omit [DecidableEq β] in
theorem coupling_eq (g : Shape I J H n) (i : α) {j : α} (hj : j ∈ I) :
    coupling I J H n i j = n*quarter J H n i j+4*gram I (quarter J H n) i j :=
  g.conjugate i hj

end FJ.MaxDet.Band
