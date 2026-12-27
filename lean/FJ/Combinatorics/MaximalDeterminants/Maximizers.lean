import FJ.Combinatorics.MaximalDeterminants.Levels

/-! Equality in the reduced determinant bound. A zero pair coefficient
cannot occur at a maximum, even with repeated weights. -/

namespace FJ.MaxDet

variable {l t : List Rat} {s x y z u B : Rat}

theorem part_strict (hx : 0 < x) (h : x < y) : part x < part y := by
  have hy : 0 < y := by grind
  have a := factor_pos hx
  have b := factor_pos hy
  rw [part,part,Rat.div_lt_iff a]
  apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt b)
  rw [Rat.mul_comm (y / factor y),Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt b)]
  unfold factor
  rw [Rat.mul_add,Rat.mul_one,Rat.add_mul,Rat.one_mul,show x*(4*y) = 4*x*y by grind]
  grind

/-- At a maximizing pair with positive quadratic coefficient the weights coincide. -/
private theorem balanced (hs : 1 ≤ s) (env : Envelope s B) (hx : 0 < x) (hy : 0 < y)
    (h : PositiveList t) (m : mass (x::y::t) ≤ s) (g : score (x::y::t) = B)
    (b : 2*total t part < 1) : x = y := by
  have p := (PositiveList.cons_iff (x := (x+y)/2) (l := (x+y)/2::t)).mpr
    ⟨by grind,PositiveList.cons_iff.mpr ⟨by grind,h⟩⟩
  have le := score_bound hs env _ p (by simp only [mass_cons] at m ⊢; grind)
  by_cases a : x < y
  · have w := score_balance (u := (x+y)/2) hx hy h b (by grind) (by grind)
    rw [show x+y-(x+y)/2 = (x+y)/2 by grind] at w
    grind
  by_cases c : y < x
  · have w := score_balance (u := (x+y)/2) hy hx h b (by grind) (by grind)
    rw [show y+x-(x+y)/2 = (x+y)/2 by grind,score_perm (List.Perm.swap x y t)] at w
    grind
  grind

private theorem perturb (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    ∃ r : Rat, 0 < r ∧ r < z ∧ r < x+y ∧ x+y-r ≠ z := by
  have e : ∃ t : Rat, 0 < t ∧ t ≤ z ∧ t ≤ x+y := by
    by_cases h : z ≤ x+y
    · exact ⟨z,hz,Rat.le_refl,h⟩
    · exact ⟨x+y,by grind,by grind,Rat.le_refl⟩
  obtain ⟨t,a,b,c⟩ := e
  by_cases d : x+y-t/2 = z
  · exact ⟨t/3,by grind,by grind,by grind,by grind⟩
  exact ⟨t/2,by grind,by grind,by grind,d⟩

theorem maximizing_pair (hs : 1 ≤ s) (env : Envelope s B) (hx : 0 < x) (hy : 0 < y)
    (h : PositiveList t) (m : mass (x::y::t) ≤ s) (g : score (x::y::t) = B) :
    2*total t part < 1 ∧ x = y := by
  by_cases b : 2*total t part < 1
  · exact ⟨b,balanced hs env hx hy h m g b⟩
  have xy : 0 < x+y := by grind
  have ep := score_endpoint hx hy h (by grind)
  have bd := score_bound hs env _ (PositiveList.cons_iff.mpr ⟨xy,h⟩)
    (by simp only [mass_cons] at m ⊢; grind)
  have eq : score (x::y::t) = score ((x+y)::t) := by grind
  have flat : 2*total t part = 1 := by
    rw [score_pair hx hy,score_one xy] at eq
    have pe := prod_factor_pos h
    have ee := Rat.le_of_mul_le_mul_left (Rat.le_iff_lt_or_eq.mpr (Or.inr eq)) pe
    have ff := Rat.le_of_mul_le_mul_left (Rat.le_iff_lt_or_eq.mpr (Or.inr eq.symm)) pe
    have z : 8*x*y*(1-2*total t part) = 0 := by grind
    have := (Rat.mul_eq_zero.mp z).resolve_left (Rat.ne_of_gt (Rat.mul_pos (by grind) hy))
    grind
  cases t with
  | nil => rw [total_nil] at flat; grind
  | cons z l =>
    obtain ⟨hz,pl⟩ := PositiveList.cons_iff.mp h
    obtain ⟨r,hr,rz,ru,ne⟩ := perturb hx hy hz
    have hp : 0 < x+y-r := by grind
    have me : mass ((x+y-r)::z::r::l) ≤ s := by simp only [mass_cons] at m ⊢; grind
    have ge : score ((x+y-r)::z::r::l) = B := by
      rw [score_perm (.cons _ (List.Perm.swap r z l)),← g,score_pair hp hr,score_pair hx hy,
        flat,show x+y-r+r = x+y by grind]
      grind
    have be : 2*total (r::l) part < 1 := by
      rw [total_cons] at flat ⊢
      have := part_strict hr rz
      grind
    exact False.elim (ne (balanced hs env hp hz (PositiveList.cons_iff.mpr ⟨hr,pl⟩) me ge be))

private theorem maximal_full (hs : 1 ≤ s) (env : Envelope s B) (hx : 0 < x) (h : PositiveList t)
    (m : mass (x::t) ≤ s) (g : score (x::t) = B) : mass (x::t) = s := by
  have high : 4*total t part < 3 := by
    cases t with
    | nil => rw [total_nil]; grind
    | cons y l =>
      obtain ⟨hy,p⟩ := PositiveList.cons_iff.mp h
      have c := (maximizing_pair hs env hx hy p m g).1
      have := part_lt hy
      rw [total_cons]; grind
  rcases Rat.le_iff_lt_or_eq.mp m with t'|t'
  · rw [mass_cons] at t'
    have lt : x < s - mass t := by grind
    have e := score_extend hx h high lt
    have v := score_bound hs env _ (PositiveList.cons_iff.mpr ⟨show 0 < s-mass t by grind,h⟩)
      (by rw [mass_cons]; grind)
    grind
  exact t'

theorem score_eq {k : Nat} (hs : 1 ≤ s) (peak : StrictEnvelope s k) (p : PositiveList l)
    (m : mass l ≤ s) (g : score l = level s k) :
    l.length = k ∧ mass l = s ∧ ∀ x ∈ l, x = s / k := by
  have nz : 0 < l.length := by
    cases l with
    | nil => rw [score_nil] at g; have := peak.1; grind
    | cons => simp
  have me : mass l = s := by
    cases l with
    | nil => simp at nz
    | cons x t =>
      obtain ⟨hx,pt⟩ := PositiveList.cons_iff.mp p
      exact maximal_full hs peak.weak hx pt m g
  have unif : ∀ x ∈ l, x = s / l.length := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨x,y,t,pm,a,b⟩ := straddle_mean me nz ne
    have h := p.perm pm
    obtain ⟨hx,r⟩ := PositiveList.cons_iff.mp h
    obtain ⟨hy,q⟩ := PositiveList.cons_iff.mp r
    have eq := (maximizing_pair hs peak.weak hx hy q
      (by rw [← mass_perm pm]; exact m) ((score_perm pm).symm.trans g)).2
    grind
  have le : l.length ≤ 7 := by
    by_cases h : l.length ≤ 7
    · exact h
    match l with
    | [] => simp at h
    | [_] => simp at h
    | x::y::t =>
      obtain ⟨hx,r⟩ := PositiveList.cons_iff.mp p
      obtain ⟨hy,q⟩ := PositiveList.cons_iff.mp r
      have a := (maximizing_pair hs peak.weak hx hy q m g).1
      have w := uniform_large hs _ (show 8 ≤ (x::y::t).length by omega)
        (s / (x::y::t).length) (by rw [← unif x (by simp)]; exact hx)
        (by rw [Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr nz))])
        t rfl (fun z hz => unif z (by simp [hz]))
      grind
  have e : l.length = k := by
    by_cases ne : l.length = k
    · exact ne
    have low := peak.2 _ nz le ne
    rw [score_uniform p s me nz unif] at g
    grind
  exact ⟨e,me,by rw [← e]; exact unif⟩

end FJ.MaxDet
