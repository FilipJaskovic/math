import FJ.Combinatorics.MaximalDeterminants.ShortCrop

/-! All rational budgets and all diagonal targets, simultaneously. The
diagonal ceiling can trade any amount between zero and twice the gap
for the corresponding change in the lower bound. -/

namespace FJ.MaxDet.Recovery

structure Scale (n w b K t : Rat) (a h M : Nat) : Prop where
  nn : 0 ≤ t
  accurate : 10000*b ≤ n
  magnitude : n*(t*t) ≤ b*b
  cubic : 2*K*K*K ≤ n*(t*t)
  groups : 0 ≤ w
  size : SampleSize n K w h
  length : 2000000000000*K ≤ a
  pay : 8*h*a*K ≤ M
  few : 1000*(h : Rat)*a*w ≤ n

variable {α β γ η : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq η]
  {q : Grid α β γ η} {x : Bits} {w b K k t n : Rat} {h a M B : Nat}
  {R E : List α} {C L : List β} {X : Matrix α β}

theorem Scale.lower (s : Scale n w b K t a h M) (p : 0 ≤ k) (v : k ≤ K) :
    Scale n w b k t a h M := by
  have y := mul_mono (sq_nonneg _) p (mul_mono p p v v) v
  have z : 0 ≤ (h : Rat) := Rat.natCast_nonneg
  have c := Rat.mul_le_mul_of_nonneg_left v (Rat.mul_nonneg
    (show 0 ≤ (1000000000000 : Rat)*h by grind) s.groups)
  have f := Rat.mul_le_mul_of_nonneg_left v (Rat.mul_nonneg
    (show 0 ≤ (8 : Rat)*h by grind) (show 0 ≤ (a : Rat) from Rat.natCast_nonneg))
  exact ⟨s.nn,s.accurate,s.magnitude,by have := s.cubic; grind,s.groups,
    ⟨s.size.pos,Rat.le_trans c s.size.small,s.size.many⟩,by have := s.length; grind,
    Rat.le_trans f s.pay,s.few⟩

namespace Grid

structure Allowed (q : Grid α β γ η) (x : Bits) (b K t : Rat)
    (R E : List α) (C L : List β) (X : Matrix α β) (k : Rat) : Prop
    extends Edit q.I q.J (q.S x) q.n b R E C L X k where
  le : k ≤ K
  columns : 0 < C.length
  width : ∃ B : Nat, (B : Rat) ≤ k*q.n ∧ k*q.n < B+1 ∧
    16*q.n*(t*t)*C.length ≤ leftAfter R.length C.length B * leftAfter R.length C.length B

theorem Valid.barrier (g : q.Valid w b) (hx : x.length = q.count) (good : q.Good a h M x)
    (scale : Scale q.n w b K t a h M) (gap : t ≤ q.gap)
    (e : q.Allowed x b K t R E C L X k) (D : α → Rat)
    (W : List α) (small : 16*(W.length : Rat) ≤ q.n)
    {z : Rat} (l : 0 ≤ z) (u : z ≤ 2*t)
    (d : ∀ i ∈ R, i ∉ W → D i ≤ q.n+2*t-z) :
    q.n*(z*z)/4 ≤ gramError R C X D := by
  have s := scale.lower (by have := e.budget; grind) e.le
  have p := Rat.le_of_lt e.pos
  have c := Rat.mul_le_mul_of_nonneg_left (mul_mono l l u u) p
  have y := Rat.mul_nonneg p (sq_nonneg t)
  by_cases a : (q.n : Rat) ≤ 5*(C.length : Rat)
  · by_cases f : energy R R (hollow (gram C X)) ≤ b*b
    · have line := g.transfer hx good (e.wide s.accurate a f) s.size s.length s.pay
        (r := q.cutoff-z) (by unfold cutoff; unfold Grid.gap at gap; grind)
        l (by grind) D W small (fun i hi h => by
          have := d i hi h; unfold cutoff; unfold Grid.gap at gap; grind)
      exact line
    have := off_error R C X D
    have := s.magnitude; grind
  obtain ⟨B,h₁,h₂,h₃⟩ := e.width
  have := e.short e.columns (by grind) h₁ h₂ s.cubic h₃ D
  grind

theorem Valid.off_diagonal (g : q.Valid w b) (hx : x.length = q.count) (good : q.Good a h M x)
    (s : Scale q.n w b K t a h M) (gap : t ≤ q.gap) (e : q.Allowed x b K t R E C L X k)
    (a : C.length+48*k ≤ q.n+t) :
    q.n*(t*t)/4 ≤ energy R R (hollow (gram C X)) := by
  obtain ⟨W,l,c⟩ := row_ceiling e.dr e.kept e.integral e.cost (by have := e.budget; grind)
  rw [hollow_gram]
  exact g.barrier hx good s gap e _ W l s.nn (by have := s.nn; grind)
    (fun i hi h => by have := c i hi h; grind)

end Grid
end FJ.MaxDet.Recovery
