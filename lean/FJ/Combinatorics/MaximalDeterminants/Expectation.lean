import FJ.Combinatorics.MaximalDeterminants.RankTail
import FJ.Combinatorics.MaximalDeterminants.ExceptionalDiagonal

/-! Rational finite probability, retaining just the laws of expectation
and a predicate specifying the possible outcomes. -/

namespace FJ.MaxDet

structure Draw (α : Type) where
  possible : α → Prop
  avg : (α → Rat) → Rat
  const : ∀ c, avg (fun _ => c) = c
  add : ∀ f g, avg (fun x => f x + g x) = avg f + avg g
  scale : ∀ c f, avg (fun x => c*f x) = c*avg f
  mono : ∀ {f g}, (∀ x, possible x → f x ≤ g x) → avg f ≤ avg g

namespace Draw

variable {α β γ : Type} (P : Draw α) {f g : α → Rat}

theorem congr (e : ∀ x, P.possible x → f x = g x) : P.avg f = P.avg g :=
  Rat.le_antisymm (P.mono fun x hx => by rw [e x hx]; exact Rat.le_refl)
    (P.mono fun x hx => by rw [e x hx]; exact Rat.le_refl)

theorem nonneg (h : ∀ x, P.possible x → 0 ≤ f x) : 0 ≤ P.avg f := by
  rw [← P.const 0]
  exact P.mono h

theorem sub (f g : α → Rat) : P.avg (fun x => f x-g x) = P.avg f - P.avg g := by
  have t := P.add (fun x => f x-g x) g
  rw [show (fun x => f x-g x+g x) = f by funext; grind] at t
  grind

theorem times (f : α → Rat) (c : Rat) : P.avg (fun x => f x*c) = P.avg f*c := by
  rw [show (fun x => f x*c) = fun x => c*f x by funext; grind,P.scale,Rat.mul_comm]

theorem sum (I : List β) (f : α → β → Rat) :
    P.avg (fun x => total I (f x)) = total I (fun i => P.avg (fun x => f x i)) := by
  induction I with
  | nil => exact P.const 0
  | cons i I ih => simp only [total_cons,P.add,ih]

theorem witness {b : Rat} (h : P.avg f < b) : ∃ x, P.possible x ∧ f x < b := by
  apply Classical.byContradiction
  intro t
  have v := P.mono (f := fun _ => b) (g := f) fun x hx =>
    Rat.not_lt.mp (fun r => t ⟨x,hx,r⟩)
  rw [P.const] at v; grind

/-- A single selection enforces many estimates and one cost constraint. -/
theorem select (I : List β) (errors : α → β → Rat) (cost : α → Rat) {b : Rat}
    (h : ∀ x, P.possible x → ∀ i ∈ I, 0 ≤ errors x i)
    (c : ∀ x, P.possible x → 0 ≤ cost x)
    (e : ∀ i ∈ I, P.avg (fun x => errors x i) ≤ b)
    (q : P.avg cost + I.length*b < 1) :
    ∃ x, P.possible x ∧ cost x < 1 ∧ ∀ i ∈ I, errors x i < 1 := by
  have s := total_mono (g := fun _ => b) e
  rw [total_const] at s
  obtain ⟨x,t,f⟩ := P.witness (f := fun x => cost x + total I (errors x))
    (b := 1) (by rw [P.add,P.sum]; grind)
  have := c x t
  have := total_nonneg (h x t)
  exact ⟨x,t,by grind,fun i hi => by have := term_le_total (h x t) hi; grind⟩

def pure (x : α) : Draw α where
  possible y := y = x
  avg f := f x
  const _ := rfl
  add _ _ := rfl
  scale _ _ := rfl
  mono t := t x rfl

def map (f : α → β) : Draw β where
  possible y := ∃ x, P.possible x ∧ f x = y
  avg g := P.avg (fun x => g (f x))
  const := P.const
  add g h := P.add (fun x => g (f x)) (fun x => h (f x))
  scale c g := P.scale c (fun x => g (f x))
  mono t := P.mono fun x hx => t _ ⟨x,hx,rfl⟩

def combine (Q : Draw β) (f : α → β → γ) : Draw γ where
  possible z := ∃ x y, P.possible x ∧ Q.possible y ∧ f x y = z
  avg g := P.avg (fun x => Q.avg (fun y => g (f x y)))
  const c := by simp only [Q.const,P.const]
  add g h := by simp only [Q.add,P.add]
  scale c g := by simp only [Q.scale,P.scale]
  mono t := P.mono fun x hx => Q.mono fun y hy => t _ ⟨x,y,hx,hy,rfl⟩

def either (Q : Draw α) (p : Rat) (s : 0 ≤ p) (t : p ≤ 1) : Draw α where
  possible x := P.possible x ∨ Q.possible x
  avg f := (1-p)*P.avg f+p*Q.avg f
  const c := by rw [P.const,Q.const]; grind
  add f g := by rw [P.add,Q.add]; grind
  scale c f := by rw [P.scale,Q.scale]; grind
  mono {f g} h := by
    have := Rat.mul_le_mul_of_nonneg_left (P.mono fun x hx => h x (.inl hx)) (show 0 ≤ 1-p by grind)
    have := Rat.mul_le_mul_of_nonneg_left (Q.mono fun x hx => h x (.inr hx)) s
    grind

def uniform (I : List α) (p : 0 < I.length) : Draw α where
  possible x := x ∈ I
  avg f := (I.length : Rat)⁻¹ * total I f
  const c := by rw [total_const,← Rat.mul_assoc,
    Rat.inv_mul_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr p)),Rat.one_mul]
  add f g := by rw [total_add]; grind
  scale a f := by rw [mul_total]; grind
  mono t := Rat.mul_le_mul_of_nonneg_left (total_mono t)
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr p)))

end Draw
end FJ.MaxDet
