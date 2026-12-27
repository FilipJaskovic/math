import FJ.Combinatorics.MaximalDeterminants.Secants

/-! Independent selectors on a labelled list. Resampling one coordinate
does not change the expectation of any function. -/

namespace FJ.MaxDet

structure Coin where
  p : Rat
  nn : 0 ≤ p
  le : p ≤ 1

namespace Coin

variable {α : Type} [DecidableEq α] (c : Coin) {i j : α} {G : List α}

def mark (i : α) (s : Bool) (x : α → Bool) : α → Bool := fun j => if i = j then s else x j

def selectors : List α → Draw (α → Bool)
  | [] => Draw.pure (fun _ => false)
  | i::G => ((selectors G).map (mark i false)).either ((selectors G).map (mark i true)) c.p c.nn c.le

theorem at_head (i : α) (G : List α) (f : (α → Bool) → Rat) :
    (c.selectors (i::G)).avg f =
      (1-c.p)*(c.selectors G).avg (fun x => f (mark i false x))+
      c.p*(c.selectors G).avg (fun x => f (mark i true x)) := by rw [selectors]; rfl

theorem mark_mark (i : α) (s t : Bool) (x : α → Bool) :
    mark i s (mark i t x) = mark i s x := by funext j; unfold mark; split <;> grind

theorem commute (h : i ≠ j) (s t : Bool) (x : α → Bool) :
    mark i s (mark j t x) = mark j t (mark i s x) := by
  funext k; unfold mark; split <;> split <;> grind

def refresh (i : α) (f : (α → Bool) → Rat) (x : α → Bool) :=
  (1-c.p)*f (mark i false x)+c.p*f (mark i true x)

theorem resample (h : i ∈ G) (f : (α → Bool) → Rat) :
    (c.selectors G).avg f = (c.selectors G).avg (c.refresh i f) := by
  induction G generalizing f with
  | nil => simp at h
  | cons j G ih =>
    rw [at_head,at_head]
    by_cases v : i = j
    · subst j
      simp only [refresh,mark_mark,Draw.add,Draw.scale]
      grind
    rw [ih (by grind) (fun x => f (mark j false x)),ih (by grind) (fun x => f (mark j true x))]
    unfold refresh; simp only [commute v]

theorem bound (h : i ∈ G) (f g : (α → Bool) → Rat)
    (t : ∀ x, c.refresh i f x ≤ c.refresh i g x) :
    (c.selectors G).avg f ≤ (c.selectors G).avg g := by
  rw [c.resample h f,c.resample h g]
  exact Draw.mono _ fun x _ => t x

def bit (x : α → Bool) (i : α) : Rat := if x i then 1 else 0

theorem mean_bit (h : i ∈ G) : (c.selectors G).avg (fun x => bit x i) = c.p := by
  rw [c.resample h]
  unfold refresh; simp [bit,mark,Rat.zero_add,Draw.const]

theorem weight (G : List α) (v : α → Rat) :
    (c.selectors G).avg (fun x => total G fun i => bit x i*v i) = c.p*total G v := by
  rw [Draw.sum,← mul_total]
  exact total_congr fun i hi => by rw [Draw.times,c.mean_bit hi]

end Coin
end FJ.MaxDet
