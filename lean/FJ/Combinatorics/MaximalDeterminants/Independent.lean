import FJ.Combinatorics.MaximalDeterminants.ColumnSelection

/-! Independent repetitions, with the exact variance of their sum. -/

namespace FJ.MaxDet.Draw

variable {α : Type} (P : Draw α) {l : List α} {m : Nat}

def iid : Nat → Draw (List α)
  | 0 => Draw.pure []
  | n+1 => P.combine (iid n) List.cons

theorem iid_possible : (P.iid m).possible l ↔ l.length = m ∧ ∀ x ∈ l, P.possible x := by
  induction m generalizing l with
  | zero => simp [iid,Draw.pure]; grind
  | succ m ih =>
    cases l with
    | nil => simp [iid,combine]
    | cons x l => simp [iid,combine,ih]; grind

theorem iid_sum (m : Nat) (f : α → Rat) :
    (P.iid m).avg (fun l => total l f) = m*P.avg f := by
  induction m with
  | zero => simp [iid,pure]
  | succ m ih =>
    rw [iid,Rat.natCast_add,Rat.natCast_ofNat]
    change P.avg (fun x => (P.iid m).avg (fun l => f x+total l f)) = _
    simp only [Draw.add,Draw.const,ih]
    grind

theorem iid_prod (m : Nat) (f : α → Rat) :
    (P.iid m).avg (fun l => prod l f) = (P.avg f)^m := by
  induction m with
  | zero => simp [iid,pure]
  | succ m ih =>
    rw [iid,Rat.pow_succ]
    change P.avg (fun x => (P.iid m).avg (fun l => f x*prod l f)) = _
    simp only [Draw.scale,ih,Draw.times]
    grind

theorem iid_second (m : Nat) (f : α → Rat) (h : P.avg f = 0) :
    (P.iid m).avg (fun l => total l f*total l f) = m*P.avg (fun x => f x*f x) := by
  induction m with
  | zero => simp [iid,pure]
  | succ m ih =>
    rw [iid,Rat.natCast_add,Rat.natCast_ofNat]
    have t (x : α) : (P.iid m).avg (fun l => total (x::l) f*total (x::l) f) =
        f x*f x+m*P.avg (fun a => f a*f a) := by
      rw [show (fun l => total (x::l) f*total (x::l) f) = fun l =>
        f x*f x+2*f x*total l f+total l f*total l f by funext l; rw [total_cons]; grind,
        Draw.add,Draw.add,Draw.const,Draw.scale,iid_sum,h,ih]
      grind
    change P.avg (fun x => (P.iid m).avg (fun l => total (x::l) f*total (x::l) f)) = _
    simp only [t,Draw.add,Draw.const]
    grind

theorem iid_variance (m : Nat) (f : α → Rat) :
    (P.iid m).avg (fun l => (total l f - m*P.avg f)*(total l f - m*P.avg f)) =
      m*(P.avg (fun x => f x*f x)-P.avg f*P.avg f) := by
  let g := fun x => f x-P.avg f
  have t := P.iid_second m g (by unfold g; rw [Draw.sub,Draw.const]; grind)
  have e : P.avg (fun x => g x*g x) = P.avg (fun x => f x*f x)-P.avg f*P.avg f := by
    rw [show (fun x => g x*g x) = fun x =>
        f x*f x-(2*P.avg f)*f x+P.avg f*P.avg f by funext x; unfold g; grind,
      Draw.add,Draw.sub,Draw.scale,Draw.const]
    grind
  rw [← e,← t]
  apply Draw.congr
  intro l hl
  have a : total l g = total l f - m*P.avg f := by
    unfold g; rw [total_sub,total_const,(P.iid_possible.mp hl).1]
  rw [a]

end FJ.MaxDet.Draw
