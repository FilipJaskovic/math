import FJ.Combinatorics.MaximalDeterminants.SelectorChoice

/-! Sums over groups of columns. Groups need not have equal cardinalities. -/

namespace FJ.MaxDet

variable {α β γ : Type} {I : List α} {J C : List β} {G : List γ} {f : β → γ}
  {B : Rat}

theorem total_flat (I : List α) (f : α → List β) (g : β → Rat) :
    total (I.flatMap f) g = total I (fun i => total (f i) g) := by
  induction I <;> simp only [List.flatMap_cons,List.flatMap_nil,total_cons,total_nil,total_append, *]

theorem total_filter (I : List α) (p : α → Bool) (f : α → Rat) :
    total (I.filter p) f = total I (fun i => if p i then f i else 0) := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    rw [List.filter_cons,total_cons]; split <;> simp only [total_cons,ih,Rat.zero_add]

namespace Recovery

variable [DecidableEq γ]

structure Groups (J : List β) (G : List γ) (f : β → γ) (B : Rat) : Prop where
  uniq : G.Nodup
  all : ∀ j ∈ J, f j ∈ G
  size : ∀ g ∈ G, ((slice J f g).length : Rat) ≤ B
  nn : 0 ≤ B

namespace Groups

variable (q : Groups J G f B)
include q

theorem restrict (e : C.Nodup) (t : C ⊆ J) : Groups C G f B := by
  refine ⟨q.uniq,fun j hj => q.all j (t hj),fun g hg => ?_,q.nn⟩
  have v : slice C f g ⊆ slice J f g := by
    intro j hj; obtain ⟨s,a⟩ := mem_slice.mp hj; exact mem_slice.mpr ⟨t s,a⟩
  exact Rat.le_trans (Rat.natCast_le_natCast.mpr (subset_length v (slice_unique e _ _))) (q.size g hg)

theorem regroup (e : J.Nodup) (y : β → Rat) :
    total J y = total G (fun g => total (slice J f g) y) := by
  rw [← total_perm (parts_perm q.uniq e q.all),total_flat]

theorem mass (e : J.Nodup) :
    total G (fun g => ((slice J f g).length : Rat)) = J.length := by
  simpa only [total_const,Rat.mul_one] using (q.regroup e (fun _ => 1)).symm

theorem selected (e : J.Nodup) (x : γ → Bool) :
    ((J.filter (fun j => x (f j))).length : Rat) =
      total G (fun g => Coin.bit x g*((slice J f g).length : Rat)) := by
  rw [← Rat.mul_one (((J.filter (fun j => x (f j))).length : Rat)),← total_const,total_filter,q.regroup e]
  apply total_congr
  intro g _
  rw [total_congr (g := fun _ => Coin.bit x g) (fun j hj => by rw [(mem_slice.mp hj).2]; rfl),
    total_const,Rat.mul_comm]

theorem second (e : J.Nodup) (y : β → Rat) :
    let z := fun g => total (slice J f g) y
    dot G z z ≤ B*dot J y y := by
  dsimp only
  rw [dot,dot,q.regroup e,← mul_total]
  exact total_mono fun g hg => Rat.le_trans (cauchy_sum _ y)
    (Rat.mul_le_mul_of_nonneg_right (q.size g hg) (total_nonneg fun _ _ => sq_nonneg _))

theorem center (e : J.Nodup) (y : β → Rat) (c : Coin) (x : γ → Bool) :
    c.centered G (fun g => total (slice J f g) y) x =
      total J (fun j => Coin.bit x (f j)*y j)-c.p*total J y := by
  rw [← mul_total,← total_sub,q.regroup e]
  apply total_congr
  intro g _
  rw [← mul_total]
  exact total_congr fun j hj => by rw [(mem_slice.mp hj).2]; grind

end Groups
end Recovery
end FJ.MaxDet
