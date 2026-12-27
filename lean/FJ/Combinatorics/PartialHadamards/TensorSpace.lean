import FJ.Combinatorics.PartialHadamards.LocalBasic
import FJ.Combinatorics.PartialHadamards.RecoveryProfile

/-!
# Rank in elementary abelian subquotients

A list of labels supplies vectors in a quotient by an additive code.
Only the represented vectors need to be killed by seven. The modulus of
the ambient code can have other prime factors. The rank is the number of
factors of seven acquired by adjoining the list to the base code.
-/

namespace FJ.Combinatorics.PartialHadamards.Tensor

open FJ.Lattices.LongShadows ModCode

variable {α : Type} {m n p q : Nat}

/-- A family of vectors of order dividing seven in a fixed quotient. -/
structure Space (α : Type) (m n : Nat) where
  pos : 0 < m
  base : ModCode m n
  val : α → IntVec n
  seven : ∀ x, smulInt 7 (val x) ∈ base

namespace Space

def overSeven (C : ModCode 7 n) (v : α → IntVec n) : Space α 7 n :=
  ⟨by decide, C, v, fun x => C.multiple_mem (v x)⟩

variable (S : Space α m n) {x : α} {l t : List α}

/-- Inverse image of the span of a list in the quotient. -/
def span (l : List α) : ModCode m n := S.base.add (rowSpan m (l.map S.val))

def Dep (l : List α) (x : α) : Prop := S.val x ∈ S.span l

noncomputable def rank (l : List α) := Ω ((S.span l).index S.base)

theorem base_le (l : List α) : S.base ≤ S.span l := S.base.le_add_left _

theorem dep_of_mem (hx : x ∈ l) : S.Dep l x :=
  S.base.le_add_right _ (mem_rowSpan m (List.mem_map.mpr ⟨x, hx, rfl⟩))

theorem span_le {C : ModCode m n} (hb : S.base ≤ C)
    (h : ∀ x ∈ l, S.val x ∈ C) : S.span l ≤ C := by
  apply ModCode.add_le hb
  apply rowSpan_le
  intro y hy
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
  exact h a ha

theorem span_mono (h : l ⊆ t) : S.span l ≤ S.span t :=
  S.span_le (S.base_le t) (fun _ hx => S.dep_of_mem (h hx))

theorem dep_mono (h : l ⊆ t) (hx : S.Dep l x) : S.Dep t x := S.span_mono h hx

theorem span_nil : S.span [] = S.base :=
  ModCode.le_antisymm (S.span_le S.base.le_refl (fun _ hx => by cases hx)) (S.base_le _)

theorem span_cons (x : α) (l : List α) :
    S.span (x :: l) = (S.span l).add (line m (S.val x)) := by
  apply ModCode.le_antisymm
  · apply S.span_le (ModCode.le_trans (S.base_le l) ((S.span l).le_add_left _))
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact (S.span l).le_add_right _ (mem_line _ _)
    · exact (S.span l).le_add_left _ (S.dep_of_mem ha)
  · exact add_line_le (S.span_mono (List.subset_cons_of_subset _ (List.Subset.refl _)))
      (S.dep_of_mem List.mem_cons_self)

theorem span_of_dep (h : S.Dep l x) : S.span (x :: l) = S.span l := by
  rw [span_cons]
  exact ModCode.le_antisymm (add_line_le (S.span l).le_refl h) ((S.span l).le_add_left _)

theorem dep_iff (l : List α) (x : α) :
    S.Dep l x ↔ ∀ z ∈ S.base.perp,
      (∀ a ∈ l, (m : Int) ∣ dotI z (S.val a)) → (m : Int) ∣ dotI z (S.val x) := by
  have hp (z : IntVec n) :
      z ∈ (S.span l).perp ↔ z ∈ S.base.perp ∧ ∀ a ∈ l, (m : Int) ∣ dotI z (S.val a) := by
    rw [span, perp_add, mem_inter, rowSpan, mem_perp_span]
    refine and_congr_right (fun _ => ⟨fun h a ha => h (List.mem_map.mpr ⟨a, ha, rfl⟩), ?_⟩)
    intro h y hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
    exact h a ha
  constructor
  · intro hx z hz ha
    exact (mem_perp _).mp ((hp z).mpr ⟨hz, ha⟩) hx
  · intro h
    unfold Dep
    rw [← (S.span l).perp_perp S.pos]
    intro z hz
    rw [dotI_comm]
    exact h z ((hp z).mp hz).1 ((hp z).mp hz).2

theorem separate (h : ¬S.Dep l x) :
    ∃ z ∈ S.base.perp, (∀ a ∈ l, (m : Int) ∣ dotI z (S.val a)) ∧
      ¬(m : Int) ∣ dotI z (S.val x) := by
  apply Classical.byContradiction
  intro hh
  apply h
  exact (S.dep_iff l x).mpr fun z hz ha =>
    Classical.byContradiction fun hn => hh ⟨z, hz, ha, hn⟩

theorem rank_nil : S.rank [] = 0 := by
  rw [rank, span_nil, index_self _ S.pos, omega_one]

theorem rank_of_dep (h : S.Dep l x) : S.rank (x :: l) = S.rank l := by
  rw [rank, S.span_of_dep h]; rfl

theorem index_of_indep (h : ¬S.Dep l x) :
    (S.span (x :: l)).index S.base = 7 * (S.span l).index S.base := by
  have hd : (S.span l).order (S.val x) ∣ 7 :=
    ((S.span l).order_spec S.pos _).dvd (S.base_le _ (S.seven x))
  have he : (S.span l).order (S.val x) = 7 :=
    (Local.prime.2 _ hd).resolve_left fun he => h (((S.span l).order_eq_one_iff S.pos).mp he)
  rw [span_cons, ← index_mul_index S.pos ((S.span l).le_add_left _) (S.base_le l),
    index_add_line _ S.pos, he]

theorem rank_of_indep (h : ¬S.Dep l x) : S.rank (x :: l) = S.rank l + 1 := by
  rw [rank, S.index_of_indep h, omega_mul (by decide) (index_pos _ _ S.pos),
    Local.prime.omega, Nat.add_comm]
  rfl

theorem index_pow (l : List α) : (S.span l).index S.base = 7 ^ S.rank l := by
  induction l with
  | nil => rw [rank_nil, span_nil, index_self _ S.pos, Nat.pow_zero]
  | cons x l ih =>
    by_cases h : S.Dep l x
    · rw [S.rank_of_dep h, S.span_of_dep h, ih]
    · rw [S.rank_of_indep h, S.index_of_indep h, ih, Nat.pow_succ, Nat.mul_comm]

theorem rank_le_length (l : List α) : S.rank l ≤ l.length := by
  induction l with
  | nil => rw [S.rank_nil]; exact Nat.zero_le _
  | cons x l ih =>
    rw [List.length_cons]
    by_cases h : S.Dep l x
    · rw [S.rank_of_dep h]; omega
    · rw [S.rank_of_indep h]; omega

theorem rank_le_of_dep (h : ∀ x ∈ l, S.Dep t x) : S.rank l ≤ S.rank t :=
  omega_le_of_dvd ((S.span t).index_pos _ S.pos)
    (index_dvd_of_le_left S.pos (S.span_le (S.base_le t) h) _)

theorem rank_mono (h : l ⊆ t) : S.rank l ≤ S.rank t :=
  S.rank_le_of_dep (fun _ hx => S.dep_of_mem (h hx))

theorem rank_eq_of_subset (h : l ⊆ t) (h' : t ⊆ l) : S.rank l = S.rank t :=
  Nat.le_antisymm (S.rank_mono h) (S.rank_mono h')

theorem dep_of_rank_le (h : S.rank (x :: l) ≤ S.rank l) : S.Dep l x := by
  apply Classical.byContradiction
  intro hn
  rw [S.rank_of_indep hn] at h
  omega

theorem dep_of_full (h : l ⊆ t) (he : S.rank t ≤ S.rank l) (hx : x ∈ t) : S.Dep l x :=
  S.dep_of_rank_le (Nat.le_trans (S.rank_mono (List.cons_subset.mpr ⟨hx, h⟩)) he)

end Space

end FJ.Combinatorics.PartialHadamards.Tensor
