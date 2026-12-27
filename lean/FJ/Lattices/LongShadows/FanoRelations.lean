import FJ.Lattices.LongShadows.FanoBlocks

/-!
# Reduction to three basis positions

For each block we work with the basis a,c,s. A label calculation can
be made directly with lists. Two lists have equal sum if substitution
of one for the other preserves every relation.
-/

namespace FJ.Lattices.LongShadows.IntLattice.Fano.System

variable {α : Type} [DecidableEq α] {k : Nat}
variable {S : System α k} {T U : List α}

/-- Equality of sums, tested against an arbitrary common extension. -/
def SumEq (S : System α k) (s t : List α) : Prop :=
  ∀ u, S.rel (s ++ u) ↔ S.rel (t ++ u)

namespace SumEq

variable {s t u v : List α}

theorem refl (s : List α) : S.SumEq s s := fun _ => Iff.rfl

theorem trans (h : S.SumEq s t) (h' : S.SumEq t u) : S.SumEq s u :=
  fun l => (h l).trans (h' l)

theorem rel_iff (h : S.SumEq s t) : S.rel s ↔ S.rel t := by simpa using h []

theorem perm (h : s.Perm t) : S.SumEq s t :=
  fun l => ⟨S.rel_perm (h.append_right l), S.rel_perm (h.symm.append_right l)⟩

theorem right (h : S.SumEq s t) (l : List α) : S.SumEq (s ++ l) (t ++ l) := by
  intro r
  simpa only [List.append_assoc] using h (l ++ r)

theorem append (h : S.SumEq s t) (h' : S.SumEq u v) : S.SumEq (s ++ u) (t ++ v) :=
  (h.right u).trans ((perm List.perm_append_comm).trans
    ((h'.right t).trans (perm List.perm_append_comm)))

theorem flatMap {β : Type} {f g : β → List α} (l : List β)
    (h : ∀ i, S.SumEq (f i) (g i)) : S.SumEq (l.flatMap f) (l.flatMap g) := by
  induction l with
  | nil => exact refl _
  | cons i l ih => exact (h i).append ih

theorem cancel (hs : S.rel s) : S.SumEq s [] := fun _ => S.rel_cancel hs

theorem double {x : α} (hx : S.active x) : S.SumEq [x,x] [] := cancel (S.rel_double x hx)

end SumEq

theorem Line.sum {x y z : α} (l : S.Line T x y z) : S.SumEq [x] [y,z] := by
  intro t
  have hp : ([x,y,z] ++ ([x] ++ t)).Perm ([x,x] ++ ([y,z] ++ t)) :=
    .cons _ (List.perm_middle (a := x) (l₁ := [y,z]) (l₂ := t))
  rw [← S.rel_cancel (t := [x] ++ t) l.rel,
    (SumEq.perm (S := S) hp).rel_iff, S.rel_cancel (S.rel_double x (l.active _ (by simp)))]

/-- A position with a binary coefficient. -/
def pick (a : α) (n : Int) : List α := if n % 2 = 0 then [] else [a]

theorem pick_add {x : α} (hx : S.active x) (m n : Int) :
    S.SumEq (pick x m ++ pick x n) (pick x (m + n)) := by
  unfold pick
  by_cases hm : m % 2 = 0 <;> by_cases hn : n % 2 = 0
  · rw [if_pos hm, if_pos hn, if_pos (by omega)]
    exact .refl _
  · rw [if_pos hm, if_neg hn, if_neg (by omega)]
    exact .refl _
  · rw [if_neg hm, if_pos hn, if_neg (by omega)]
    exact .refl _
  · rw [if_neg hm, if_neg hn, if_pos (by omega)]
    exact .double hx

/-- The nonzero columns of the three Hamming checks, numbered 1 to 7. -/
def col (g : Fin 7) (j : Fin 3) : Int := if (g.val + 1).testBit j.val then 1 else 0

def checks (w : Fin 7 → Bool) (j : Fin 3) : Int :=
  sumFinInt fun g : Fin 7 => if w g && (g.val + 1).testBit j.val then 1 else 0

/-- Use only the three columns of the identity matrix. -/
def basisMask (x : IntVec 3) (g : Fin 7) : Bool :=
  match g.val with
  | 0 => decide (x 0 % 2 ≠ 0)
  | 1 => decide (x 1 % 2 ≠ 0)
  | 3 => decide (x 2 % 2 ≠ 0)
  | _ => false

namespace Block

variable (B : S.Block T U)

def rep (x : IntVec 3) : List α :=
  pick B.a (x 0) ++ pick B.c (x 1) ++ pick B.s (x 2)

theorem rep_mask (x : IntVec 3) :
    B.rep x = ((List.finRange 7).filter (basisMask x)).map B.pt := by
  rw [show List.finRange 7 = [0,1,2,3,4,5,6] from rfl]
  by_cases hx : x 0 % 2 = 0 <;> by_cases hy : x 1 % 2 = 0 <;> by_cases hz : x 2 % 2 = 0 <;>
    simp [rep, pick, basisMask, pt, List.filter_cons, hx, hy, hz] <;> rfl

theorem add (x y : IntVec 3) : S.SumEq (B.rep x ++ B.rep y) (B.rep (addInt x y)) := by
  have ha := pick_add (active_of_mem B.first.old.lead B.first.old.first) (x 0) (y 0)
  have hc := pick_add (active_of_mem B.first.old.lead B.first.old.third) (x 1) (y 1)
  have hs := pick_add (active_of_mem B.line.lead B.line.third) (x 2) (y 2)
  apply SumEq.trans _ ((ha.append hc).append hs)
  apply SumEq.perm
  apply List.perm_iff_count.mpr
  intro u
  simp only [rep, List.count_append]
  ac_rfl

/-- Four known lines determine all seven columns. -/
theorem point (g : Fin 7) : S.SumEq [B.pt g] (B.rep (col g)) := by
  have hb : S.SumEq [B.b] [B.a,B.c] := B.first.old.rotate.swap.sum
  have hr : S.SumEq [B.r] [B.c,B.s] := B.line.rotate.swap.sum
  have hp : S.SumEq [B.p] [B.a,B.c,B.s] :=
    B.second.new.rotate.swap.sum.trans ((SumEq.refl [B.a]).append hr)
  have hq : S.SumEq [B.q] [B.a,B.s] := by
    have hc := active_of_mem B.line.lead B.line.first
    have he : S.SumEq [B.q] [B.c,B.a,B.c,B.s] :=
      B.first.new.rotate.rotate.sum.trans ((SumEq.refl [B.c]).append hp)
    exact he.trans ((SumEq.perm (.cons B.c (.swap B.c B.a [B.s]))).trans
      ((SumEq.double hc).right [B.a,B.s]))
  have h : g ∈ ([0,1,2,3,4,5,6] : List (Fin 7)) := List.mem_finRange g
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .refl _
  · exact .refl _
  · exact hb
  · exact .refl _
  · exact hq
  · exact hr
  · exact hp

private theorem partial_sum (w : Fin 7 → Bool) (l : List (Fin 7)) :
    S.SumEq ((l.filter w).map B.pt)
      (B.rep fun j => sumListInt (l.map fun g =>
        if w g && (g.val + 1).testBit j.val then 1 else 0)) := by
  induction l with
  | nil => exact .refl _
  | cons g l ih =>
    cases hg : w g
    · simp only [List.filter_cons, hg, Bool.false_eq_true, if_false, List.map_cons,
        sumListInt_cons, Bool.false_and, Int.zero_add]
      exact ih
    · simp only [List.filter_cons, hg, if_true, List.map_cons, sumListInt_cons, Bool.true_and]
      exact ((B.point g).append ih).trans (B.add _ _)

theorem normalize (w : Fin 7 → Bool) :
    S.SumEq (((List.finRange 7).filter w).map B.pt)
      (((List.finRange 7).filter (basisMask (checks w))).map B.pt) := by
  rw [← B.rep_mask]
  exact B.partial_sum w (List.finRange 7)

end Block
end FJ.Lattices.LongShadows.IntLattice.Fano.System
