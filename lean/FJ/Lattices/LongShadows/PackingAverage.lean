import FJ.Lattices.LongShadows.PackingExternal

/-!
# Averaging the extensions of a partial character

A word orthogonal to the preimage of the selected subgroup can be added
freely to the prescribed character. Orthogonality of characters keeps
exactly the external parts that are already in the partial projection.
-/

namespace FJ.Lattices.LongShadows.IntLattice.LeadingList.Bulk

open Classical FJ.BinaryShadows Circuits

variable {m n : Nat} {L : IntLattice n} {a b w : IntVec n}
  {T : L.LeadingList a b w m} {P : List (Fin m)}

private theorem cast_sum {α : Type} (xs : List α) (f : α → Int) :
    (listSumInt (xs.map f) : Rat) = sumListRat (xs.map fun x => (f x : Rat)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, listSumInt_cons, Rat.intCast_add, ih, List.map_cons, sumListRat_cons]

private theorem sum_perp {J : Code m} (hJ : Linear J) (x : Word m) :
    sumListRat ((wlist (perp J)).map fun d => (bsign (dot x d) : Rat)) =
      if J x then (card (perp J) : Rat) else 0 := by
  have h := congrArg (fun z : Int => (z : Rat)) (sum_bsign_subspace (Linear.perp J) x)
  rw [wlist, layer_filter_sum]
  simpa only [sumInt, cast_sum, perp_perp hJ, apply_ite (fun z : Int => (z : Rat)),
    Rat.intCast_zero, Rat.intCast_natCast] using h

variable (D : Bulk T P) (E : Bulk T (List.finRange m))

/-- Term of the twisted external moment, as a function of the bit character. -/
noncomputable def term (q : RatVec D.r) (k : Nat) (c : Word m) (x : IntVec D.r) : Rat :=
  (-1 : Rat) ^ D.M.normNat x * (bsign (dot c (D.η x)) : Rat) *
    D.M.dotQ (ofInt (subInt D.B (smulInt 2 x))) q ^ k

noncomputable def external (q : RatVec D.r) (k : Nat) (c : Word m) : Rat :=
  sumListRat ((D.M.partsOf D.B).map (D.term q k c))

theorem external_eq {c : Word m} (hc : Functional T.H P c) (q : RatVec D.r) (k : Nat) :
    D.external q k c = moment D.M D.B (D.twist hc) q k := by
  rw [moment, D.M.layer_sum_parts, external]
  apply sumListRat_map_congr
  intro x _
  rw [D.M.twistedSign_part]
  rfl

theorem Common.term_eq {D : Bulk T P} {E : Bulk T (List.finRange m)}
    {x : IntVec D.r} {y : IntVec E.r} (h : Common D E x y)
    {c : Word m} (hc : Functional T.H (List.finRange m) c)
    {q : RatVec D.r} {v : RatVec E.r} (hq : D.emb q = E.emb v) (k : Nat) :
    D.term q k c x = E.term v k c y := by
  rw [term, term, normNat, normNat, h.norm, h.signs hc, ← D.emb_dot, h.lift_eq, hq, E.emb_dot]

theorem term_add (q : RatVec D.r) (k : Nat) (c d : Word m) (x : IntVec D.r) :
    D.term q k (c ⊞ d) x = (bsign (dot (D.η x) d) : Rat) * D.term q k c x := by
  rw [term, term, dot_add, bsign_xor, dot_comm d, Rat.intCast_mul]
  grind

/-- Identify the restricted sum using the common embedding, with no change of sign. -/
theorem restriction {c : Word m} (hc : Functional T.H (List.finRange m) c)
    {q : RatVec D.r} {v : RatVec E.r} (hq : D.emb q = E.emb v) (k : Nat) :
    D.external q k c = sumListRat ((E.M.partsOf E.B).map fun y =>
      if subgroup T P (E.η y) then E.term v k c y else 0) := by
  apply sum_graph _ _ (D.M.partsOf_nodup _) (E.M.partsOf_nodup _) (Common D E)
  · intro x hx
    obtain ⟨y, hy, he⟩ := D.promote E (D.M.mem_partsOf.mp hx)
    exact ⟨y, E.M.mem_partsOf.mpr hy, he⟩
  · intro y hy hn
    have hl : subgroup T P (E.η y) := Classical.byContradiction fun h => hn (if_neg h)
    obtain ⟨x, hx, he⟩ := D.restrict_part E (E.M.mem_partsOf.mp hy) hl
    exact ⟨x, D.M.mem_partsOf.mpr hx, he⟩
  · intro x _ y _ y' _ h h'
    exact ofInt_inj (E.emb_inj (Eq.trans (Eq.symm h) h'))
  · intro y _ x _ x' _ h h'
    exact ofInt_inj (D.emb_inj (Eq.trans h (Eq.symm h')))
  · intro x _ y _ he
    rw [if_pos he.label]
    exact he.term_eq hc hq k

/-- The extension average written after multiplication by its denominator. -/
theorem average {c : Word m} (hc : Functional T.H (List.finRange m) c)
    {q : RatVec D.r} {v : RatVec E.r} (hq : D.emb q = E.emb v) (k : Nat) :
    sumListRat ((wlist (perp (subgroup T P))).map fun d => E.external v k (c ⊞ d)) =
      (card (perp (subgroup T P)) : Rat) * D.external q k c := by
  rw [D.restriction E hc hq, ← sumListRat_map_mul_left]
  unfold external
  rw [sumListRat_map_swap _ _ (fun d y => E.term v k (c ⊞ d) y)]
  apply sumListRat_map_congr
  intro y _
  rw [sumListRat_map_congr _ (fun d _ => E.term_add v k c d y), sumListRat_map_mul_right,
    sum_perp (E.subgroup_linear P)]
  split
  · rfl
  · rw [Rat.mul_zero, Rat.zero_mul]

end FJ.Lattices.LongShadows.IntLattice.LeadingList.Bulk
