import FJ.Lattices.LongShadows.PackingPlanes

/-!
# Comparing the external parts of two projections

The label of a point in the full projection lies in the span of the
selected labels exactly when a lift can be chosen with bits supported
on the selected positions. This identifies the partial class inside
the full class without choosing compatible bases for the lattices.
-/

namespace FJ.Lattices.LongShadows.IntLattice.LeadingList.Bulk

open Classical FJ.BinaryShadows Circuits

variable {m n : Nat} {L : IntLattice n} {a b w : IntVec n}
  {T : L.LeadingList a b w m} {P : List (Fin m)}

variable (D : Bulk T P) (E : Bulk T (List.finRange m))

/-- The preimage of the span of the selected labels in the full space of bits. -/
def subgroup (T : L.LeadingList a b w m) (P : List (Fin m)) : Code m :=
  addSub (kernel T (List.finRange m)) (On P)

include E in
theorem subgroup_linear (P : List (Fin m)) : Linear (subgroup T P) :=
  E.kernel_linear.addSub ⟨on_zero _, fun hx hy => on_plus hx hy⟩

/-- Two points in different bases representing the same rational vector. -/
def Common (x : IntVec D.r) (y : IntVec E.r) : Prop :=
  D.emb (ofInt x) = E.emb (ofInt y)

namespace Common

variable {D E} {x : IntVec D.r} {y : IntVec E.r}

theorem norm (h : Common D E x y) : D.M.normI x = E.M.normI y := by
  apply Rat.intCast_inj.mp
  rw [← D.emb_dotI, ← E.emb_dotI, h]

theorem part (h : Common D E x y) : D.M.IsPart D.B x ↔ E.M.IsPart E.B y := by
  have he : D.M.dotI D.B x = E.M.dotI E.B y := by
    apply Rat.intCast_inj.mp
    rw [← D.emb_dotI, ← E.emb_dotI, D.emb_B, E.emb_B, h]
  rw [IsPart, IsPart, h.norm, he]

theorem bitlift (h : Common D E x y) : BitLift T (E.emb (ofInt y)) (D.η x) :=
  h ▸ D.η_lifts x

theorem label (h : Common D E x y) : subgroup T P (E.η y) := by
  have hk := E.bitlift_same (E.η_on y) (on_full _) (E.η_lifts y) h.bitlift
  exact ⟨_, _, hk, D.η_on x, by simp [plus_assoc]⟩

theorem signs (h : Common D E x y) {c : Word m} (hc : Functional T.H (List.finRange m) c) :
    dot c (D.η x) = dot c (E.η y) :=
  (E.η_eval hc y (on_full _) h.bitlift).symm

theorem lift_eq (h : Common D E x y) :
    D.emb (ofInt (subInt D.B (smulInt 2 x))) = E.emb (ofInt (subInt E.B (smulInt 2 y))) := by
  rw [ofInt_sub, ofInt_sub, ofInt_smul, ofInt_smul, D.emb_sub, E.emb_sub,
    D.emb_B, E.emb_B, D.emb_smul, E.emb_smul, h]

end Common

theorem perp_external {x : IntVec D.r} (hx : D.M.IsPart D.B x) :
    Perp T (List.finRange m) (D.emb (ofInt x)) := by
  intro i _
  by_cases hi : i ∈ P
  · exact D.perp_part D.S.hb.left_shortest D.perp_B hx i hi
  obtain ⟨j, hj⟩ := D.survive i hi
  rw [← hj, D.emb_dot]
  exact D.M.U_orth D.S.hb.1 D.S.hb.2.1 (D.M.U_of_part hx) (D.S.f_mem j)

theorem promote {x : IntVec D.r} (hx : D.M.IsPart D.B x) :
    ∃ y, E.M.IsPart E.B y ∧ Common D E x y := by
  obtain ⟨y, hy⟩ := E.image _ (D.perp_external hx) _ (on_full _) (D.η_lifts x)
  have he : Common D E x y := hy.symm
  exact ⟨y, he.part.mp hx, he⟩

theorem restrict_part {y : IntVec E.r} (hy : E.M.IsPart E.B y)
    (hl : subgroup T P (E.η y)) : ∃ x, D.M.IsPart D.B x ∧ Common D E x y := by
  obtain ⟨r, d, hr, hd, he⟩ := hl
  have hb := E.bitlift_shift (E.η_on y) (E.η_lifts y) hr
  have hrd : E.η y ⊞ r = d := by rw [he, plus_comm r, plus_assoc, plus_self, plus_zero]
  rw [hrd] at hb
  have hp : Perp T P (E.emb (ofInt y)) := fun i _ => E.perp_external hy i (List.mem_finRange _)
  obtain ⟨x, hx⟩ := D.image _ hp d hd hb
  have h : Common D E x y := hx
  exact ⟨x, h.part.mpr hy, h⟩

theorem emb_zero : D.emb (zeroRat D.r) = zeroRat n := by
  have he := D.emb_smul 0 (zeroRat D.r)
  have hz : smulRat 0 (zeroRat D.r) = zeroRat D.r := by funext l; simp [zeroRat, smulRat]
  rw [hz] at he
  exact he.trans (by funext l; simp [zeroRat, smulRat])

/-- Every direction from the partial class can be tested after full projection. -/
theorem promote_direction {q : RatVec D.r} (hq : D.M.U D.B q) :
    ∃ v, D.emb q = E.emb v := by
  apply hq (fun u => ∃ v, D.emb u = E.emb v)
  · constructor
    · exact ⟨_, D.emb_zero.trans E.emb_zero.symm⟩
    · rintro u v ⟨x, hx⟩ ⟨y, hy⟩
      exact ⟨addRat x y, by rw [D.emb_add, E.emb_add, hx, hy]⟩
    · rintro c u ⟨x, hx⟩
      exact ⟨smulRat c x, by rw [D.emb_smul, E.emb_smul, hx]⟩
  · intro x hx
    obtain ⟨⟨p, rfl⟩, hn⟩ := D.M.mem_shortestLifts.mp hx
    obtain ⟨y, _, he⟩ := D.promote E (D.M.part_to_lift_iff.mpr hn)
    exact ⟨_, he.lift_eq⟩

end FJ.Lattices.LongShadows.IntLattice.LeadingList.Bulk
