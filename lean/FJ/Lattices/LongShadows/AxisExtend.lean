import FJ.Lattices.LongShadows.AxisMap

/-!
# Lifting a generator of a label coset

In a projection the kernel on the original labels gains exactly one
generator. A winning branch extends the old character to this subgroup.
For the odd branch the character of the pivot coordinate cancels the
extra parity factor on old relations.
-/
namespace FJ.Lattices.LongShadows.IntLattice

variable {m n : Nat} {L : IntLattice n} {J : IntVec m → Prop}
  {a b w : IntVec n} {v : RatVec n} {ξ : SignChar n}

namespace SignChar

/-- Multiply by the sign of a single coordinate. -/
def flipAxis (χ : SignChar m) (i : Fin m) : SignChar m where
  val x := χ.val x * (if x i % 2 = 0 then 1 else -1)
  pm := by
    intro x
    have := χ.pm x
    split <;> omega
  add := by
    intro x y
    rw [χ.add]
    simp only [addInt]
    by_cases h : (x i + y i) % 2 = 0 <;> by_cases hx : x i % 2 = 0 <;>
      by_cases hy : y i % 2 = 0 <;> simp only [h, hx, hy, if_true, if_false] <;> first | omega | grind

end SignChar

namespace AxisMap

variable (A : AxisMap L J) {i j : Fin m} (hi : ¬J (unitInt i))
  (he : v = A.F (unitInt i))

include hi he

theorem emb_proj (P : L.AxisProjection v) (x : IntVec m) :
    P.emb (P.proj (A.F x)) = subRat (A.F x) (smulRat (x i : Rat) v) := by
  rw [P.emb_proj, show L.dotQ (A.F x) v = (x i : Rat) by rw [he, A.coord i hi]]

theorem emb_proj_other (P : L.AxisProjection v) (hne : j ≠ i) :
    P.emb (P.proj (A.F (unitInt j))) = A.F (unitInt j) := by
  rw [A.emb_proj hi he, unitInt]
  funext k
  simp only [subRat, smulRat, if_neg (Ne.symm hne)]
  grind

theorem projected_int (P : L.AxisProjection v) {x : IntVec m} (hx : J x) :
    ∃ y, ofInt y = P.proj (A.F x) := by
  obtain ⟨z, hz⟩ := (A.integral _).mp hx
  rw [← hz]
  apply P.proj_int (l := x i)
  rw [hz, he, A.coord i hi]

theorem projected_integral (P : L.AxisProjection v) (x : IntVec m) :
    labelJoin J i x ↔ ∃ y, ofInt y = P.proj (A.F x) := by
  constructor
  · rintro (hx | hx)
    · exact A.projected_int hi he P hx
    · obtain ⟨y, hy⟩ := A.projected_int hi he P hx
      refine ⟨y, hy.trans ?_⟩
      rw [A.sub, P.proj_sub, ← he, P.proj_v]
      funext j
      simp only [subRat, zeroRat]
      grind
  · rintro ⟨y, hy⟩
    let l := P.η y - x i
    have hv : J (smulInt 2 (unitInt i)) := by
      refine (A.integral _).mpr ⟨P.twice, ?_⟩
      rw [A.smul, P.twice_spec, he]
      rfl
    have hx : J (addInt x (smulInt l (unitInt i))) := by
      refine (A.integral _).mpr ⟨P.lift y, ?_⟩
      rw [P.lift_spec, hy, A.emb_proj hi he, A.add, A.smul, ← he]
      funext k
      simp only [addRat, subRat, smulRat, l, Rat.intCast_sub]
      grind
    have hs := labelJoin_subgroup A.subgroup hv
    have h := hs.sub_mem (Or.inl hx) (hs.smul_mem l (labelJoin_pivot A.subgroup i))
    have hcancel : subInt (addInt x (smulInt l (unitInt i))) (smulInt l (unitInt i)) = x := by
      funext k
      simp [addInt, subInt]
    rwa [hcancel] at h

/-- Keep the original domain and compose with the current orthogonal projection. -/
noncomputable def after (P : L.ProjectStep a b w v ξ) : AxisMap P.M (labelJoin J i) where
  F x := P.proj (A.F x)
  add x y := by rw [A.add, P.proj_add]
  smul c x := by rw [A.smul, P.proj_smul]
  integral := A.projected_integral hi he P.toAxisProjection
  coord := by
    intro j hj x
    have hj₀ : ¬J (unitInt j) := fun h => hj (Or.inl h)
    have hne : j ≠ i := fun h => hj (h.symm ▸ labelJoin_pivot A.subgroup i)
    rw [P.proj_dot_emb, A.emb_proj_other hi he P.toAxisProjection hne, A.coord _ hj₀]
  offset := if P.stepLength % 2 = 0 then A.offset else A.offset.flipAxis i
  fresh := by
    intro j hj
    have h₀ := A.fresh j (fun h => hj (Or.inl h))
    have hne : i ≠ j := fun h => hj (h ▸ labelJoin_pivot A.subgroup i)
    split
    · exact h₀
    · simp [SignChar.flipAxis, h₀, unitInt, hne]

variable (P : L.ProjectStep a b w v ξ)

theorem after_F (x : IntVec m) :
    (A.after hi he P).F x = P.proj (A.F x) := rfl

theorem after_sign {x : IntVec m} (hx : J x) :
    (A.after hi he P).sign P.winner x = A.sign ξ x := by
  obtain ⟨z, hz⟩ := (A.integral _).mp hx
  obtain ⟨y, hy⟩ := A.projected_int hi he P.toAxisProjection hx
  have hc : ofInt z = addRat (P.emb (ofInt y)) (smulRat (x i : Rat) v) := by
    rw [hz, hy, A.emb_proj hi he]
    funext j
    simp only [addRat, subRat]
    grind
  obtain ⟨h₀, h₁⟩ := P.compat y z (x i) hc
  rw [(A.after hi he P).sign_eq P.winner (z := y) hy, A.sign_eq ξ hz]
  by_cases h : P.stepLength % 2 = 0
  · simp only [after, ProjectStep.winner, if_pos h, h₀]
  · simp only [after, ProjectStep.winner, if_neg h, h₁, SignChar.flipAxis]
    split <;> grind

/-- The extension takes the pivot to the sign of the winning branch. -/
theorem after_pivot :
    (A.after hi he P).sign P.winner (unitInt i) =
      if P.stepLength % 2 = 0 then 1 else -1 := by
  have hz : ofInt (zeroInt P.r) = (A.after hi he P).F (unitInt i) := by
    rw [A.after_F, ← he, P.proj_v, ofInt_zero]
  rw [(A.after hi he P).sign_eq P.winner hz, P.winner.val_zero, Int.mul_one]
  by_cases h : P.stepLength % 2 = 0 <;>
    simp [after, h, SignChar.flipAxis, A.fresh i hi, unitInt]

/-- For another newly integral position the positive extension evaluates
the difference of the two labels. -/
theorem positive_sign (hj : ¬J (unitInt j)) (hne : j ≠ i)
    {t : IntVec P.r} (ht : ofInt t = P.proj (A.F (unitInt j))) :
    P.χ₀.val t = A.sign ξ (subInt (unitInt j) (unitInt i)) := by
  have hx : J (subInt (unitInt j) (unitInt i)) :=
    ((A.projected_integral hi he P.toAxisProjection _).mpr ⟨t, ht⟩).resolve_left hj
  obtain ⟨x, ex⟩ := (A.integral _).mp hx
  have hc : ofInt x = addRat (P.emb (ofInt t)) (smulRat ((-1 : Int) : Rat) v) := by
    rw [ht, A.emb_proj_other hi he P.toAxisProjection hne, ex, A.sub, he]
    funext k
    simp only [subRat, addRat, smulRat]
    grind
  rw [(P.compat t x (-1) hc).1, A.sign_eq ξ ex, A.offset.val_sub,
    A.fresh _ hj, A.fresh _ hi, Int.one_mul, Int.one_mul]

end AxisMap
end FJ.Lattices.LongShadows.IntLattice
