import FJ.Lattices.LongShadows.FramesCommon

/-!
# The two eights

Halving each norm-four part gives the central axis. Subtracting this
and the old axis from a norm-three point gives an orthogonal unit vector.
The two possible choices in one fiber give opposite vectors. Interchanging
the external parts gives a second eight perpendicular to the first.
-/

namespace FJ.Lattices.LongShadows.IntLattice.Frames

variable {n k : Nat} {L : IntLattice n} {W : IntVec n}
variable {F G : Chart L W k} {i j : Fin k} {p q g h : Fin 7} {x y : IntVec n}

namespace Chart

noncomputable def center (F : Chart L W k) (i : Fin k) : RatVec n :=
  smulRat (1/2) (ofInt (F.base i))

noncomputable def offset (F : Chart L W k) (i : Fin k) (g : Fin 7) (x : IntVec n) : RatVec n :=
  subRat (subRat (ofInt x) (F.H.v i g)) (F.center i)

noncomputable def twin (F : Chart L W k) (i : Fin k) (g : Fin 7) : IntVec n :=
  Classical.choose (F.twin_exists i g)

theorem twin_spec (F : Chart L W k) (i : Fin k) (g : Fin 7) : F.Twin i g (F.twin i g) :=
  Classical.choose_spec (F.twin_exists i g)

noncomputable def d (F : Chart L W k) (i : Fin k) (g : Fin 7) : RatVec n :=
  F.offset i g (F.twin i g)

theorem center_axis (F : Chart L W k) (i j : Fin k) (g : Fin 7) :
    L.dotQ (F.center i) (F.H.v j g) = 0 := by
  rw [center, L.dotQ_smul_left, L.U_orth F.short_aw F.aw (L.U_of_part (F.base_part i))
    (F.H.mem j g), Rat.mul_zero]

theorem center_dot (F : Chart L W k) (i j : Fin k) :
    L.dotQ (F.center i) (F.center j) = if i = j then 1 else 0 := by
  rw [center, center, L.dotQ_smul_left, L.dotQ_smul_right, L.dotQ_ofInt, F.base_dot]
  split <;> simp only [Rat.intCast_ofNat] <;> grind

theorem center_other (F : Chart L W k) (i j : Fin k) :
    L.dotQ (F.center i) (F.swap.center j) = 0 := by
  rw [center, center, L.dotQ_smul_left, L.dotQ_smul_right, L.dotQ_ofInt, F.base_other,
    Rat.intCast_zero, Rat.mul_zero, Rat.mul_zero]

theorem center_W (F : Chart L W k) (i : Fin k) : L.dotQ (F.center i) (ofInt W) = 2 := by
  have hp : L.dotI W (F.base i) = L.normI (F.base i) := F.part_a (F.base_part i)
  rw [center, L.dotQ_smul_left, L.dotQ_comm, L.dotQ_ofInt, hp, F.base_norm, Rat.intCast_ofNat]
  grind

theorem center_double (F : Chart L W k) (i : Fin k) :
    ofInt (F.base i) = smulRat 2 (F.center i) := by
  funext t
  simp only [center, smulRat]
  grind

namespace Twin

open Classical

variable (X : F.Twin i g x)

include X

theorem center_dot (j : Fin k) :
    L.dotQ (ofInt x) (F.center j) = if i = j then 1 else 0 := by
  rw [center, L.dotQ_smul_right, L.dotQ_ofInt, X.base_dot]
  split <;> simp only [Rat.intCast_ofNat] <;> grind

theorem center_other (j : Fin k) : L.dotQ (ofInt x) (F.swap.center j) = 0 := by
  rw [center, L.dotQ_smul_right, L.dotQ_ofInt, X.base_other, Rat.intCast_zero, Rat.mul_zero]

theorem offset_axis (j : Fin k) (h : Fin 7) :
    L.dotQ (F.offset i g x) (F.H.v j h) = 0 := by
  rw [offset, L.dotQ_sub_left, L.dotQ_sub_left, X.dot_v, F.H.orth, F.center_axis]
  grind

theorem offset_center (j : Fin k) : L.dotQ (F.offset i g x) (F.center j) = 0 := by
  rw [offset, L.dotQ_sub_left, L.dotQ_sub_left, X.center_dot, F.center_dot,
    L.dotQ_comm (F.H.v i g), F.center_axis]
  grind

theorem offset_other (j : Fin k) : L.dotQ (F.offset i g x) (F.swap.center j) = 0 := by
  have h : L.dotQ (F.swap.center j) (F.H.v i g) = 0 := F.swap.center_axis j i g
  rw [offset, L.dotQ_sub_left, L.dotQ_sub_left, X.center_other, F.center_other,
    L.dotQ_comm (F.H.v i g), h]
  grind

theorem offset_W : L.dotQ (F.offset i g x) (ofInt W) = 0 := by
  have hp : L.dotI W x = L.normI x := X.part
  rw [offset, L.dotQ_sub_left, L.dotQ_sub_left, F.center_W, F.axis_W,
    L.dotQ_comm, L.dotQ_ofInt, hp, X.norm, Rat.intCast_ofNat]
  grind

theorem offset_dot (Y : F.Twin j h y) :
    L.dotQ (F.offset i g x) (F.offset j h y) =
      if i = j ∧ g = h then (if x = y then 1 else -1) else 0 := by
  change L.dotQ (F.offset i g x)
    (subRat (subRat (ofInt y) (F.H.v j h)) (F.center j)) = _
  rw [L.dotQ_sub_right, L.dotQ_sub_right, X.offset_axis, X.offset_center,
      offset, L.dotQ_sub_left, L.dotQ_sub_left, L.dotQ_ofInt, X.dot_twin Y,
      L.dotQ_comm _ (ofInt y), Y.dot_v, L.dotQ_comm _ (ofInt y), Y.center_dot]
  by_cases hij : i = j
  · subst j
    by_cases hgh : g = h
    · subst h
      by_cases hxy : x = y <;> simp [hxy] <;> grind
    · have hxy : x ≠ y := by
        intro he
        have h1 := X.own
        rw [he, Y.dot_v, if_neg (fun e => hgh e.2.symm)] at h1
        contradiction
      simp [hxy, hgh, Ne.symm hgh]
      grind
  · simp [hij, Ne.symm hij]
    grind

theorem offset_cross (Y : F.swap.Twin j h y) :
    L.dotQ (F.offset i g x) (F.swap.offset j h y) = 0 := by
  have he : L.dotQ (ofInt y) (F.H.v i g) = if j = i ∧ h = g then 1 else 0 := Y.dot_v i g
  have hc : L.dotQ (ofInt y) (F.center i) = 0 := Y.center_other i
  change L.dotQ (F.offset i g x)
    (subRat (subRat (ofInt y) (F.H.v j h)) (F.swap.center j)) = 0
  rw [L.dotQ_sub_right, L.dotQ_sub_right, X.offset_axis, X.offset_other,
      offset, L.dotQ_sub_left, L.dotQ_sub_left, L.dotQ_ofInt, X.dot_cross Y,
      L.dotQ_comm _ (ofInt y), he, L.dotQ_comm _ (ofInt y), hc]
  by_cases hij : i = j
  · subst j
    by_cases hgh : g = h
    · subst h
      simp
      grind
    · simp [hgh, Ne.symm hgh]
      grind
  · simp [hij, Ne.symm hij]
    grind

end Twin

theorem d_axis (F : Chart L W k) (i : Fin k) (g : Fin 7) (j : Fin k) (h : Fin 7) :
    L.dotQ (F.d i g) (F.H.v j h) = 0 :=
  (F.twin_spec i g).offset_axis j h

theorem d_center (F : Chart L W k) (i : Fin k) (g : Fin 7) (j : Fin k) :
    L.dotQ (F.d i g) (F.center j) = 0 :=
  (F.twin_spec i g).offset_center j

theorem d_other (F : Chart L W k) (i : Fin k) (g : Fin 7) (j : Fin k) :
    L.dotQ (F.d i g) (F.swap.center j) = 0 :=
  (F.twin_spec i g).offset_other j

theorem d_W (F : Chart L W k) (i : Fin k) (g : Fin 7) :
    L.dotQ (F.d i g) (ofInt W) = 0 :=
  (F.twin_spec i g).offset_W

theorem d_dot (F : Chart L W k) (i : Fin k) (g : Fin 7) (j : Fin k) (h : Fin 7) :
    L.dotQ (F.d i g) (F.d j h) = if i = j ∧ g = h then 1 else 0 := by
  unfold d
  rw [(F.twin_spec i g).offset_dot (F.twin_spec j h)]
  split
  · next e =>
      obtain ⟨rfl, rfl⟩ := e
      rw [if_pos rfl]
  · rfl

theorem d_cross (F : Chart L W k) (i : Fin k) (g : Fin 7) (j : Fin k) (h : Fin 7) :
    L.dotQ (F.d i g) (F.swap.d j h) = 0 :=
  (F.twin_spec i g).offset_cross (F.swap.twin_spec j h)

theorem d_double (F : Chart L W k) (i : Fin k) (g : Fin 7) :
    ∃ x, ofInt x = smulRat 2 (F.d i g) := by
  obtain ⟨t, ht⟩ := F.H.double i g
  refine ⟨subInt (subInt (smulInt 2 (F.twin i g)) t) (F.base i), ?_⟩
  rw [ofInt_sub, ofInt_sub, ofInt_smul, ht, F.center_double, Rat.intCast_ofNat]
  funext u
  simp only [d, offset, subRat, smulRat]
  grind

theorem ofInt_twin (F : Chart L W k) (i : Fin k) (g : Fin 7) :
    ofInt (F.twin i g) = addRat (addRat (F.H.v i g) (F.center i)) (F.d i g) := by
  funext u
  simp only [d, offset, subRat, addRat]
  grind

theorem Twin.offset_sign (X : F.Twin i g x) :
    F.offset i g x = F.d i g ∨ F.offset i g x = smulRat (-1) (F.d i g) := by
  open Classical in
  by_cases hx : x = F.twin i g
  · exact .inl (by rw [hx]; rfl)
  · right
    apply eq_unit (L := L)
    · rw [X.offset_dot X, if_pos ⟨rfl,rfl⟩, if_pos rfl]
    · rw [L.dotQ_smul_left, L.dotQ_smul_right, F.d_dot, if_pos ⟨rfl, rfl⟩]
      grind
    · rw [L.dotQ_smul_right, d, X.offset_dot (F.twin_spec i g), if_pos ⟨rfl,rfl⟩, if_neg hx]
      grind

end Chart

end FJ.Lattices.LongShadows.IntLattice.Frames
