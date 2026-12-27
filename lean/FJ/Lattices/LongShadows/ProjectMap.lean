import FJ.Lattices.LongShadows.ProjectStep

/-!
# Projection maps and polynomial tests

The maps between the rational spaces are adjoints. Both pull back
polynomials without increasing degree. Integrality of the coefficient on
the removed line suffices for an integral image in the projected basis.
-/

namespace FJ.Lattices.LongShadows.IntLattice

variable {n : Nat} {L : IntLattice n} {v : RatVec n}

/-! The `dotQ` spelling lets these rewrites be used without unfolding. -/

theorem dotQ_comm (L : IntLattice n) (x y : RatVec n) :
    L.dotQ x y = L.dotQ y x := L.bilin.dot_comm x y

theorem dotQ_add_left (L : IntLattice n) (x y z : RatVec n) :
    L.dotQ (addRat x y) z = L.dotQ x z + L.dotQ y z := L.bilin.dot_add_left x y z

theorem dotQ_add_right (L : IntLattice n) (x y z : RatVec n) :
    L.dotQ x (addRat y z) = L.dotQ x y + L.dotQ x z := L.bilin.dot_add_right x y z

theorem dotQ_sub_left (L : IntLattice n) (x y z : RatVec n) :
    L.dotQ (subRat x y) z = L.dotQ x z - L.dotQ y z := L.bilin.dot_sub_left x y z

theorem dotQ_sub_right (L : IntLattice n) (x y z : RatVec n) :
    L.dotQ x (subRat y z) = L.dotQ x y - L.dotQ x z := L.bilin.dot_sub_right x y z

theorem dotQ_smul_left (L : IntLattice n) (c : Rat) (x y : RatVec n) :
    L.dotQ (smulRat c x) y = c * L.dotQ x y := L.bilin.dot_smul_left c x y

theorem dotQ_smul_right (L : IntLattice n) (c : Rat) (x y : RatVec n) :
    L.dotQ x (smulRat c y) = c * L.dotQ x y := L.bilin.dot_smul_right c x y

namespace AxisProjection

variable (P : L.AxisProjection v)

theorem emb_inj {x y : RatVec P.r} (h : P.emb x = P.emb y) : x = y := by
  have he := congrArg P.proj h
  rw [P.proj_emb, P.proj_emb] at he
  exact he

theorem emb_zero : P.emb (zeroRat P.r) = zeroRat n := by
  have h := P.emb_smul 0 (zeroRat P.r)
  have he : smulRat 0 (zeroRat P.r) = zeroRat P.r := by funext i; simp [smulRat, zeroRat]
  rw [he] at h
  exact h.trans (by funext i; simp [smulRat, zeroRat])

theorem emb_sub (x y : RatVec P.r) :
    P.emb (subRat x y) = subRat (P.emb x) (P.emb y) := by
  have h := P.emb_add (subRat x y) y
  have he : addRat (subRat x y) y = x := by funext i; simp only [addRat, subRat]; grind
  rw [he] at h
  funext i
  have hi := congrFun h i
  simp only [addRat, subRat] at hi ⊢
  grind

theorem proj_add (x y : RatVec n) :
    P.proj (addRat x y) = addRat (P.proj x) (P.proj y) := by
  apply P.emb_inj
  rw [P.emb_add, P.emb_proj, P.emb_proj, P.emb_proj, L.dotQ_add_left]
  funext i
  simp only [addRat, subRat, smulRat]
  grind

theorem proj_smul (c : Rat) (x : RatVec n) :
    P.proj (smulRat c x) = smulRat c (P.proj x) := by
  apply P.emb_inj
  rw [P.emb_smul, P.emb_proj, P.emb_proj, L.dotQ_smul_left]
  funext i
  simp only [subRat, smulRat]
  grind

theorem proj_sub (x y : RatVec n) :
    P.proj (subRat x y) = subRat (P.proj x) (P.proj y) := by
  apply P.emb_inj
  rw [P.emb_sub, P.emb_proj, P.emb_proj, P.emb_proj, L.dotQ_sub_left]
  funext i
  simp only [subRat, smulRat]
  grind

theorem proj_v : P.proj v = zeroRat P.r := by
  apply P.emb_inj
  rw [P.emb_proj, P.unit, P.emb_zero]
  funext i
  simp [subRat, smulRat, zeroRat, Rat.sub_self]

theorem proj_dot_emb (x : RatVec n) (y : RatVec P.r) :
    P.M.dotQ (P.proj x) y = L.dotQ x (P.emb y) := by
  rw [← P.emb_dot, P.emb_proj, L.dotQ_sub_left, L.dotQ_smul_left,
    L.dotQ_comm v (P.emb y), P.emb_orth, Rat.mul_zero]
  grind

theorem proj_dot (x y : RatVec n) :
    P.M.dotQ (P.proj x) (P.proj y) = L.dotQ x y - L.dotQ x v * L.dotQ y v := by
  rw [P.proj_dot_emb, P.emb_proj, L.dotQ_sub_right, L.dotQ_smul_right, Rat.mul_comm]

theorem proj_int {x : IntVec n} {l : Int} (h : L.dotQ (ofInt x) v = (l : Rat)) :
    ∃ y, ofInt y = P.proj (ofInt x) := by
  have hi : ∃ y, P.emb (ofInt y) = P.emb (P.proj (ofInt x)) := by
    refine (P.image _).mpr ⟨P.emb_orth _, x, l, ?_⟩
    rw [P.emb_proj, h]
    funext i
    simp only [subRat, addRat]
    grind
  obtain ⟨y, hy⟩ := hi
  exact ⟨y, P.emb_inj hy⟩

theorem lift_coord (y : IntVec P.r) : L.dotQ (ofInt (P.lift y)) v = (P.η y : Rat) := by
  rw [P.lift_spec, L.dotQ_add_left, L.dotQ_smul_left, P.emb_orth,
    P.unit, Rat.zero_add, Rat.mul_one]

theorem proj_lift (y : IntVec P.r) : P.proj (ofInt (P.lift y)) = ofInt y := by
  rw [P.lift_spec, P.proj_add, P.proj_emb, P.proj_smul, P.proj_v]
  funext j
  simp [addRat, smulRat, zeroRat, Rat.add_zero]

theorem lift_inj {x y : IntVec P.r} (h : P.lift x = P.lift y) : x = y := by
  apply ofInt_inj
  rw [← P.proj_lift x, ← P.proj_lift y, h]

theorem poly_proj {d : Nat} {f : RatVec P.r → Rat} (hf : PolyFun P.r d f) :
    PolyFun n d (fun x => f (P.proj x)) := by
  induction hf with
  | const d c => exact PolyFun.const d c
  | coord d hd i =>
    obtain ⟨u, hu⟩ := P.M.bilin.exists_coord_dual i
    have he : (fun x => P.proj x i) = (fun x => L.dotQ x (P.emb u)) :=
      funext fun x => (hu _).symm.trans (P.proj_dot_emb x u)
    rw [he]
    exact PolyFun.mono hd (PolyFun.dot_form L.bilin _)
  | add _ _ h₁ h₂ => exact PolyFun.add h₁ h₂
  | smul c _ h => exact PolyFun.smul c h
  | mul _ _ h₁ h₂ => exact PolyFun.mul h₁ h₂
  | mono h _ h' => exact PolyFun.mono h h'

theorem poly_emb {d : Nat} {f : RatVec n → Rat} (hf : PolyFun n d f) :
    PolyFun P.r d (fun x => f (P.emb x)) := by
  induction hf with
  | const d c => exact PolyFun.const d c
  | coord d hd i =>
    obtain ⟨u, hu⟩ := L.bilin.exists_coord_dual i
    have he : (fun x => P.emb x i) = (fun x => P.M.dotQ x (P.proj u)) := by
      funext x
      rw [P.M.dotQ_comm, P.proj_dot_emb, L.dotQ_comm]
      exact (hu _).symm
    rw [he]
    exact PolyFun.mono hd (PolyFun.dot_form P.M.bilin _)
  | add _ _ h₁ h₂ => exact PolyFun.add h₁ h₂
  | smul c _ h => exact PolyFun.smul c h
  | mul _ _ h₁ h₂ => exact PolyFun.mul h₁ h₂
  | mono h _ h' => exact PolyFun.mono h h'

end AxisProjection

end FJ.Lattices.LongShadows.IntLattice
