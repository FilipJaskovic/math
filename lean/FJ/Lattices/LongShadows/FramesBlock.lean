import FJ.Lattices.LongShadows.FramesHalf
import FJ.Lattices.LongShadows.ModelFrame

/-!
# Indexing the recovered axes as a rank-23 block

The model orders the coordinates by their five-bit labels. Indices
0 through 6 are the old seven, 7 through 14 and 15 through 22 are the
two eights. We retain the block index throughout the orthogonality proof.
-/

namespace FJ.Lattices.LongShadows.IntLattice.Frames

variable {n k : Nat} {L : IntLattice n} {W : IntVec n}
variable {F : Chart L W k} {i : Fin k}

def posA (g : Fin 8) : Fin 23 := ⟨7 + g.val, by omega⟩
def posB (g : Fin 8) : Fin 23 := ⟨15 + g.val, by omega⟩

theorem posA_succ : ∀ g : Fin 7, posA g.succ = Model.aPos g := by decide
theorem posB_succ : ∀ g : Fin 7, posB g.succ = Model.bPos g := by decide

private theorem eq_v : ∀ g h, Model.v g = Model.v h ↔ g = h := by decide
private theorem eq_A : ∀ g h, posA g = posA h ↔ g = h := by decide
private theorem eq_B : ∀ g h, posB g = posB h ↔ g = h := by decide
private theorem ne_vA : ∀ g h, Model.v g ≠ posA h := by decide
private theorem ne_vB : ∀ g h, Model.v g ≠ posB h := by decide
private theorem ne_AB : ∀ g h, posA g ≠ posB h := by decide

theorem cases23 {P : Fin 23 → Prop} (hv : ∀ g, P (Model.v g)) (ha : ∀ g, P (posA g))
    (hb : ∀ g, P (posB g)) : ∀ j, P j := by
  have hall : ∀ j, (∃ g, j = Model.v g) ∨ (∃ g, j = posA g) ∨ ∃ g, j = posB g := by decide
  intro j
  rcases hall j with ⟨g, rfl⟩ | ⟨g, rfl⟩ | ⟨g, rfl⟩
  · exact hv g
  · exact ha g
  · exact hb g

namespace Chart

noncomputable def eight (F : Chart L W k) (i : Fin k) : Fin 8 → RatVec n :=
  Fin.cases (F.center i) (F.d i)

theorem eight_axis (F : Chart L W k) (i : Fin k) (g : Fin 8) (j : Fin k) (h : Fin 7) :
    L.dotQ (F.eight i g) (F.H.v j h) = 0 := by
  cases g using Fin.cases
  · exact F.center_axis i j h
  · next g => exact F.d_axis i g j h

theorem eight_dot (F : Chart L W k) (i : Fin k) (g : Fin 8) (j : Fin k) (h : Fin 8) :
    L.dotQ (F.eight i g) (F.eight j h) = if i = j ∧ g = h then 1 else 0 := by
  cases g using Fin.cases <;> cases h using Fin.cases
  · simp only [eight, Fin.cases_zero, F.center_dot, and_true]
  · next h =>
      rw [L.dotQ_comm, if_neg (fun e => Fin.succ_ne_zero h e.2.symm)]
      exact F.d_center j h i
  · next g =>
      rw [if_neg (fun e => Fin.succ_ne_zero g e.2)]
      exact F.d_center i g j
  · simp only [eight, Fin.cases_succ, F.d_dot, Fin.succ_inj]

theorem eight_cross (F : Chart L W k) (i : Fin k) (g : Fin 8) (j : Fin k) (h : Fin 8) :
    L.dotQ (F.eight i g) (F.swap.eight j h) = 0 := by
  cases g using Fin.cases <;> cases h using Fin.cases
  · exact F.center_other i j
  · next h =>
      rw [L.dotQ_comm]
      exact F.swap.d_other j h i
  · next g => exact F.d_other i g j
  · next g h => exact F.d_cross i g j h

theorem eight_double (F : Chart L W k) (i : Fin k) (g : Fin 8) :
    ∃ x, ofInt x = smulRat 2 (F.eight i g) := by
  cases g using Fin.cases
  · exact ⟨_, F.center_double i⟩
  · next g => exact F.d_double i g

theorem eight_W (F : Chart L W k) (i : Fin k) (g : Fin 8) :
    L.dotQ (ofInt W) (F.eight i g) = ((if g = 0 then 2 else 0 : Int) : Rat) := by
  rw [L.dotQ_comm]
  cases g using Fin.cases
  · rw [if_pos rfl, Rat.intCast_ofNat]
    exact F.center_W i
  · next g =>
      rw [if_neg (Fin.succ_ne_zero _), Rat.intCast_zero]
      exact F.d_W i g

/-- The order of the axes is the order of the labels in the model. -/
noncomputable def block (F : Chart L W k) (i : Fin k) (t : Fin 23) : RatVec n :=
  if h : t.val < 7 then F.H.v i ⟨t.val, h⟩
  else if h' : t.val < 15 then F.eight i ⟨t.val - 7, by omega⟩
  else F.swap.eight i ⟨t.val - 15, by omega⟩

theorem block_v (F : Chart L W k) (i : Fin k) (g : Fin 7) :
    F.block i (Model.v g) = F.H.v i g := by
  simp [block, Model.v]

theorem block_A (F : Chart L W k) (i : Fin k) (g : Fin 8) :
    F.block i (posA g) = F.eight i g := by
  have hh : 7 + g.val < 15 := by omega
  simp [block, posA, hh, show ¬ 7 + g.val < 7 by omega]

theorem block_B (F : Chart L W k) (i : Fin k) (g : Fin 8) :
    F.block i (posB g) = F.swap.eight i g := by
  have hh : ¬15 + g.val < 7 := by omega
  simp [block, posB, hh, show ¬ 15 + g.val < 15 by omega]

theorem block_dot (F : Chart L W k) (i j : Fin k) (u v : Fin 23) :
    L.dotQ (F.block i u) (F.block j v) = if i = j ∧ u = v then 1 else 0 := by
  revert u v
  apply cases23 <;> intro g <;> apply cases23 <;> intro h
  · simp only [F.block_v, F.H.orth, eq_v]
  · rw [F.block_v, F.block_A, L.dotQ_comm, F.eight_axis,
      if_neg (fun e => ne_vA _ _ e.2)]
  · rw [F.block_v, F.block_B, L.dotQ_comm, if_neg (fun e => ne_vB _ _ e.2)]
    exact F.swap.eight_axis j h i g
  · rw [F.block_A, F.block_v, F.eight_axis, if_neg (fun e => ne_vA _ _ e.2.symm)]
  · simp only [F.block_A, F.eight_dot, eq_A]
  · rw [F.block_A, F.block_B, F.eight_cross, if_neg (fun e => ne_AB _ _ e.2)]
  · rw [F.block_B, F.block_v, if_neg (fun e => ne_vB _ _ e.2.symm)]
    exact F.swap.eight_axis i g j h
  · rw [F.block_B, F.block_A, L.dotQ_comm, F.eight_cross, if_neg (fun e => ne_AB _ _ e.2.symm)]
  · simp only [F.block_B, F.swap.eight_dot, eq_B]

theorem block_double (F : Chart L W k) (i : Fin k) :
    ∀ j, ∃ x, ofInt x = smulRat 2 (F.block i j) := by
  apply cases23 <;> intro g
  · rw [F.block_v]
    exact F.H.double i g
  · rw [F.block_A]
    exact F.eight_double i g
  · rw [F.block_B]
    exact F.swap.eight_double i g

theorem block_W (F : Chart L W k) (i : Fin k) :
    ∀ j, L.dotQ (ofInt W) (F.block i j) = (Model.W j : Rat) := by
  have hv : ∀ g, Model.W (Model.v g) = 1 := by decide
  have ha : ∀ g, Model.W (posA g) = if g = 0 then 2 else 0 := by decide
  have hb : ∀ g, Model.W (posB g) = if g = 0 then 2 else 0 := by decide
  apply cases23 <;> intro g
  · rw [F.block_v, L.dotQ_comm, F.axis_W, hv, Rat.intCast_one]
  · rw [F.block_A, F.eight_W, ha]
  · rw [F.block_B, F.swap.eight_W, hb]

theorem line_triple (F : Chart L W k) (i : Fin k) (g h r : Fin 7)
    (hx : (g.val + 1) ^^^ (h.val + 1) = r.val + 1) :
    ∃ x, ofInt x = addRat (addRat (F.block i (Model.v g)) (F.block i (Model.v h)))
      (F.block i (Model.v r)) := by
  obtain ⟨hgh, hgr, hhr, p, hp⟩ := line_of_xor g h r hx
  refine ⟨F.H.trio i p, ?_⟩
  rw [F.block_v, F.block_v, F.block_v, F.H.ofInt_trio]
  funext t
  let f := fun u => F.H.v i u t
  change sumFinRat (fun u => if line p u then f u else 0) = f g + f h + f r
  have he : sumFinRat (fun u => (if u = g then f u else 0) +
      (if u = h then f u else 0) + (if u = r then f u else 0)) = f g + f h + f r := by
    rw [sumFinRat_add, sumFinRat_add, sumFinRat_single, sumFinRat_single, sumFinRat_single]
  apply Eq.trans _ he
  apply sumFinRat_congr
  intro u
  have hu := hp u
  grind

theorem first_triple (F : Chart L W k) (i : Fin k) (g : Fin 7) :
    ∃ x, ofInt x = addRat (addRat (F.block i (Model.v g)) (F.block i 7))
      (F.block i (Model.aPos g)) := by
  rw [F.block_v, ← posA_succ, F.block_A, show (7 : Fin 23) = posA 0 by rfl, F.block_A]
  exact ⟨_, F.ofInt_twin i g⟩

theorem second_triple (F : Chart L W k) (i : Fin k) (g : Fin 7) :
    ∃ x, ofInt x = addRat (addRat (F.block i (Model.v g)) (F.block i 15))
      (F.block i (Model.bPos g)) := by
  rw [F.block_v, ← posB_succ, F.block_B, show (15 : Fin 23) = posB 0 by rfl, F.block_B]
  exact ⟨_, F.swap.ofInt_twin i g⟩

private theorem span_subspace (f : Fin 23 → RatVec n) : IsRatSubspace (Model.InSpan f) := by
  constructor
  · refine ⟨zeroRat 23, ?_⟩
    funext j
    exact (sumFinRat_zero _ (fun i => Rat.zero_mul (f i j))).symm
  · rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    refine ⟨addRat x y, ?_⟩
    funext j
    simp only [linCombRat, addRat, Rat.add_mul, sumFinRat_add]
  · rintro c _ ⟨x, rfl⟩
    refine ⟨smulRat c x, ?_⟩
    funext j
    simp only [linCombRat, smulRat, Rat.mul_assoc, sumFinRat_mul_left]

private theorem span_axis (f : Fin 23 → RatVec n) (i : Fin 23) : Model.InSpan f (f i) := by
  refine ⟨unitRat i, ?_⟩
  funext j
  symm
  apply Eq.trans _ (sumFinRat_single i (fun r => f r j))
  apply sumFinRat_congr
  intro r
  by_cases hr : r = i <;> simp [unitRat, hr]

theorem Exterior.span {x : RatVec n} (hx : F.Exterior i x) : Model.InSpan (F.block i) x := by
  have ha (u : Fin 8) : Model.InSpan (F.block i) (F.eight i u) := by
    rw [← F.block_A]
    exact span_axis _ _
  have hb (u : Fin 8) : Model.InSpan (F.block i) (F.swap.eight i u) := by
    rw [← F.block_B]
    exact span_axis _ _
  exact hx _ (span_subspace _) (ha 0) (fun g => ha g.succ) (hb 0) (fun g => hb g.succ)

theorem Plane.span {x : IntVec n} {p : Fin 7} (X : F.Plane i p x) :
    Model.InSpan (F.block i) (ofInt x) := by
  have hU := span_subspace (F.block i)
  apply of_sub_mem hU X.residual.span
  apply hU.smul_mem
  rw [F.H.ofInt_four]
  have he : mask (F.H.v i) (outside p) = total
      (fun g => if outside p g then F.H.v i g else zeroRat n) := by
    funext t
    apply sumFinRat_congr
    intro g
    cases hg : outside p g <;> simp [hg, zeroRat]
  rw [he]
  apply hU.fin_sum_mem
  intro g
  split
  · rw [← F.block_v]
    exact span_axis _ _
  · exact hU.zero_mem

end Chart

/-- The parity of a doubled coordinate. -/
private def ParityBit (r : Int) (z : Rat) : Prop :=
  ∃ h : Int, 2 * z = (h : Rat) ∧ h % 2 = r

private theorem parity_zero : ParityBit 0 0 := ⟨0, Rat.mul_zero _, rfl⟩
private theorem parity_one : ParityBit 0 1 := ⟨2, Rat.mul_one _, rfl⟩

private theorem parity_half {z : Rat} (h : SignedHalf z) : ParityBit 1 z := by
  rcases h with rfl | rfl
  · exact ⟨1, by rw [Rat.intCast_one]; grind, rfl⟩
  · exact ⟨-1, by rw [Rat.intCast_neg, Rat.intCast_one]; grind, rfl⟩

private theorem plane_row : ∀ r : Fin 5, r.val < 3 → ∃ p : Fin 7, ∀ g,
    Model.row r (Model.v g) = if line p g then 0 else 1 := by decide +kernel

namespace Chart

namespace Half

variable {x : IntVec n}

private theorem own_eight (X : F.Half i x) (g : Fin 8) :
    ParityBit 1 (L.dotQ (ofInt x) (F.eight i g)) := by
  cases g using Fin.cases
  · exact parity_half (.inl X.center)
  · next g => exact parity_half (X.dir g)

private theorem other_eight (X : F.Half i x) (g : Fin 8) :
    ParityBit 0 (L.dotQ (ofInt x) (F.swap.eight i g)) := by
  cases g using Fin.cases
  · change ParityBit 0 (L.dotQ (ofInt x) (F.swap.center i))
    rw [X.other]
    exact parity_one
  · next g =>
      change ParityBit 0 (L.dotQ (ofInt x) (F.swap.d i g))
      rw [X.other_dir]
      exact parity_zero

private theorem first_row (X : F.Half i x) :
    ∀ j, ParityBit (Model.row 3 j) (L.dotQ (ofInt x) (F.block i j)) := by
  have hv : ∀ g, Model.row 3 (Model.v g) = 0 := by decide
  have ha : ∀ g, Model.row 3 (posA g) = 1 := by decide
  have hb : ∀ g, Model.row 3 (posB g) = 0 := by decide
  apply cases23 <;> intro g
  · rw [hv, F.block_v, X.axis]
    exact parity_zero
  · rw [ha, F.block_A]
    exact X.own_eight g
  · rw [hb, F.block_B]
    exact X.other_eight g

private theorem second_row (X : F.swap.Half i x) :
    ∀ j, ParityBit (Model.row 4 j) (L.dotQ (ofInt x) (F.block i j)) := by
  have hv : ∀ g, Model.row 4 (Model.v g) = 0 := by decide
  have ha : ∀ g, Model.row 4 (posA g) = 0 := by decide
  have hb : ∀ g, Model.row 4 (posB g) = 1 := by decide
  apply cases23 <;> intro g
  · rw [hv, F.block_v, show L.dotQ (ofInt x) (F.H.v i g) = 0 from X.axis g]
    exact parity_zero
  · rw [ha, F.block_A]
    exact X.other_eight g
  · rw [hb, F.block_B]
    exact X.own_eight g

end Half

private theorem eight_mask (F : Chart L W k) (i : Fin k) (r : Fin 5) (hr : 3 ≤ r.val) :
    ∃ x, L.IsPart W x ∧ Model.InSpan (F.block i) (ofInt x) ∧
      ∀ j, ParityBit (Model.row r j) (L.dotQ (ofInt x) (F.block i j)) := by
  have he : r = 3 ∨ r = 4 := by omega
  rcases he with rfl | rfl
  · obtain ⟨x, X⟩ := F.half i
    exact ⟨x, X.part, X.exterior.span, X.first_row⟩
  · obtain ⟨x, X⟩ := F.swap.half i
    have hex : F.Exterior i (ofInt x) := fun U hU h0 hd h0' hd' =>
      X.exterior U hU h0' hd' h0 hd
    exact ⟨x, X.part, hex.span, X.second_row⟩

private theorem plane_mask (F : Chart L W k) (i : Fin k) (r : Fin 5) (hr : r.val < 3) :
    ∃ x, L.IsPart W x ∧ Model.InSpan (F.block i) (ofInt x) ∧
      ∀ j : Fin 23, j.val < 7 → ParityBit (Model.row r j) (L.dotQ (ofInt x) (F.block i j)) := by
  obtain ⟨p, hp⟩ := plane_row r hr
  obtain ⟨x, X⟩ := F.plane i p
  refine ⟨x, X.part, X.span, ?_⟩
  intro j hj
  let g : Fin 7 := ⟨j.val, hj⟩
  change ParityBit (Model.row r (Model.v g)) (L.dotQ (ofInt x) (F.block i (Model.v g)))
  rw [hp, F.block_v, X.axis]
  split
  · exact parity_zero
  · exact parity_half (.inl rfl)

/-- The recovered rows and axes satisfy the recognition criterion of §7. -/
theorem frame (F : Chart L W k) (i : Fin k) : Model.Frame L W (F.block i) where
  orth := fun u v => by simp only [F.block_dot, true_and]
  doubles := F.block_double i
  line := F.line_triple i
  first := F.first_triple i
  second := F.second_triple i
  coord := F.block_W i
  eightMask := F.eight_mask i
  planeMask := F.plane_mask i

theorem block_orth (F : Chart L W k) (i j : Fin k) (hij : i ≠ j) (u v : Fin 23) :
    L.dotQ (F.block i u) (F.block j v) = 0 := by
  rw [F.block_dot, if_neg (fun e => hij e.1)]

end Chart

end FJ.Lattices.LongShadows.IntLattice.Frames
