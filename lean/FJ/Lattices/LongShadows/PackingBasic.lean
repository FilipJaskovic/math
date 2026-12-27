import FJ.Lattices.LongShadows.CircuitsBasic
import FJ.Lattices.LongShadows.ProjectPivot

/-!
# Simultaneous projection of a leading list

The ambient lattice may retain some unit axes. On those axes the new
reference vector has coordinate zero, so every shortest lift also has
coordinate zero. This permits exactly the same description by bit lifts
as when the axes are dropped from the ambient lattice.
-/

namespace FJ.Lattices.LongShadows.IntLattice.LeadingList

open Classical FJ.BinaryShadows Circuits

variable {m n : Nat} {L : IntLattice n} {a b w : IntVec n}
  {T : L.LeadingList a b w m} {P : List (Fin m)}

namespace Bulk

def Ortho (T : L.LeadingList a b w m) : Prop :=
  ∀ i j, L.dotQ (T.f i) (T.f j) = if i = j then 1 else 0

def flag (P : List (Fin m)) : Word m := fun i => decide (i ∈ P)

def Perp (T : L.LeadingList a b w m) (P : List (Fin m)) (u : RatVec n) : Prop :=
  ∀ i ∈ P, L.dotQ u (T.f i) = 0

/-- Adding the indicated axes brings a vector back into the original lattice. -/
def BitLift (T : L.LeadingList a b w m) (u : RatVec n) (x : Word m) : Prop :=
  ∃ z, ofInt z = addRat u (T.F (bits x))

theorem Ortho.coord (ho : Ortho T) (v : IntVec m) (i : Fin m) :
    L.dotQ (T.f i) (T.F v) = (v i : Rat) := by
  rw [L.dotQ_comm, T.F_dot, ← sumFinRat_single_eq i (fun j => (v j : Rat))]
  apply sumFinRat_congr
  intro j
  rw [ho j i]
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

theorem Ortho.H (ho : Ortho T) {v : IntVec m} (h : ∃ z, ofInt z = T.F v) : T.H v :=
  ⟨h, ho.coord v⟩

theorem Ortho.inj (ho : Ortho T) {i j : Fin m} (he : T.f i = T.f j) : i = j := by
  by_cases h : i = j
  · exact h
  have hh := ho i j
  rw [he, ho j j, if_pos rfl, if_neg h] at hh
  contradiction

theorem F_sub (T : L.LeadingList a b w m) (x y : IntVec m) :
    T.F (subInt x y) = subRat (T.F x) (T.F y) := by
  rw [show subInt x y = addInt x (negInt y) from by
    funext j; simp [subInt, addInt, negInt, Int.sub_eq_add_neg], T.F_add, T.F_neg]
  funext j
  simp only [addRat, negRat, subRat, Rat.sub_eq_add_neg]

theorem Perp.dot_F {u : RatVec n} (hp : Perp T P u) {x : Word m} (hx : On P x) :
    L.dotQ (T.F (bits x)) u = 0 := by
  rw [T.F_dot]
  apply sumFinRat_zero
  intro i
  cases h : x i with
  | false => simp [bits, h]
  | true => rw [L.dotQ_comm, hp i (hx i h), Rat.mul_zero]

theorem flag_on (P : List (Fin m)) : On P (flag P) := by
  intro i hi
  simpa [flag] using hi

theorem bit_false {x : Word m} (hx : On P x) {i : Fin m} (hi : i ∉ P) : x i = false := by
  cases h : x i
  · rfl
  · exact False.elim (hi (hx i h))

theorem bit_cases (x : Word m) (i : Fin m) : bits x i = 0 ∨ bits x i = 1 := by
  cases h : x i <;> simp [bits, h]

theorem bits_inj {x y : Word m} (h : bits x = bits y) : x = y := by
  funext i
  have hi := congrFun h i
  cases hx : x i <;> cases hy : y i <;> simp_all [bits]

theorem on_plus {x y : Word m} (hx : On P x) (hy : On P y) : On P (x ⊞ y) := by
  intro i hi
  by_cases h : i ∈ P
  · exact h
  · simp [bit_false hx h, bit_false hy h] at hi

theorem on_zero (P : List (Fin m)) : On P (zero m) := by
  intro i hi
  contradiction

/-- A new bit can be specified independently at an unused position. -/
theorem insert_bit {i : Fin m} (hi : i ∉ P) {x : Word m} (hx : On P x)
    {l : Int} (hl : l = 0 ∨ l = 1) :
    ∃ y : Word m, On (i :: P) y ∧ bits y = addInt (bits x) (smulInt l (unitInt i)) := by
  refine ⟨fun j => if j = i then decide (l = 1) else x j, ?_, ?_⟩
  · intro j hj
    by_cases h : j = i
    · simp [h]
    · exact List.mem_cons_of_mem _ (hx j (by simpa [h] using hj))
  · funext j
    by_cases h : j = i
    · subst j
      rcases hl with rfl | rfl <;> simp [bits, bit_false hx hi, addInt, smulInt, unitInt]
    · simp [bits, h, addInt, smulInt, unitInt]

theorem extract_bit {i : Fin m} {y : Word m} (hy : On (i :: P) y) :
    ∃ x : Word m, On P x ∧ bits y = addInt (bits x) (smulInt (bits y i) (unitInt i)) := by
  refine ⟨fun j => if j = i then false else y j, ?_, ?_⟩
  · intro j hj
    by_cases h : j = i
    · simp [h] at hj
    · exact (List.mem_cons.mp (hy j (by simpa [h] using hj))).resolve_left h
  · funext j
    by_cases h : j = i <;> simp [bits, h, addInt, smulInt, unitInt]

theorem bits_flag_cons {i : Fin m} (hi : i ∉ P) :
    bits (flag (i :: P)) = addInt (bits (flag P)) (unitInt i) := by
  funext j
  by_cases h : j = i <;> simp [bits, flag, h, hi, addInt, unitInt]

end Bulk

/-- The result of projecting a set of doubled axes. The two directions
of the image description also apply to points outside the two classes. -/
structure Bulk (T : L.LeadingList a b w m) (P : List (Fin m)) where
  ortho : Bulk.Ortho T
  nodup : P.Nodup
  two : ∀ i ∈ P, Two T.H i
  r : Nat
  M : IntLattice r
  emb : RatVec r → RatVec n
  emb_add : ∀ x y, emb (addRat x y) = addRat (emb x) (emb y)
  emb_smul : ∀ c y, emb (smulRat c y) = smulRat c (emb y)
  emb_dot : ∀ x y, L.dotQ (emb x) (emb y) = M.dotQ x y
  A : IntVec r
  B : IntVec r
  W : IntVec r
  emb_A : emb (ofInt A) = ofInt a
  emb_B : emb (ofInt B) = ofInt b
  emb_W : addRat (emb (ofInt W)) (T.F (bits (Bulk.flag P))) = ofInt w
  norm : M.normNat W + P.length = L.normNat w
  loss_b : M.loss B = L.loss b
  loss_w : M.loss W = L.loss w
  len : Nat
  S : M.LeadingList A B W len
  s_ortho : Bulk.Ortho S
  survive : ∀ i, i ∉ P → ∃ j, emb (S.f j) = T.f i
  source : ∀ j, ∃ i, i ∉ P ∧ emb (S.f j) = T.f i
  removed : ∀ i ∈ P, (∀ y, L.dotQ (emb y) (T.f i) = 0) ∨ ∃ t, emb (ofInt t) = T.f i
  preimage : ∀ y, ∃ x, On P x ∧ Bulk.BitLift T (emb (ofInt y)) x
  image : ∀ u, Bulk.Perp T P u → ∀ x, On P x → Bulk.BitLift T u x → ∃ y, emb (ofInt y) = u

namespace Bulk

variable (D : Bulk T P)

theorem emb_inj {x y : RatVec D.r} (h : D.emb x = D.emb y) : x = y := by
  have hz : D.M.dotQ (subRat x y) (subRat x y) = 0 := by
    rw [D.M.dotQ_sub_left, ← D.emb_dot, ← D.emb_dot, h]
    grind
  have he := (D.M.bilin.qform_eq_zero_iff _).mp hz
  funext i
  have hi : x i - y i = 0 := congrFun he i
  grind

theorem emb_sub (x y : RatVec D.r) :
    D.emb (subRat x y) = subRat (D.emb x) (D.emb y) := by
  have he : subRat x y = addRat x (smulRat (-1) y) := by
    funext j
    simp only [subRat, addRat, smulRat]
    grind
  rw [he, D.emb_add, D.emb_smul]
  funext j
  simp only [subRat, addRat, smulRat]
  grind

theorem emb_dotI (x y : IntVec D.r) :
    L.dotQ (D.emb (ofInt x)) (D.emb (ofInt y)) = (D.M.dotI x y : Rat) := by
  rw [D.emb_dot, D.M.dotQ_ofInt]

theorem norm_B : D.M.normNat D.B = L.normNat b := by
  have he : D.M.normI D.B = L.normI b := by
    apply Rat.intCast_inj.mp
    rw [← D.M.normQ_ofInt, ← L.normQ_ofInt]
    exact (D.emb_dot _ _).symm.trans (by rw [D.emb_B]; rfl)
  unfold normNat
  rw [he]

theorem perp_W : Perp T P (D.emb (ofInt D.W)) := by
  intro i hi
  have he := T.f_dot_w i
  rw [← D.emb_W, L.dotQ_add_right, D.ortho.coord, L.dotQ_comm] at he
  simp [bits, flag, hi] at he
  grind

theorem perp_B : Perp T P (D.emb (ofInt D.B)) := by
  rw [D.emb_B]
  exact fun i _ => L.U_orth T.hb.1 T.hb.2.1 (L.U_self b) (T.f_mem i)

theorem emb_BW :
    addRat (D.emb (ofInt (addInt D.B D.W))) (T.F (bits (flag P))) = ofInt (addInt b w) := by
  rw [ofInt_add, D.emb_add, D.emb_B, ofInt_add, ← D.emb_W]
  funext i
  exact Rat.add_assoc _ _ _

theorem perp_BW : Perp T P (D.emb (ofInt (addInt D.B D.W))) := by
  intro i hi
  rw [ofInt_add, D.emb_add, L.dotQ_add_left, D.perp_B i hi, D.perp_W i hi, Rat.add_zero]

/-- A retained unit has zero coordinate on every part of a shortest class
whose reference is orthogonal to that unit. -/
theorem perp_part {Z y : IntVec D.r} (hZ : D.M.IsShortest Z)
    (hz : Perp T P (D.emb (ofInt Z))) (hy : D.M.IsPart Z y) :
    Perp T P (D.emb (ofInt y)) := by
  intro i hi
  rcases D.removed i hi with h | ⟨t, ht⟩
  · exact h _
  have ht1 : D.M.normI t = 1 := by
    apply Rat.intCast_inj.mp
    rw [← D.M.normQ_ofInt]
    exact (D.emb_dot _ _).symm.trans (by rw [ht, D.ortho i i, if_pos rfl]; rfl)
  have ht0 : D.M.dotI Z t = 0 := by
    apply Rat.intCast_inj.mp
    rw [← D.emb_dotI, ht]
    exact hz i hi
  have hp := (D.M.isShortest_iff_parts Z).mp hZ (addInt y t)
  have hm := (D.M.isShortest_iff_parts Z).mp hZ (subInt y t)
  rw [D.M.dotI_add_right, D.M.normI_add] at hp
  rw [D.M.dotI_sub_right, D.M.normI_sub] at hm
  unfold IsPart at hy
  rw [← ht, D.emb_dotI, show D.M.dotI y t = 0 from by omega]
  rfl

end Bulk
end FJ.Lattices.LongShadows.IntLattice.LeadingList
