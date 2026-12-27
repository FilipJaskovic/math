import FJ.Lattices.LongShadows.FacesBasic
import FJ.Lattices.LongShadows.LayerSpace

/-!
# Leading lists and their relation subgroup

A leading list records two matched representatives of each projected form.
No independence or orthogonality of the projected forms is assumed.
-/
namespace FJ.Lattices.LongShadows.IntLattice

open Classical

variable {n m : Nat} (L : IntLattice n)

/-- A list as in (choose). The length is explicit so it can also index other data. -/
structure LeadingList (a b w : IntVec n) (m : Nat) where
  ha : L.ExternalFor a w
  hb : L.ExternalFor b w
  hab : L.dotI a b = 0
  hshort : L.IsShortest (addInt (addInt a b) w)
  length_eq : m = L.sigma w
  p : Fin m → IntVec n
  q : Fin m → IntVec n
  f : Fin m → RatVec n
  p_first : ∀ i, L.FirstLayer a w (p i)
  q_first : ∀ i, L.FirstLayer b w (q i)
  matched : ∀ i, L.dotI (p i) (q i) = 1
  p_proj : ∀ i, L.projU w (ofInt (p i)) = f i
  q_proj : ∀ i, L.projU w (ofInt (q i)) = f i
  moment : sumListRat ((L.shortestLifts w).map fun x =>
    L.ordinarySign w x * finProdRat (fun i => L.dotQ (f i) (ofInt x))) ≠ 0

namespace LeadingList

variable {L} {a b w : IntVec n} (T : L.LeadingList a b w m)

include T in
theorem hw : L.IsShortest w := T.ha.right_shortest

theorem f_mem (i : Fin m) : L.U w (T.f i) := by
  rw [← T.p_proj]
  exact L.projU_mem _ _

theorem p_dot (i : Fin m) {z : RatVec n} (hz : L.U w z) :
    L.dotQ (ofInt (T.p i)) z = L.dotQ (T.f i) z := by
  rw [← T.p_proj, L.projU_dot _ hz]

theorem q_dot (i : Fin m) {z : RatVec n} (hz : L.U w z) :
    L.dotQ (ofInt (T.q i)) z = L.dotQ (T.f i) z := by
  rw [← T.q_proj, L.projU_dot _ hz]

def s (x : IntVec n) (i : Fin m) : Rat := L.dotQ (T.f i) (ofInt x)

theorem s_eq_dotI {x : IntVec n} (hx : x ∈ L.shortestLifts w) (i : Fin m) :
    T.s x i = (L.dotI (T.p i) x : Rat) := by
  rw [s, ← T.p_dot i (L.U_of_lift hx), L.dotQ_ofInt]

theorem s_sign {x : IntVec n} (hx : x ∈ L.shortestLifts w) (i : Fin m) :
    T.s x i = 1 ∨ T.s x i = -1 := by
  rw [T.s_eq_dotI hx]
  rcases (T.p_first i).sign T.ha hx with h | h <;> simp [h]

theorem f_dot_w (i : Fin m) : L.dotQ (T.f i) (ofInt w) = 1 := by
  rw [← T.p_dot i (L.U_self w), L.dotQ_ofInt, (T.p_first i).2]
  rfl

/-- The modified ordinary sign. -/
def eps (x : IntVec n) : Rat := L.ordinarySign w x * finProdRat (T.s x)

/-- Common signed mass per full pattern. -/
noncomputable def A : Rat :=
  sumListRat ((L.shortestLifts w).map T.eps) / (2 : Rat) ^ m

theorem two_pow_ne_zero (k : Nat) : (2 : Rat) ^ k ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Rat.pow_succ]
    grind

theorem A_ne_zero : T.A ≠ 0 := by
  have hn : (2 : Rat) ^ m ≠ 0 := two_pow_ne_zero m
  intro h
  have hmul := rat_div_mul_cancel (a := sumListRat ((L.shortestLifts w).map T.eps)) hn
  change T.A * _ = _ at hmul
  rw [h, Rat.zero_mul] at hmul
  exact T.moment hmul.symm

/-- Integral sign coordinates of a half difference. -/
def h (z : IntVec n) (i : Fin m) : Int := L.dotI (T.p i) z

theorem h_cast {z : IntVec n} (hz : L.U w (ofInt z)) (i : Fin m) :
    (T.h z i : Rat) = L.dotQ (T.f i) (ofInt z) := by
  rw [h, ← L.dotQ_ofInt, T.p_dot i hz]

/-- The signed mass on a face with prescribed half difference. -/
noncomputable def faceMass (z : IntVec n) : Rat :=
  sumListRat ((L.shortestLifts w).map fun x =>
    if L.dotI x z = L.normI z then T.eps x else 0)

/-- Extend the list linearly to integer coefficient vectors. -/
def F (v : IntVec m) : RatVec n := linCombRat (ofInt v) T.f

/-- A relation requires integrality and agreement with every projected coordinate. -/
def H (v : IntVec m) : Prop :=
  (∃ z, ofInt z = T.F v) ∧ ∀ i, L.dotQ (T.f i) (T.F v) = (v i : Rat)

/-- Integral representative on the relation subgroup, extended by zero elsewhere. -/
noncomputable def lift (v : IntVec m) : IntVec n :=
  if hv : T.H v then Classical.choose hv.1 else zeroInt n

theorem lift_spec {v : IntVec m} (hv : T.H v) : ofInt (T.lift v) = T.F v := by
  rw [lift, dif_pos hv]
  exact Classical.choose_spec hv.1

theorem F_mem (v : IntVec m) : L.U w (T.F v) :=
  (L.isSubspace_U w).fin_sum_mem (fun i => smulRat (v i : Rat) (T.f i))
    (fun i => (L.isSubspace_U w).smul_mem _ (T.f_mem i))

theorem F_dot (v : IntVec m) (x : RatVec n) :
    L.dotQ (T.F v) x = sumFinRat (fun i => (v i : Rat) * L.dotQ (T.f i) x) := by
  apply Eq.trans (L.bilin.dot_fin_sum_left (fun i => smulRat (v i : Rat) (T.f i)) x)
  exact sumFinRat_congr (fun i => L.bilin.dot_smul_left _ _ _)

theorem F_zero : T.F (zeroInt m) = zeroRat n := by
  funext j
  exact sumFinRat_zero (fun i => ofInt (zeroInt m) i * T.f i j) (fun i => Rat.zero_mul _)

theorem F_unit (i : Fin m) : T.F (unitInt i) = T.f i := by
  funext j
  apply Eq.trans _ (sumFinRat_single i (fun k => T.f k j))
  apply sumFinRat_congr
  intro k
  by_cases hk : k = i <;> simp [ofInt, unitInt, hk]

theorem F_add (u v : IntVec m) : T.F (addInt u v) = addRat (T.F u) (T.F v) := by
  funext j
  simp only [F, linCombRat, ofInt_add, addRat, Rat.add_mul, sumFinRat_add]

theorem F_neg (v : IntVec m) : T.F (negInt v) = negRat (T.F v) := by
  funext j
  simp only [F, linCombRat, ofInt_neg, negRat, Rat.neg_mul, sumFinRat_neg]

theorem F_smul (c : Int) (v : IntVec m) :
    T.F (smulInt c v) = smulRat (c : Rat) (T.F v) := by
  funext j
  simp only [F, linCombRat, ofInt_smul, smulRat, Rat.mul_assoc, sumFinRat_mul_left]

theorem H_subgroup : IsIntSubgroup T.H where
  zero_mem := by
    refine ⟨⟨zeroInt n, by rw [T.F_zero, ofInt_zero]⟩, fun i => ?_⟩
    rw [T.F_zero]
    exact L.bilin.dot_zero_right _
  add_mem := by
    rintro u v ⟨⟨x, hx⟩, hu⟩ ⟨⟨y, hy⟩, hv⟩
    refine ⟨⟨addInt x y, by rw [T.F_add, ofInt_add, hx, hy]⟩, fun i => ?_⟩
    rw [T.F_add, addInt, Rat.intCast_add, ← hu i, ← hv i]
    exact L.bilin.dot_add_right _ _ _
  neg_mem := by
    rintro u ⟨⟨x, hx⟩, hu⟩
    refine ⟨⟨negInt x, by rw [T.F_neg, ofInt_neg, hx]⟩, fun i => ?_⟩
    rw [T.F_neg, negInt, Rat.intCast_neg, ← hu i]
    exact L.bilin.dot_neg_right _ _

theorem lift_add {u v : IntVec m} (hu : T.H u) (hv : T.H v) :
    T.lift (addInt u v) = addInt (T.lift u) (T.lift v) := by
  apply ofInt_inj
  rw [T.lift_spec (T.H_subgroup.add_mem hu hv), T.F_add, ofInt_add, T.lift_spec hu, T.lift_spec hv]

theorem h_lift {v : IntVec m} (hv : T.H v) : T.h (T.lift v) = v := by
  have hU : L.U w (ofInt (T.lift v)) := T.lift_spec hv ▸ T.F_mem v
  funext i
  apply Rat.intCast_inj.mp
  rw [T.h_cast hU i, T.lift_spec hv, hv.2 i]

theorem F_norm {v : IntVec m} (hv : T.H v) :
    L.normQ (T.F v) = sumFinRat (fun i => (v i : Rat) * (v i : Rat)) := by
  apply Eq.trans (T.F_dot v (T.F v))
  exact sumFinRat_congr (fun i => by rw [hv.2 i])

/-- A vanishing generator would supply a unit part of the original lift. -/
theorem H_not_unit (hno : L.NoUnitPart w) (i : Fin m) : ¬ T.H (unitInt i) := by
  rintro ⟨⟨z, hz⟩, hcoord⟩
  rw [T.F_unit] at hz
  have hzi := hcoord i
  rw [T.F_unit, ← hz, L.dotQ_ofInt, unitInt, if_pos rfl] at hzi
  have hz1 : L.normI z = 1 := Rat.intCast_inj.mp hzi
  have hzw := T.f_dot_w i
  rw [← hz, L.dotQ_ofInt] at hzw
  exact hno z ((L.dotI_comm w z).trans ((Rat.intCast_inj.mp hzw).trans hz1.symm)) hz1

end LeadingList
end FJ.Lattices.LongShadows.IntLattice
