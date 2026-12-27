import FJ.Lattices.LongShadows.CyclesCircle

/-!
# Extension and separation by rational phases

Adjoin one generator at a time. Its possible values are the roots of
one equation, indexed by its order modulo the preceding subgroup.
This works for subgroups of any rank, including infinite-index ones.
-/
namespace FJ.Lattices.LongShadows.Phase

open Classical
variable {m : Nat} {H : IntVec m → Prop} {f : IntVec m → Circle}

def AddOn (H : IntVec m → Prop) (f : IntVec m → Circle) : Prop :=
  ∀ ⦃x y⦄, H x → H y → f (addInt x y) = f x + f y

def Additive (f : IntVec m → Circle) : Prop :=
  ∀ x y, f (addInt x y) = f x + f y

theorem AddOn.zero (hf : AddOn H f) (hH : IsIntSubgroup H) : f (zeroInt m) = 0 := by
  have eq := hf hH.zero_mem hH.zero_mem
  rw [show addInt (zeroInt m) (zeroInt m) = zeroInt m from
    funext fun i => by simp [zeroInt, addInt]] at eq
  apply Circle.add_left_cancel (z := f (zeroInt m))
  exact eq.symm.trans (Circle.add_zero _).symm

theorem AddOn.neg (hf : AddOn H f) (hH : IsIntSubgroup H) {v} (hv : H v) :
    f (negInt v) = -f v := by
  apply Circle.add_left_cancel (z := f v)
  rw [← hf hv (hH.neg_mem hv), Circle.add_neg,
      show addInt v (negInt v) = zeroInt m by funext i; simp [addInt, negInt, zeroInt]; omega,
      hf.zero hH]

theorem AddOn.smul (hf : AddOn H f) (hH : IsIntSubgroup H) {v} (hv : H v) (a : Int) :
    f (smulInt a v) = a * f v := by
  have hp : ∀ k : Nat, f (smulInt (k : Int) v) = (k : Int) * f v := by
    intro k
    induction k with
    | zero =>
      rw [show smulInt ((0 : Nat) : Int) v = zeroInt m by funext i; simp [smulInt, zeroInt],
        hf.zero hH, Int.natCast_zero, Circle.zero_mul]
    | succ k ih =>
      rw [show smulInt ((k + 1 : Nat) : Int) v = addInt (smulInt (k : Int) v) v by
            funext i; simp [smulInt, addInt, Int.add_mul],
          hf (hH.smul_mem _ hv) hv, ih, Int.natCast_succ, Circle.add_int_mul, Circle.one_mul]
  by_cases ha : 0 ≤ a
  · rw [← Int.toNat_of_nonneg ha]
    exact hp a.toNat
  have hn : smulInt a v = negInt (smulInt ((-a).toNat : Int) v) := by
    funext i
    simp [smulInt, negInt, Int.toNat_of_nonneg (show 0 ≤ -a by omega), Int.neg_mul]
  rw [hn, hf.neg hH (hH.smul_mem _ hv), hp, Int.toNat_of_nonneg (show 0 ≤ -a by omega)]
  apply Circle.add_left_cancel (z := (-a) * f v)
  rw [Circle.add_neg, ← Circle.add_int_mul, show -a + a = 0 by omega, Circle.zero_mul]

theorem Additive.smul (hf : Additive f) (a : Int) (v : IntVec m) :
    f (smulInt a v) = a * f v :=
  AddOn.smul (H := fun _ => True) (fun {_ _} _ _ => hf _ _)
    ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩ trivial a

theorem Additive.zero (hf : Additive f) : f (zeroInt m) = 0 :=
  AddOn.zero (H := fun _ => True) (fun {_ _} _ _ => hf _ _)
    ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩

theorem Additive.sub (hf : Additive f) (x y : IntVec m) :
    f (subInt x y) = f x - f y := by
  apply Circle.add_right_cancel (z := f y)
  rw [Circle.sub_add_cancel, ← hf, show addInt (subInt x y) y = x by
    funext i; simp [subInt, addInt]]

/-- Order modulo a subgroup, with zero denoting infinite order. -/
theorem period (hH : IsIntSubgroup H) (v : IntVec m) :
    ∃ d : Int, 0 ≤ d ∧ ∀ a : Int, H (smulInt a v) ↔ d ∣ a := by
  by_cases ht : ∃ k : Nat, 0 < k ∧ H (smulInt (k : Int) v)
  · obtain ⟨d, ⟨hd, hv⟩, hmin⟩ := exists_min_nat _ ht
    refine ⟨d, by omega, fun a => ⟨fun ha => ?_, ?_⟩⟩
    · have h0 := Int.emod_nonneg a (show (d : Int) ≠ 0 by omega)
      have h1 := Int.emod_lt_of_pos a (show 0 < (d : Int) by omega)
      have hr := hH.sub_mem ha (hH.smul_mem (a / d) hv)
      rw [show subInt (smulInt a v) (smulInt (a / d) (smulInt d v)) =
          smulInt (a % d) v by
        funext i; simp only [subInt, smulInt, Int.emod_def, Int.sub_mul]
        rw [Int.mul_comm (d : Int) (a / d), Int.mul_assoc]] at hr
      apply Int.dvd_of_emod_eq_zero
      by_cases hz : a % d = 0
      · exact hz
      exact False.elim (hmin (a % d).toNat (by omega)
        ⟨by omega, by rw [Int.toNat_of_nonneg h0]; exact hr⟩)
    · rintro ⟨b, rfl⟩
      rw [show smulInt (d * b) v = smulInt b (smulInt d v) by
        funext i; simp only [smulInt, Int.mul_comm (d : Int) b, Int.mul_assoc]]
      exact hH.smul_mem b hv
  · refine ⟨0, by decide, fun a => ⟨fun ha => ?_, fun h => ?_⟩⟩
    · by_cases hz : a = 0
      · rw [hz]; exact Int.dvd_refl 0
      exfalso
      by_cases hp : 0 < a
      · exact ht ⟨a.toNat, by omega, by rw [Int.toNat_of_nonneg (by omega : 0 ≤ a)]; exact ha⟩
      · refine ht ⟨(-a).toNat, by omega, ?_⟩
        rw [show smulInt ((-a).toNat : Int) v = negInt (smulInt a v) by
          funext i; simp [smulInt, negInt, Int.toNat_of_nonneg (show 0 ≤ -a by omega), Int.neg_mul]]
        exact hH.neg_mem ha
    · have hz : a = 0 := by obtain ⟨b, hb⟩ := h; omega
      rw [hz, show smulInt 0 v = zeroInt m by funext i; simp [smulInt, zeroInt]]
      exact hH.zero_mem


private def join (H : IntVec m → Prop) (v x : IntVec m) : Prop :=
  ∃ a : Int, H (subInt x (smulInt a v))

private theorem join_subgroup (hH : IsIntSubgroup H) (v : IntVec m) :
    IsIntSubgroup (join H v) where
  zero_mem := ⟨0, by
    rw [show subInt (zeroInt m) (smulInt 0 v) = zeroInt m by
      funext i; simp [zeroInt, smulInt, subInt]]
    exact hH.zero_mem⟩
  add_mem := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a+b, ?_⟩
    rw [show subInt (addInt x y) (smulInt (a + b) v) =
        addInt (subInt x (smulInt a v)) (subInt y (smulInt b v)) by
      funext i; simp only [addInt, subInt, smulInt, Int.add_mul]; omega]
    exact hH.add_mem ha hb
  neg_mem := by
    rintro x ⟨a, ha⟩
    refine ⟨-a, ?_⟩
    rw [show subInt (negInt x) (smulInt (-a) v) = negInt (subInt x (smulInt a v)) by
      funext i; simp only [negInt, subInt, smulInt, Int.neg_mul]; omega]
    exact hH.neg_mem ha

private theorem join_left {v x : IntVec m} (hx : H x) : join H v x :=
  ⟨0, by rw [show subInt x (smulInt 0 v) = x by funext i; simp [subInt, smulInt]]; exact hx⟩

private theorem join_right (hH : IsIntSubgroup H) (v : IntVec m) : join H v v :=
  ⟨1, by rw [show subInt v (smulInt 1 v) = zeroInt m by
            funext i; simp [subInt, smulInt, zeroInt]]
         exact hH.zero_mem⟩

private theorem extend_with_value (hH : IsIntSubgroup H) (hf : AddOn H f)
    (v : IntVec m) (t : Circle) (ht : ∀ a : Int, H (smulInt a v) → f (smulInt a v) = a * t) :
    ∃ g, AddOn (join H v) g ∧ (∀ x, H x → g x = f x) ∧ g v = t := by
  let g (x : IntVec m) := if hx : join H v x then
      f (subInt x (smulInt (choose hx) v)) + choose hx * t else 0
  have rep (x : IntVec m) (a : Int) (ha : H (subInt x (smulInt a v))) :
      g x = f (subInt x (smulInt a v)) + a * t := by
    have hx : join H v x := ⟨a, ha⟩
    dsimp only [g]
    rw [dif_pos hx]
    let b := choose hx
    have hb : H (subInt x (smulInt b v)) := choose_spec hx
    have hd := hH.sub_mem hb ha
    rw [show subInt (subInt x (smulInt b v)) (subInt x (smulInt a v)) =
        smulInt (a-b) v by funext i; simp only [subInt, smulInt, Int.sub_mul]; omega] at hd
    change f (subInt x (smulInt b v)) + b * t = _
    rw [show subInt x (smulInt b v) =
        addInt (subInt x (smulInt a v)) (smulInt (a-b) v) by
        funext i; simp only [subInt, addInt, smulInt, Int.sub_mul]; omega,
        hf ha hd, ht _ hd, Circle.add_assoc, ← Circle.add_int_mul, Int.sub_add_cancel]
  refine ⟨g, ?_, ?_, ?_⟩
  · rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    have eq : subInt (addInt x y) (smulInt (a + b) v) =
        addInt (subInt x (smulInt a v)) (subInt y (smulInt b v)) := by
      funext i; simp only [addInt, subInt, smulInt, Int.add_mul]; omega
    rw [rep _ _ (eq.symm ▸ hH.add_mem ha hb : H (subInt (addInt x y) (smulInt (a+b) v))),
      eq, hf ha hb, rep x a ha, rep y b hb, Circle.add_int_mul]
    ac_rfl
  · intro x hx
    have eq : subInt x (smulInt 0 v) = x := by funext i; simp [subInt, smulInt]
    rw [rep x 0 (by rw [eq]; exact hx), eq, Circle.zero_mul, Circle.add_zero]
  · have eq : subInt v (smulInt 1 v) = zeroInt m := by funext i; simp [subInt, smulInt, zeroInt]
    rw [rep v 1 (by rw [eq]; exact hH.zero_mem), eq, hf.zero hH, Circle.one_mul, Circle.zero_add]


private theorem extend_once (hH : IsIntSubgroup H) (hf : AddOn H f) (v : IntVec m) :
    ∃ g, AddOn (join H v) g ∧ ∀ x, H x → g x = f x := by
  obtain ⟨d, _, hd⟩ := period hH v
  have he : ∃ t : Circle, d * t = f (smulInt d v) := by
    by_cases hz : d = 0
    · refine ⟨0, ?_⟩
      rw [hz, Circle.zero_mul,
        show smulInt 0 v = zeroInt m by funext i; simp [zeroInt, smulInt], hf.zero hH]
    · exact Circle.exists_div d hz _
  obtain ⟨t, ht⟩ := he
  have comp : ∀ a : Int, H (smulInt a v) → f (smulInt a v) = a * t := by
    intro a ha
    obtain ⟨b, rfl⟩ := (hd a).mp ha
    rw [Int.mul_comm d b, show smulInt (b*d) v = smulInt b (smulInt d v) by
      funext i; simp only [smulInt, Int.mul_assoc],
      hf.smul hH ((hd _).mpr (Int.dvd_refl d)), Circle.mul_assoc, ht]
  obtain ⟨g, hg, heq, _⟩ := extend_with_value hH hf v t comp
  exact ⟨g, hg, heq⟩

private theorem extend_basis (hH : IsIntSubgroup H) (hf : AddOn H f) (I : List (Fin m)) :
    ∃ K g, IsIntSubgroup K ∧ AddOn K g ∧ (∀ x, H x → K x ∧ g x = f x) ∧
      ∀ i ∈ I, K (unitInt i) := by
  induction I generalizing H f with
  | nil => exact ⟨H, f, hH, hf, fun _ hx => ⟨hx, rfl⟩, by simp⟩
  | cons i l ih =>
    obtain ⟨g, hg, eg⟩ := extend_once hH hf (unitInt i)
    obtain ⟨K, k, hK, hk, ek, hi⟩ := ih (join_subgroup hH _) hg
    refine ⟨K, k, hK, hk, fun x hx => ?_, fun j hj => ?_⟩
    · obtain ⟨hx', he⟩ := ek x (join_left hx)
      exact ⟨hx', he.trans (eg x hx)⟩
    · rcases List.mem_cons.mp hj with rfl | hj
      · exact (ek _ (join_right hH _)).1
      · exact hi j hj

theorem subgroup_total (hH : IsIntSubgroup H) (he : ∀ i, H (unitInt i)) (x : IntVec m) : H x := by
  have eq : linCombInt x unitInt = x := by
    funext j
    simp only [linCombInt, unitInt]
    rw [sumFinInt_congr (g := fun i => if i = j then x i else 0) (fun i => by
      by_cases h : i = j
      · subst i; simp
      · simp [h, Ne.symm h]), sumFinInt_single]
  exact eq ▸ hH.linComb_mem x unitInt he

/-- A rational phase on a subgroup always extends to the ambient free group. -/
theorem extend (hH : IsIntSubgroup H) (hf : AddOn H f) :
    ∃ g, Additive g ∧ ∀ x, H x → g x = f x := by
  obtain ⟨K, g, hK, hg, heq, he⟩ := extend_basis hH hf (List.finRange m)
  have ht := subgroup_total hK (fun i => he i (List.mem_finRange i))
  exact ⟨g, fun x y => hg (ht x) (ht y), fun x hx => (heq x hx).2⟩

private theorem torsion (d : Int) (hd : 0 ≤ d) (hne : d ≠ 1) :
    ∃ t : Circle, t ≠ 0 ∧ d * t = 0 := by
  by_cases hz : d = 0
  · exact ⟨Circle.half, Circle.half_ne_zero, by rw [hz, Circle.zero_mul]⟩
  have hdiv := Rat.div_mul_cancel (a := 1) (rat_intCast_ne_zero hz)
  refine ⟨Circle.ofRat (1/(d : Rat)), ?_, ?_⟩
  · intro h
    obtain ⟨z, he⟩ := Circle.ofRat_eq_zero.mp h
    have hz' : d * z = 1 := by
      apply Rat.intCast_inj.mp
      rw [Rat.intCast_mul, ← he, Rat.mul_comm, hdiv, Rat.intCast_one]
    exact hne (Int.eq_one_of_dvd_one hd ⟨z, hz'.symm⟩)
  · rw [← Circle.ofRat_int_mul, hdiv, Circle.ofRat_one]

/-- Every point outside the subgroup is separated by a rational phase. -/
theorem separate (hH : IsIntSubgroup H) {v : IntVec m} (hv : ¬ H v) :
    ∃ g, Additive g ∧ (∀ x, H x → g x = 0) ∧ g v ≠ 0 := by
  obtain ⟨d, hd, he⟩ := period hH v
  have hn : d ≠ 1 := by
    intro heq
    have := (he 1).mpr (by rw [heq]; exact Int.dvd_refl 1)
    rw [show smulInt 1 v = v by funext i; simp [smulInt]] at this
    exact hv this
  obtain ⟨t, ht, heq⟩ := torsion d hd hn
  have hf : AddOn H (fun _ => 0) := fun {_ _} _ _ => (Circle.zero_add _).symm
  have comp : ∀ a : Int, H (smulInt a v) → (0 : Circle) = a * t := by
    intro a ha
    obtain ⟨b, rfl⟩ := (he _).mp ha
    rw [Int.mul_comm d b, Circle.mul_assoc, heq, Circle.int_mul_zero]
  obtain ⟨g, hg, eg, gv⟩ := extend_with_value hH hf v t comp
  obtain ⟨p, hp, ep⟩ := extend (join_subgroup hH v) hg
  exact ⟨p, hp, fun x hx => (ep x (join_left hx)).trans (eg x hx),
    fun h => ht (gv.symm.trans ((ep v (join_right hH v)).symm.trans h))⟩

end FJ.Lattices.LongShadows.Phase
