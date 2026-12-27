import FJ.Combinatorics.MaximalDeterminants.BandSetup
import FJ.Combinatorics.MaximalDeterminants.LineResidues

/-! Splitting a sign matrix into its two row product classes. -/

namespace FJ.MaxDet.Band

variable {α β : Type} {I K T : List α} {J : List β} {H : Matrix α β} {n : Rat}

structure Split (I : List α) (J : List β) (H : Matrix α β) (K T : List α) : Prop where
  perm : (K++T).Perm I
  order : K.length ≤ T.length
  first : Uniform K J H
  second : Uniform T J H
  different : ∀ i ∈ K, ∀ k ∈ T, rowSign J H i ≠ rowSign J H k

theorem Shape.split (g : Shape I J H n) : ∃ K T, Split I J H K T := by
  let f := fun i => decide (rowSign J H i = 1)
  let X := I.filter f
  let Y := I.filter (fun i => !f i)
  have p : (X++Y).Perm I := List.filter_append_perm f I
  have a (i : α) (hi : i ∈ X) : rowSign J H i = 1 := of_decide_eq_true (List.mem_filter.mp hi).2
  have b (i : α) (hi : i ∈ Y) : rowSign J H i = -1 := by
    obtain ⟨s,t⟩ := List.mem_filter.mp hi
    have := g.signs.row s
    unfold Sign at this; simp [f] at t; grind
  have u : Uniform X J H := fun i hi k hk => (a i hi).trans (a k hk).symm
  have v : Uniform Y J H := fun i hi k hk => (b i hi).trans (b k hk).symm
  by_cases z : X.length ≤ Y.length
  · exact ⟨X,Y,p,z,u,v,fun i hi k hk => by rw [a i hi,b k hk]; decide⟩
  exact ⟨Y,X,List.perm_append_comm.trans p,by omega,v,u,
    fun i hi k hk => by rw [b i hi,a k hk]; decide⟩

theorem Split.left (t : Split I J H K T) : K ⊆ I :=
  fun _ hi => t.perm.subset (List.mem_append.mpr (.inl hi))

theorem Split.right (t : Split I J H K T) : T ⊆ I :=
  fun _ hi => t.perm.subset (List.mem_append.mpr (.inr hi))

theorem Split.nodup (t : Split I J H K T) (g : Shape I J H n) :
    K.Nodup ∧ T.Nodup ∧ ∀ i ∈ K, i ∉ T := by
  obtain ⟨a,b,c⟩ := List.nodup_append.mp (t.perm.symm.nodup g.rows)
  exact ⟨a,b,fun i hi hj => c i hi i hj rfl⟩

theorem Split.sizes (t : Split I J H K T) (g : Shape I J H n) :
    (K.length : Rat)+T.length = n := by
  rw [← Rat.natCast_add,← List.length_append,t.perm.length_eq,g.rowSize]

theorem Shape.cross (g : Shape I J H n) {i j : α} (hi : i ∈ I) (hj : j ∈ I)
    (b : rowSign J H i ≠ rowSign J H j) : ModFour (gram J H i j) 2 := by
  obtain ⟨z,e⟩ := dot_parity (g.signs _ hi) (g.signs _ hj)
  have u : rowSign J H i * rowSign J H j = -1 := by
    have t := g.signs.row hi
    have v := g.signs.row hj
    unfold Sign at t v; grind
  have m := g.four
  have t := size_cast (n := J.length/4) (j := 0)
    (show J.length = 4*(J.length/4)+0 by omega)
  change gram J H i j = _ - (1-rowSign J H i*rowSign J H j)+_ at e
  refine ⟨(J.length/4 : Nat)+(z-1),?_⟩
  rw [Rat.intCast_add,Rat.intCast_natCast,Rat.intCast_sub,Rat.intCast_one,e,u,t]
  unfold base; simp; grind

theorem opposite_sign {x : Rat} (h : ModFour x 2) : ∃ s, Sign s ∧ 2 ≤ s*x := by
  obtain ⟨s,p,g⟩ := mod_one_two h Rat.le_refl
  exact ⟨s,Sign.of_sq p,g⟩

theorem opposite_sq {x : Rat} (h : ModFour x 2) : 4 ≤ x*x := by
  obtain ⟨s,p,g⟩ := opposite_sign h
  have z := mul_mono (by decide : (0 : Rat) ≤ 2) (by decide : (0 : Rat) ≤ 2) g g
  rcases p with rfl|rfl <;> grind

variable [DecidableEq α]

theorem Shape.aligned (g : Shape I J H n) {i j : α} (hi : i ∈ I) (hj : j ∈ I)
    (b : rowSign J H i = rowSign J H j) : Integral (dev J H n i j/4) := by
  by_cases e : i = j
  · subst j; rw [g.diag_zero hi,show (0 : Rat)/4 = 0 by grind]; exact Integral.zero
  have m := g.four
  obtain ⟨z,w⟩ := gram_mod_four g.signs (n := J.length/4) (r := 0) (by omega) hi hj b
  exact ⟨z,by rw [dev,subM,diag,δ_zero e,w]; simp; grind⟩

theorem Split.cross (t : Split I J H K T) (g : Shape I J H n)
    {i j : α} (hi : i ∈ K) (hj : j ∈ T) : ModFour (dev J H n i j) 2 := by
  have z : i ≠ j := by intro e; subst j; exact (t.nodup g).2.2 i hi hj
  rw [dev,subM,diag,δ_zero z,Rat.mul_zero,show gram J H i j-0 = gram J H i j by grind]
  exact g.cross (t.left hi) (t.right hj) (t.different _ hi _ hj)

theorem Split.energy (t : Split I J H K T) (_g : Shape I J H n) :
    Q I J H n = FJ.MaxDet.energy K K (dev J H n) +
      2*FJ.MaxDet.energy K T (dev J H n) + FJ.MaxDet.energy T T (dev J H n) := by
  rw [Q,(dev_symm J H n).energy_blocks t.perm,← energy_perm (List.Perm.refl K) t.perm,
    energy_append_right]; grind

theorem Split.bound (t : Split I J H K T) (g : Shape I J H n) :
    8*(K.length : Rat)*T.length + FJ.MaxDet.energy T T (dev J H n) ≤ Q I J H n := by
  have e : (K.length : Rat)*(T.length*4) ≤ FJ.MaxDet.energy K T (dev J H n) := by
    rw [← total_const]
    apply total_mono
    intro i hi
    rw [← total_const]
    exact total_mono fun j hj => opposite_sq (t.cross g hi hj)
  rw [t.energy g]
  have := energy_nonneg K K (dev J H n)
  grind

theorem Split.le_two (t : Split I J H K T) (g : Shape I J H n) (h : High I J H n) :
    K.length ≤ 2 := by
  by_cases z : K.length ≤ 2
  · exact z
  have e := t.bound g
  have a := g.q_bound h
  have b := t.sizes g
  have c := g.large
  have w := energy_nonneg T T (dev J H n)
  have f := Rat.natCast_le_natCast.mpr (show 3 ≤ K.length by omega)
  rw [Rat.natCast_ofNat] at f
  have q := Rat.natCast_le_natCast.mpr t.order
  have v := Rat.mul_nonneg (show 0 ≤ (K.length : Rat)-3 by grind)
    (show 0 ≤ (T.length : Rat)-3 by grind)
  grind

end FJ.MaxDet.Band
