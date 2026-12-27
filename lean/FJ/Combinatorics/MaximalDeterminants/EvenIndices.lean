import FJ.Combinatorics.MaximalDeterminants.TopProducts

/-! No small constant selection can contain an unpaired ordinary index. -/

namespace FJ.MaxDet.Design

variable {α : Type} [DecidableEq α] {I : List α} {B : Matrix α α} {s : Rat}
  {T : List (Item α)} {x y z j : α}

omit [DecidableEq α] in
theorem vacant_slice {β : Type} [DecidableEq β] {V : List α} {f : α → β} {i : β}
    (h : ∀ t ∈ V, f t ≠ i) : slice V f i = [] :=
  List.filter_eq_nil_iff.mpr (fun x hx => by simpa using h x hx)

omit [DecidableEq α] in
theorem vacant {α : Type} [DecidableEq α] {T : List (Item α)} {j : α} (b : Option α)
    (u : ∀ t ∈ T, indexOf t ≠ j) : slice (slice T block b) indexOf j = [] :=
  vacant_slice (fun v hv => u v (mem_slice.mp hv).1)

theorem Selection.infinity_ratio (a : Selection I B T s) (h : SkewCore I B) (d : I.Nodup)
    (t : T.length < I.length) (m : ∀ i ∈ I, (slice T block (some i)).length%2 = 0)
    (hy : y ∈ I) (hz : z ∈ I) :
    prod (slice T block none) (fun v => rowRatio B y z (indexOf v)) = 1 := by
  obtain ⟨i,hi,u⟩ := inactive d indexOf t
  rw [← a.ratio h d hi hy hz m]
  have e : localOdd I T i = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x _
    simp [vacant (some x) u]
  rw [e,prod_nil]

theorem skew_diag_pm (h : SkewCore I B) (hx : x ∈ I) (hy : y ∈ I) :
    signCore B x y * signCore B y x = (-1) * (if x = y then -1 else 1) := by
  by_cases q : x = y
  · subst y; rw [(core_signs h x hx x hx).square]; grind
  have g := (h.off x hx y hy q).square
  rw [signCore,signCore,δ_zero q,δ_zero (Ne.symm q),h.skew y hy x hx,if_neg q]; grind

theorem Selection.infinity_count (a : Selection I B T s) (h : SkewCore I B) (d : I.Nodup)
    (t : T.length < I.length) (hy : y ∈ I) :
    prod (slice T block none) (fun v => signCore B (indexOf v) y) =
      (-1)^(slice T block none).length * (-1)^(slice (slice T block none) indexOf y).length := by
  let G := slice T block none
  have g := a.frames h d (by rw [length_extend]; omega) none (star_mem _) (some y) (vertex_mem.mpr hy)
  have f (v : Item α) (hv : v ∈ G) :
      signCore B (indexOf v) y * frameValue B (some y) v =
        (-1) * (if decide (indexOf v = y) then -1 else 1) := by
    simp only [decide_eq_true_eq,frameValue,rect]
    exact skew_diag_pm h (a.inside _ (mem_slice.mp hv).1).2 hy
  conv => lhs; rw [← Rat.mul_one (prod G _),← g,← prod_times,prod_congr f]
  rw [prod_times G (fun _ => -1) (fun v => if decide (indexOf v = y) then -1 else 1),
    prod_const,prod_half_sign]
  rfl

theorem Selection.infinity_even (a : Selection I B T s) (h : SkewCore I B) (d : I.Nodup)
    (t : T.length < I.length) (m : ∀ i ∈ I, (slice T block (some i)).length%2 = 0) (hy : y ∈ I) :
    (slice (slice T block none) indexOf y).length%2 = 0 := by
  obtain ⟨i,hi,u⟩ := inactive d indexOf t
  have g := a.infinity_ratio h d t m hy hi
  unfold rowRatio at g
  rw [prod_times _ (fun v => signCore B (indexOf v) y) (fun v => signCore B (indexOf v) i),
    a.infinity_count h d t hy,a.infinity_count h d t hi,vacant none u,List.length_nil,
    Rat.pow_zero,neg_pow,neg_pow] at g
  grind

theorem Selection.local_budget (a : Selection I B T s) (h : SkewCore I B) (d : I.Nodup)
    (l : 12 ≤ I.length) (t : T.length ≤ 10)
    (p : ∀ b ∈ extend I, prod (slice T block b) direction = 1)
    (m : ∀ i ∈ I, (slice T block (some i)).length%2 = 0) (j : α) : (localOdd I T j).length ≤ 2 := by
  have g : (localOdd I T j).Nodup := d.filter _
  have f := parts_count (nodup_map (f := some) (by simp) g) a.uniq block 4 (by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    obtain ⟨b,e⟩ := List.mem_filter.mp hx
    have q := of_decide_eq_true e
    have u := vertex_mem.mpr b
    have w := a.no_double h d (by rw [length_extend]; omega) _ u (p _ u)
    have k := m x b
    have y := subset_length (slice_sub (slice T block (some x)) indexOf j)
      (slice_unique (slice_unique a.uniq _ _) _ _)
    omega)
  rw [List.length_map] at f; omega

theorem Selection.local_empty (a : Selection I B T s) (h : SkewCore I B) (d : I.Nodup)
    (l : 12 ≤ I.length) (t : T.length ≤ 10)
    (p : ∀ b ∈ extend I, prod (slice T block b) direction = 1)
    (m : ∀ i ∈ I, (slice T block (some i)).length%2 = 0) (hj : j ∈ I) : localOdd I T j = [] := by
  obtain ⟨w,hw,_⟩ := inactive d indexOf (T := T) (by omega)
  have g : (localOdd I T j).Nodup := d.filter _
  have u : localOdd I T j ⊆ I := fun _ hx => (List.mem_filter.mp hx).1
  obtain ⟨x,y,z⟩ := weak_products h d 1 (.inl rfl)
  let f (i : α) := prod (localOdd I T j) (fun v => signCore B v i)
  have b (i : α) (hi : i ∈ I) : Sign (f i) := prod_sign fun v hv => core_signs h v (u hv) i hi
  refine short_product (E := []) d (by simp) (by simp) l (by simp) g u
    (a.local_budget h d l t p m j) (b w hw) x y z ?_
  intro i hi _
  simp only [Rat.one_mul]
  refine (signs_same (b i hi) (b w hw)).mp ?_
  unfold f
  rw [← prod_times]
  exact (a.ratio h d hj hi hw m).trans (a.infinity_ratio h d (by omega) m hi hw)

theorem Selection.paired (a : Selection I B T s) (h : SkewCore I B) (d : I.Nodup)
    (o : I.length%4 = 3) (l : 12 ≤ I.length) (t : T.length ≤ 10) (neg : s = -1 → T.length ≤ 7)
    {b : Option α} (hb : b ∈ extend I) (hj : j ∈ I) :
    (slice (slice T block b) indexOf j).length%2 = 0 := by
  obtain ⟨_,p,m⟩ := a.empty_forces h d o l t neg
  cases b with
  | none => exact a.infinity_even h d (by omega) m hj
  | some i =>
    have e : i ∉ localOdd I T j := by simp [a.local_empty h d l t p m hj]
    simp [localOdd,vertex_mem.mp hb] at e
    omega

end FJ.MaxDet.Design
