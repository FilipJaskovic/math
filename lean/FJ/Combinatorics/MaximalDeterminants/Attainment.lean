import FJ.Combinatorics.MaximalDeterminants.AllOrders

/-!
For a union of equal blocks we recover the bound and positive definiteness.
We also identify every normalized Barba extremizer from the equality condition
in the two-coordinate transfer.
-/

namespace FJ.MaxDet

variable {α β : Type} {I K : List α}

theorem total_subset {f : α → Rat} (d : K.Nodup) (sub : K ⊆ I) (h : ∀ i ∈ I, 0 ≤ f i) :
    total K f ≤ total I f := by
  classical
  induction K generalizing I with
  | nil => exact total_nonneg h
  | cons i K ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp d
    have pm := List.perm_cons_erase (sub (List.mem_cons_self (a := i) (l := K)))
    rw [total_perm pm,total_cons,total_cons]
    apply Rat.add_le_add_left.mpr
    apply ih b
    · intro k hk
      have ne : k ≠ i := by grind
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hk))
    · exact fun k hk => h k (pm.mem_iff.mpr (List.mem_cons_of_mem _ hk))

theorem pd_of_principal {A : Matrix α α} (d : I.Nodup)
    (h : ∀ K ⊆ I, K.Nodup → 0 < det A K) : PD A I := by
  induction I generalizing A with
  | nil => trivial
  | cons i I ih =>
    obtain ⟨hi,d⟩ := List.nodup_cons.mp d
    have p := h [i] (by simp) (by simp)
    have pi : 0 < A i i := by
      simpa [det,expand,lap_cons,Rat.sub_eq_add_neg,Rat.add_zero] using p
    rw [pd_cons]
    refine ⟨pi,ih d ?_⟩
    intro K sub dk
    have a := h (i::K) (List.cons_subset_cons _ sub)
      (List.nodup_cons.mpr ⟨fun b => hi (sub b),dk⟩)
    rw [det,pivot _ _ _ _ _ (Rat.ne_of_gt pi)] at a
    apply Rat.lt_of_mul_lt_mul_left (c := A i i) _ (Rat.le_of_lt pi)
    simpa [det] using a

theorem positive_score {l : List Rat} (h : PositiveList l) :
    0 < score l ↔ total l part < 1 := by
  unfold score
  have p := prod_factor_pos h
  constructor
  · intro e
    rw [Rat.lt_iff_sub_pos]
    exact Rat.lt_of_mul_lt_mul_left (c := prod l factor) (by simpa using e) (Rat.le_of_lt p)
  · intro e
    exact Rat.mul_pos p (Rat.lt_iff_sub_pos _ _ |>.mp e)

variable [DecidableEq α] {w : α → Rat} {C : Matrix α α}

theorem block_pd [DecidableEq β] (d : I.Nodup) (p : ∀ i ∈ I, 0 < w i)
    {c : α → β} {J : List β} (dj : J.Nodup) (cj : ∀ b, b ∈ J ↔ b ∈ I.map c)
    (h : ∀ i ∈ I, ∀ j ∈ I, C i j = kernel c i j) (b : 0 < weighted w C I) :
    PD (shifted w C) I := by
  rw [compressed_score d p dj cj h] at b
  have a : ∀ x ∈ J, 0 < spread I w c x := fun x hx => spread_pos p ((cj x).mp hx)
  have po : PositiveList (J.map (spread I w c)) := by
    intro x hx; obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx; exact a j hj
  rw [positive_score po,total_map] at b
  apply pd_of_principal d
  intro K sub dk
  obtain ⟨T,dt,ct⟩ := distinct_image (K.map c)
  have sub' : T ⊆ J := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ((ct x).mp hx)
    exact (cj _).mpr (List.mem_map_of_mem (sub hi))
  have pk : ∀ i ∈ K, 0 < w i := fun i hi => p i (sub hi)
  have u : ∀ x ∈ T, 0 < spread K w c x := fun x hx => spread_pos pk ((ct x).mp hx)
  have mono : ∀ x ∈ T, part (spread K w c x) ≤ part (spread I w c x) := by
    intro x hx
    have m : spread K w c x ≤ spread I w c x := by
      apply total_subset dk sub
      intro i hi
      by_cases e : x = c i
      · rw [e,δ_self,Rat.one_mul]; exact Rat.le_of_lt (p i hi)
      rw [δ_zero e,Rat.zero_mul]; exact Rat.le_refl
    rcases Rat.le_iff_lt_or_eq.mp m with t|t
    · exact Rat.le_of_lt (part_strict (u x hx) t)
    rw [t]; exact Rat.le_refl
  have r := total_subset (f := fun x => part (spread I w c x)) dt sub'
    (fun x hx => Rat.le_of_lt (div_pos (a x hx) (factor_pos (a x hx))))
  have tr := Rat.le_trans (total_mono mono) r
  have positive : PositiveList (T.map (spread K w c)) := by
    intro x hx; obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx; exact u j hj
  have z : 0 < weighted w C K := by
    rw [compressed_score dk pk dt ct (fun i hi j hj => h i (sub hi) j (sub hj)),
      positive_score positive,total_map]
    grind
  exact Rat.lt_of_mul_lt_mul_left (c := prod K w) (by simpa [weighted] using z)
    (Rat.le_of_lt (prod_pos pk))

/-- The converse direction for any finite partition into equal blocks. -/
theorem equal_attains [DecidableEq β] {n : Nat} (p : 0 < n) (d : I.Nodup)
    (len : I.length = 4*n+3) (c : α → β) (J : List β) (dj : J.Nodup)
    (cj : ∀ b, b ∈ J ↔ b ∈ I.map c) (k : J.length = classes n)
    (e : ∀ b ∈ J, I.countP (fun i => decide (c i = b)) * J.length = I.length) :
    let G := fun i j => base n * δ i j + kernel c i j
    PD G I ∧ det G I = base n ^ I.length * level (ratio n 3) (classes n) := by
  intro G
  let u := fun _ : α => (base n)⁻¹
  have bp := base_pos p
  have pp := Rat.inv_pos.mpr bp
  have pu : ∀ i ∈ I, 0 < u i := fun _ _ => pp
  let v := spread I u c
  have a : 0 < J.length := by rw [k]; unfold classes; split <;> first | decide | split <;> decide
  have z : ∀ b ∈ J, v b = ratio n 3 / J.length := by
    intro b hb
    have ex := congrArg (fun m : Nat => (m : Rat)) (e b hb)
    simp only [Rat.natCast_mul] at ex
    have lc : (I.length : Rat) = base n + 3 := by simpa using size_cast len
    have pos := Rat.ne_of_gt (Rat.natCast_pos.mpr a)
    unfold v u
    rw [spread_const,ratio,Rat.div_def]
    have div : ((base n + 3)*(base n)⁻¹) / J.length * J.length =
        (base n + 3)*(base n)⁻¹ := Rat.div_mul_cancel pos
    grind
  have pos : PositiveList (J.map v) := by
    intro b hb
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
    exact spread_pos pu ((cj x).mp hx)
  have me : mass (J.map v) = ratio n 3 := by
    simp only [mass,total_map,id,v]
    rw [spread_sum dj u (fun i hi => (cj _).mpr (List.mem_map_of_mem hi))]
    exact ratio_total (by simpa using size_cast len)
  have w : weighted u (kernel c) I = level (ratio n 3) (classes n) := by
    rw [compressed_score d pu dj cj (fun _ _ _ _ => rfl)]
    change score (J.map v) = _
    rw [score_uniform pos _ me (by simpa using a) (by
      intro x hx
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
      rw [List.length_map,z b hb]),List.length_map,k]
  have low := (three_peak p).2.1
  have q := block_pd d pu dj cj (C := kernel c) (fun _ _ _ _ => rfl)
    (by rw [w]; grind)
  constructor
  · apply q.congr
    intro i _ j _
    simp only [G,shifted,u,Rat.inv_inv]
    grind
  rw [residual_det G (base n) bp I]
  have eq : (fun i j => G i j - base n * δ i j) = kernel c := by funext i j; unfold G; grind
  rw [eq,w]

theorem barba_eq {G : Matrix α α} {n : Nat} (p : 0 < n) (d : I.Nodup) (len : I.length = 4*n+1)
    (s : Symmetric G) (pd : PD G I) (diagG : ∀ i ∈ I, G i i = base n + 1)
    (g : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ModFour (G i j) 1)
    (eq : det G I = base n ^ I.length * (1 + ratio n 1)) :
    ∀ i ∈ I, ∀ j ∈ I, G i j = base n * δ i j + 1 := by
  have b := base_pos p
  have bp := Rat.ne_of_gt (Rat.pow_pos (n := I.length) b)
  have v := valid_residual b d pd
  have t := ratio_total (a := 1) (n := n) (I := I) (by simpa using size_cast len)
  have a : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Large (remainder n G) 1 i j := by
    intro i hi j hj ne
    unfold Large; rw [remainder_off ne]
    exact mod_one_two (g i hi j hj ne) (by decide)
  rw [residual_det G (base n) b I] at eq
  have z := one_class_eq (remainder_symm n s) v (by decide) (remainder_diag diagG) a
    (by rw [t,Rat.mul_one]; unfold remainder; grind)
  intro i hi j hj
  by_cases ne : i = j
  · subst j; rw [δ_self,diagG i hi]; grind
  obtain ⟨r,h,e,_⟩ := z i hi j hj ne
  rw [remainder_off ne] at e
  rw [δ_zero ne,Rat.mul_zero,Rat.zero_add]
  obtain ⟨l,o⟩ := g i hi j hj ne
  rcases Sign.of_sq h with q|q
  · grind
  by_cases hl : l < 0
  · have u : (l : Rat) ≤ -1 := by simpa using Rat.intCast_le_intCast.mpr (show l ≤ -1 by omega)
    grind
  have := Rat.intCast_nonneg.mpr (show 0 ≤ l by omega)
  grind

end FJ.MaxDet
