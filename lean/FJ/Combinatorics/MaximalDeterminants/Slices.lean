import FJ.Combinatorics.MaximalDeterminants.OddCuts

/-! Partitions of a selected list by its projection, with product and cardinality identities. -/

namespace FJ.MaxDet

variable {α β : Type}

theorem prod_filter (I : List α) (p : α → Bool) (f : α → Rat) :
    prod (I.filter p) f = prod I (fun i => if p i then f i else 1) := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    rw [List.filter_cons,prod_cons]; split <;> simp only [prod_cons,ih,Rat.one_mul]

theorem prod_flat (L : List α) (f : α → List β) (g : β → Rat) :
    prod (L.flatMap f) g = prod L (fun i => prod (f i) g) := by
  induction L <;> simp only [List.flatMap_cons,List.flatMap_nil,prod_cons,prod_nil,prod_append, *]

theorem prod_half_sign (I : List α) (p : α → Bool) :
    prod I (fun i => if p i then (-1) else 1) = (-1 : Rat)^(I.filter p).length := by
  rw [← prod_filter I p (fun _ => -1),prod_const]

theorem neg_pow (k : Nat) : (-1 : Rat)^k = if k%2=0 then 1 else -1 := by
  split
  · exact Sign.even_pow (.inr rfl) (by assumption)
  · exact Sign.odd_pow (.inr rfl) (by omega)

theorem signs_cancel {x a b : Rat} (h : Sign x) (q : x*a = x*b) : a = b := by
  unfold Sign at h; grind

theorem signs_same {x y : Rat} (_h : Sign x) (g : Sign y) : x*y = 1 ↔ x = y := by
  unfold Sign at _h g; grind

theorem flat_min (I : List α) (f : α → List β) (k : Nat) (h : ∀ i ∈ I, k ≤ (f i).length) :
    I.length*k ≤ (I.flatMap f).length := by
  induction I with
  | nil => simp
  | cons i I ih =>
    rw [List.length_cons,Nat.succ_mul,List.flatMap_cons,List.length_append]
    have := ih (fun _ hi => h _ (List.mem_cons_of_mem _ hi))
    have := h i (by simp); omega

variable [DecidableEq α]

def slice (T : List β) (f : β → α) (i : α) := T.filter (fun v => decide (f v = i))

@[simp] theorem mem_slice {I : List β} {f : β → α} {i : α} {v : β} :
    v ∈ slice I f i ↔ v ∈ I ∧ f v = i := by simp [slice]

theorem slice_sub (I : List β) (f : β → α) (i : α) : slice I f i ⊆ I :=
  fun _ h => (mem_slice.mp h).1

theorem slice_unique {I : List β} (d : I.Nodup) (f : β → α) (i : α) : (slice I f i).Nodup :=
  d.filter _

theorem parts_unique {T : List β} {I : List α} (d : I.Nodup) (e : T.Nodup) (f : β → α) :
    (I.flatMap (slice T f)).Nodup := by
  refine List.pairwise_flatMap.mpr ⟨fun _ _ => slice_unique e _ _,d.imp ?_⟩
  intro i j h x hx y hy g
  subst y
  exact h ((mem_slice.mp hx).2.symm.trans (mem_slice.mp hy).2)

theorem parts_sub (T : List β) (I : List α) (f : β → α) :
    I.flatMap (slice T f) ⊆ T := by
  intro x hx
  obtain ⟨i,_,u⟩ := List.mem_flatMap.mp hx
  exact slice_sub _ _ i u

theorem parts_perm {T : List β} {I : List α} (d : I.Nodup) (e : T.Nodup) {f : β → α}
    (loc : ∀ x ∈ T, f x ∈ I) : (I.flatMap (slice T f)).Perm T := by
  have t : T ⊆ I.flatMap (slice T f) :=
    fun x hx => List.mem_flatMap.mpr ⟨f x,loc x hx,mem_slice.mpr ⟨hx,rfl⟩⟩
  have g := parts_unique d e f
  have u := parts_sub T I f
  exact perm_of_len g u (Nat.le_antisymm (subset_length u g) (subset_length t e))

theorem parts_count {T : List β} {I : List α} (d : I.Nodup) (e : T.Nodup) (f : β → α)
    (k : Nat) (h : ∀ i ∈ I, k ≤ (slice T f i).length) :
    I.length*k ≤ T.length :=
  Nat.le_trans (flat_min _ _ k h) (subset_length (parts_sub T I f) (parts_unique d e f))

theorem parts_prod {T : List β} {I : List α} (d : I.Nodup) (e : T.Nodup) {f : β → α}
    (loc : ∀ x ∈ T, f x ∈ I) (g : β → Rat) :
    prod T g = prod I (fun i => prod (slice T f i) g) := by
  rw [← prod_perm (parts_perm d e loc),prod_flat]

omit [DecidableEq α] in
theorem inactive {I : List α} {T : List β} (d : I.Nodup) (f : β → α)
    (p : T.length < I.length) : ∃ i ∈ I, ∀ v ∈ T, f v ≠ i := by
  apply Classical.byContradiction
  intro h
  have b : I ⊆ T.map f := by
    intro i hi
    apply Classical.byContradiction
    intro g
    exact h ⟨i,hi,fun v hv e => g (List.mem_map.mpr ⟨v,hv,e⟩)⟩
  have t := subset_length b d
  rw [List.length_map] at t; omega

end FJ.MaxDet
