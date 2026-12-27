import FJ.Combinatorics.MaximalDeterminants.AffineBorder
import FJ.Combinatorics.MaximalDeterminants.ErasureUpper

/-! Signed permutations and extension of two orthogonal sign rows. -/

namespace FJ.MaxDet

variable {α β γ η : Type}

theorem assign {I : List α} {J : List β} (d : I.Nodup) (h : I.length = J.length) (b : β) :
    ∃ f : α → β, I.map f = J := by
  classical
  induction I generalizing J with
  | nil => exact ⟨fun _ => b,by cases J <;> simp_all⟩
  | cons i I ih =>
    cases J with
    | nil => simp at h
    | cons j J =>
      obtain ⟨hi,q⟩ := List.nodup_cons.mp d
      obtain ⟨f,e⟩ := ih q (by simpa using h)
      let g := fun k => if k = i then j else f k
      have m : I.map g = I.map f :=
        List.map_congr_left fun k hk => if_neg (by grind)
      exact ⟨g,by rw [List.map_cons,m,e]; simp [g]⟩

theorem assign_split {I : List α} (d : I.Nodup) (p q : α → Bool)
    (h : (I.filter p).length = (I.filter q).length) :
    ∃ f : α → α, (I.map f).Perm I ∧ ∀ i ∈ I, q (f i) = p i := by
  by_cases z : I = []
  · exact ⟨id,by simp [z]⟩
  obtain ⟨b,_⟩ := List.exists_mem_of_ne_nil I z
  have t := List.filter_append_perm p I
  have s := List.filter_append_perm q I
  have m : (I.filter (fun i => !p i)).length = (I.filter (fun i => !q i)).length := by
    have := t.length_eq
    have e := s.length_eq
    simp only [List.length_append] at *; omega
  obtain ⟨f,g⟩ := assign (d.filter _) h b
  obtain ⟨f',g'⟩ := assign (d.filter _) m b
  let u := fun i => if p i then f i else f' i
  have a : (I.filter p).map u = I.filter q := by
    rw [← g]; exact List.map_congr_left fun _ hi => if_pos (List.mem_filter.mp hi).2
  have c : (I.filter (fun i => !p i)).map u = I.filter (fun i => !q i) := by
    rw [← g']; exact List.map_congr_left fun i hi => if_neg (by simpa using (List.mem_filter.mp hi).2)
  refine ⟨u,?_,?_⟩
  · have := t.map u
    rw [List.map_append,a,c] at this
    exact this.symm.trans s
  intro i hi
  by_cases e : p i
  · have r : u i ∈ I.filter q := a ▸ List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨hi,e⟩,rfl⟩
    exact (List.mem_filter.mp r).2.trans e.symm
  have r : u i ∈ I.filter (fun i => !q i) := by
    rw [← c]; exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨hi,by simp [e]⟩,rfl⟩
  have := (List.mem_filter.mp r).2
  simp_all

theorem Hadamard.reindex [DecidableEq α] [DecidableEq γ]
    {A : Matrix α β} {I : List α} {J : List β} {K : List γ} {L : List η}
    (h : Hadamard I J A) (f : γ → α) (g : η → β)
    (hf : ∀ i ∈ K, f i ∈ I) (inj : ∀ i ∈ K, ∀ j ∈ K, f i = f j → i = j)
    (hg : (L.map g).Perm J) :
    Hadamard K L (fun i j => A (f i) (g j)) := by
  constructor
  · exact fun i hi j hj => h.1 _ (hf i hi) _ (hg.subset (List.mem_map.mpr ⟨j,hj,rfl⟩))
  intro i hi k hk
  have l := hg.length_eq
  rw [List.length_map] at l
  have r := h.2 _ (hf i hi) _ (hf k hk)
  unfold gram mm transpose at r
  rw [← total_perm hg,total_map] at r
  rw [l,show δ i k = δ (f i) (f k) by
    by_cases b : i = k
    · subst k; simp
    rw [δ_zero b,δ_zero (fun e => b (inj i hi k hk e))]]
  exact r

variable [DecidableEq α] {I : List α} {J : List β} {A : Matrix α β}

theorem Hadamard.signing (h : Hadamard I J A) {r : α → Rat} {s : β → Rat}
    (hr : ∀ i ∈ I, Sign (r i)) (hs : ∀ j ∈ J, Sign (s j)) :
    Hadamard I J (fun i j => r i * s j * A i j) := by
  refine ⟨fun i hi j hj => ((hr i hi).mul (hs j hj)).mul (h.1 i hi j hj),?_⟩
  intro i hi k hk
  have t : gram J (fun i j => r i * s j * A i j) i k = r i*r k*gram J A i k := by
    unfold gram mm transpose; rw [← mul_total]
    apply total_congr
    intro j hj
    have := (hs j hj).square; grind
  rw [t,h.2 i hi k hk]
  by_cases e : i = k
  · subst k; rw [(hr i hi).square,Rat.one_mul]
  rw [δ_zero e]; grind

theorem Hadamard.columns (h : Hadamard I J A) {s : β → Rat} (hs : ∀ j ∈ J, Sign (s j)) :
    Hadamard I J (fun i j => s j * A i j) := by
  simpa only [Rat.one_mul] using h.signing (r := fun _ => 1) (fun _ _ => .inl rfl) hs

theorem Hadamard.rows (h : Hadamard I J A) {r : α → Rat} (hr : ∀ i ∈ I, Sign (r i)) :
    Hadamard I J (fun i j => r i * A i j) := by
  simpa only [Rat.mul_one] using h.signing hr (s := fun _ => 1) (fun _ _ => .inl rfl)

theorem Hadamard.neg (h : Hadamard I J A) : Hadamard I J (fun i j => -A i j) := by
  have t := h.rows (r := fun _ => -1) (fun _ _ => .inr rfl)
  rwa [show (fun i j => (-1)*A i j) = (fun i j => -A i j) by funext i j; grind] at t

omit [DecidableEq α] in
theorem sign_count {x y : β → Rat} (hx : ∀ j ∈ J, Sign (x j)) (hy : ∀ j ∈ J, Sign (y j)) :
    dot J x y = 2*((J.filter (fun j => decide (x j = y j))).length : Rat)-J.length := by
  induction J with
  | nil => simp [dot]; grind
  | cons j J ih =>
    have e := ih (fun _ hk => hx _ (List.mem_cons_of_mem _ hk))
      (fun _ hk => hy _ (List.mem_cons_of_mem _ hk))
    have t := hx j (by simp)
    have v := hy j (by simp)
    unfold dot at *
    rcases t with t|t <;> rcases v with v|v <;>
      simp only [total_cons,t,v,List.filter_cons,List.length_cons,Rat.natCast_add] <;> simp <;> grind

theorem Hadamard.extend_pair (h : Hadamard I J A) (d : J.Nodup)
    {i k : α} (hi : i ∈ I) (hk : k ∈ I) (ne : i ≠ k)
    {x y : β → Rat} (hx : ∀ j ∈ J, Sign (x j)) (hy : ∀ j ∈ J, Sign (y j))
    (p : dot J x y = 0) :
    ∃ B, Hadamard I J B ∧ (∀ j ∈ J, B i j = x j) ∧ (∀ j ∈ J, B k j = y j) := by
  have l : (J.filter (fun j => decide (x j = y j))).length =
      (J.filter (fun j => decide (A i j = A k j))).length := by
    have r := h.2 i hi k hk
    rw [δ_zero ne,Rat.mul_zero,gram_at,sign_count (h.1 i hi) (h.1 k hk)] at r
    rw [sign_count hx hy] at p
    apply Rat.natCast_inj.mp; grind
  obtain ⟨f,s,e⟩ := assign_split d _ _ l
  let c := fun j => x j * A i (f j)
  have w (j : β) (hj : j ∈ J) : f j ∈ J := s.subset (List.mem_map.mpr ⟨j,hj,rfl⟩)
  have g : Hadamard I J (fun i j => A i (f j)) :=
    h.reindex id f (fun _ u => u) (fun _ _ _ _ u => u) s
  have t := g.columns (s := c) (fun j hj => (hx j hj).mul (h.1 i hi _ (w j hj)))
  refine ⟨_,t,?_,?_⟩
  · intro j hj
    have := (h.1 i hi _ (w j hj)).square; unfold c; grind
  intro j hj
  have a := e j hj
  simp at a
  have b := h.1 i hi _ (w j hj)
  have u := h.1 k hk _ (w j hj)
  have v := hx j hj
  have z := hy j hj
  unfold c; unfold Sign at *; grind

end FJ.MaxDet
