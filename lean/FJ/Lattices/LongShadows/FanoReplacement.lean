import FJ.Lattices.LongShadows.FanoTriangles

/-!
# Four-position differences

Replacing two vertices changes four positions. Its indicator has
even sum on every relation. A family of such changes, one in each
old triangle, has disjoint supports. This supplies the input to the
selector in §10.
-/

namespace FJ.Lattices.LongShadows.IntLattice.Fano

variable {α : Type} [DecidableEq α] {k : Nat}

def hits (s D : List α) : Nat := (s.filter fun x => decide (x ∈ D)).length

theorem hits_cons (x : α) (s D : List α) :
    hits (x :: s) D = (if x ∈ D then 1 else 0) + hits s D := by
  by_cases hx : x ∈ D <;> simp [hits, hx, Nat.add_comm]

theorem hits_append (s t D : List α) : hits (s ++ t) D = hits s D + hits t D := by
  simp [hits]

theorem hits_comm {s D : List α} (hs : s.Nodup) (hd : D.Nodup) : hits s D = hits D s := by
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (hs.filter _) (hd.filter _)).mpr
  simp [and_comm]

private theorem diff_count {T U D : List α}
    (h : ∀ x, x ∈ D ↔ ¬ (x ∈ T ↔ x ∈ U)) (s : List α) :
    hits s D % 2 = ((s.filter fun x => decide (x ∉ T)).length +
      (s.filter fun x => decide (x ∉ U)).length) % 2 := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    rw [hits_cons]
    by_cases ht : x ∈ T <;> by_cases hu : x ∈ U <;>
      simp only [h, ht, hu, List.filter_cons, not_true_eq_false, not_false_eq_true,
        decide_true, decide_false, iff_true, iff_false, if_true,
        Bool.false_eq_true, if_false, List.length_cons] <;> omega

namespace System

variable {S : System α k} {T U : List α} {a b c p q : α}

def changed (T : List α) (a b p q : α) : List α :=
  p :: q :: T.filter (fun t => decide (t ≠ a ∧ t ≠ b))

theorem mem_changed {x : α} : x ∈ changed T a b p q ↔
    x = p ∨ x = q ∨ (x ∈ T ∧ x ≠ a ∧ x ≠ b) := by
  simp [changed]

/-- The two triangles involved in a single replacement. -/
structure Change (S : System α k) (T : List α) (a b c p q : α) : Prop where
  old : S.Line T a b c
  p_out : p ∉ T
  q_out : q ∉ T
  new : S.Line (changed T a b p q) c p q

theorem Line.exchange (l : S.Line T a b c) : ∃ p q, S.Change T a b c p q := by
  obtain ⟨p, q, hp, hq, hu⟩ :=
    S.replace l.lead a l.first b l.second c l.third l.nodup l.rel
  change S.lead (changed T a b p q) at hu
  have hc : c ∈ changed T a b p q :=
    mem_changed.mpr (.inr (.inr ⟨l.third, Ne.symm l.ne.2.1, Ne.symm l.ne.2.2⟩))
  have ha : a ∉ changed T a b p q := by
    have := l.first
    rw [mem_changed]
    grind
  obtain ⟨u, v, h, htu, htv⟩ := l.outside hu hc ha
  have hu' := mem_changed.mp h.second
  have hv' := mem_changed.mp h.third
  have huv := h.ne.2.2
  have he : u = p ∧ v = q ∨ u = q ∧ v = p := by grind
  refine ⟨p, q, l, hp, hq, ?_⟩
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · exact h.swap

namespace Change

theorem swap (r : S.Change T a b c p q) : S.Change T a b c q p :=
  ⟨r.old, r.q_out, r.p_out, r.new.swap.transport (.swap q p _) (.refl _)⟩

theorem lost (r : S.Change T a b c p q) :
    a ∉ changed T a b p q ∧ b ∉ changed T a b p q := by
  have := r.old.first
  have := r.old.second
  have := r.p_out
  have := r.q_out
  simp only [mem_changed]
  grind

theorem nodup (r : S.Change T a b c p q) : [a,b,p,q].Nodup := by
  have := r.old.first
  have := r.old.second
  have := r.p_out
  have := r.q_out
  have := r.old.ne
  have := r.new.ne
  simp
  grind

theorem active (r : S.Change T a b c p q) : ∀ x ∈ [a,b,p,q], S.active x := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact active_of_mem r.old.lead r.old.first
  · exact active_of_mem r.old.lead r.old.second
  · exact active_of_mem r.new.lead r.new.second
  · exact active_of_mem r.new.lead r.new.third

theorem diff (r : S.Change T a b c p q) (x : α) :
    x ∈ [a,b,p,q] ↔ ¬ (x ∈ T ↔ x ∈ changed T a b p q) := by
  have := r.p_out
  have := r.q_out
  have := r.old.first
  have := r.old.second
  simp only [mem_changed, List.mem_cons, List.not_mem_nil]
  grind

theorem even (r : S.Change T a b c p q) {s : List α} (hs : s.Nodup)
    (ha : ∀ x ∈ s, S.active x) (hr : S.rel s) : hits s [a,b,p,q] % 2 = 0 := by
  rw [diff_count r.diff, Nat.add_mod, S.flip s hs ha hr r.old.lead, S.flip s hs ha hr r.new.lead]

theorem disjoint {a' b' c' p' q' : α} (r : S.Change T a b c p q)
    (r' : S.Change T a' b' c' p' q')
    (hd : ∀ x ∈ [a,b,c], x ∉ [a',b',c']) : ∀ x ∈ [a,b,p,q], x ∉ [a',b',p',q'] := by
  have hc : c' ∈ changed T a b p q := by
    apply mem_changed.mpr
    refine .inr (.inr ⟨r'.old.third, ?_, ?_⟩)
    · intro he
      exact hd a (by simp) (by simp [he])
    · intro he
      exact hd b (by simp) (by simp [he])
  have hc' : c ∉ [c',p',q'] := by
    have := hd c (by simp)
    have := r.old.third
    have := r'.p_out
    have := r'.q_out
    simp only [List.mem_cons, List.not_mem_nil] at *
    grind
  have hs := r.new.separate r'.new hc hc'
  have := r.old.first
  have := r.old.second
  have := r'.old.first
  have := r'.old.second
  have := r.p_out
  have := r.q_out
  have := r'.p_out
  have := r'.q_out
  intro x hx hx'
  specialize hs x
  specialize hd x
  simp only [List.mem_cons, List.not_mem_nil] at hs hd hx hx'
  grind

end Change

/-- Choose one single replacement for each triangle. -/
structure Moves (S : System α k) (T : List α) where
  a : Fin k → α
  b : Fin k → α
  c : Fin k → α
  p : Fin k → α
  q : Fin k → α
  move : ∀ i, S.Change T (a i) (b i) (c i) (p i) (q i)
  sep : ∀ i j, i ≠ j → ∀ x ∈ [a i,b i,c i], x ∉ [a j,b j,c j]

theorem moves_of_lead (hT : S.lead T) : Nonempty (S.Moves T) := by
  obtain ⟨t, _, hinj, h⟩ := indexed hT
  have hex : ∀ i, ∃ d : α × α, S.Change T (t i 0) (t i 1) (t i 2) d.1 d.2 := by
    intro i
    obtain ⟨p, q, r⟩ := (h i).exchange
    exact ⟨(p,q), r⟩
  obtain ⟨d, hd⟩ := Classical.axiomOfChoice hex
  refine ⟨⟨fun i => t i 0, fun i => t i 1, fun i => t i 2, fun i => (d i).1,
    fun i => (d i).2, hd, ?_⟩⟩
  intro i j hij x hx hx'
  obtain ⟨u, _, hu⟩ := (List.mem_map (f := t i) (l := List.finRange 3)).mp hx
  obtain ⟨v, _, hv⟩ := (List.mem_map (f := t j) (l := List.finRange 3)).mp hx'
  exact hij (hinj i j u v (hu.trans hv.symm)).1

namespace Moves

variable (M : S.Moves T)

def four (i : Fin k) : List α := [M.a i,M.b i,M.p i,M.q i]

def D : List α := (List.finRange k).flatMap M.four

theorem subset (i : Fin k) : M.four i ⊆ M.D :=
  fun _ hx => List.mem_flatMap.mpr ⟨i, List.mem_finRange _, hx⟩

theorem nodup : M.D.Nodup :=
  flat_nodup (fun i => (M.move i).nodup) fun i j h =>
    (M.move i).disjoint (M.move j) (M.sep i j h)

theorem active : ∀ x ∈ M.D, S.active x := by
  intro x hx
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hx
  exact (M.move i).active x hi

theorem length : M.D.length = 4 * k := flat_length fun _ => rfl

theorem even (s : List α) (hs : s ⊆ M.D) (hn : s.Nodup) (hr : S.rel s) :
    s.length % 2 = 0 := by
  have ha : ∀ x ∈ s, S.active x := fun x hx => M.active x (hs hx)
  have he : ∀ I : List (Fin k), hits (I.flatMap M.four) s % 2 = 0 := by
    intro I
    induction I with
    | nil => rfl
    | cons i I ih =>
      rw [List.flatMap_cons, hits_append, Nat.add_mod, four, hits_comm (M.move i).nodup hn,
        (M.move i).even hn ha hr, ih]
  have h := he (List.finRange k)
  change hits M.D s % 2 = 0 at h
  rw [hits_comm M.nodup hn, hits, List.filter_eq_self.mpr] at h
  · exact h
  · exact fun _ hx => decide_eq_true (hs hx)

/-- The only use of the selector. -/
theorem select : ∃ U, S.lead U ∧ ∀ x ∈ U, x ∉ M.D :=
  S.selector _ M.nodup M.active M.length M.even

end Moves
end System
end FJ.Lattices.LongShadows.IntLattice.Fano
