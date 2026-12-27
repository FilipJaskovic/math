import FJ.CodingTheory.BinaryShadows.Basic

/-!
Extending a functional from a shortening and counting information sets.
-/
namespace FJ.BinaryShadows
open Classical
noncomputable section

variable {n : Nat} {C : Code n}

/-- Any word orthogonal to the shortening can be corrected on the deleted
positions to a word of the self-dual code. -/
theorem SelfDual.extend (h : SelfDual C) (s : List (Fin n)) (a : Word n)
    (ha : ∀ x, cut C s x → dot a x = false) :
    ∃ c, C c ∧ ∀ i, i ∉ s → c i = a i := by
  induction s generalizing a with
  | nil =>
    rw [cut_nil] at ha
    exact ⟨a, (h _).mpr ha, fun _ _ => rfl⟩
  | cons i s ih =>
    by_cases b : ∀ x, cut C s x → dot a x = false
    · obtain ⟨v, hv, he⟩ := ih a b
      exact ⟨v, hv, fun j hj => he j (fun hj' => hj (List.mem_cons_of_mem _ hj'))⟩
    have bad : ∃ v, cut C s v ∧ dot a v = true := by
      exact Classical.byContradiction fun k => b fun x hx =>
        Bool.eq_false_iff.mpr fun d => k ⟨x, hx, d⟩
    obtain ⟨v, hv, hd⟩ := bad
    have van : ∀ x, cut C s x → x i = false → dot a x = false := by
      intro x hx xi
      apply ha x
      exact ⟨hx.1, by simp [xi]; exact hx.2⟩
    have vi : v i = true := by
      cases hi : v i
      · have := van v hv hi
        simp [hd] at this
      · rfl
    have comm (x y : Word n) : dot x y = dot y x := by simp [dot, and_comm]
    have hb : ∀ x, cut C s x → dot (a ⊞ unit i) x = false := by
      intro x hx
      rw [dot_add, dot_unit]
      cases hi : x i
      · simp [van x hx hi]
      · have dz := van (x ⊞ v) ((h.linear.cut s).add_mem hx hv) (by simp [hi, vi])
        rw [comm, dot_add, comm x, comm v, hd] at dz
        simp at dz
        simp [dz]
    obtain ⟨v', hv', e⟩ := ih _ hb
    refine ⟨v', hv', ?_⟩
    intro j hj
    rw [List.mem_cons, not_or] at hj
    rw [e j hj.2]
    simp [unit, Ne.symm hj.1]

private noncomputable def strings (k : Nat) : List (List Bool) :=
  Nat.rec (motive := fun _ => List (List Bool)) [[]]
    (fun _ words => words.map (false :: ·) ++ words.map (true :: ·)) k

private theorem strings_zero : strings 0 = [[]] := rfl

private theorem strings_step (k : Nat) :
    strings (k+1) = (strings k).map (false :: ·) ++ (strings k).map (true :: ·) := rfl

private theorem strings_length (k : Nat) : (strings k).length = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [strings_step, ih, Nat.pow_succ, Nat.mul_two]

private theorem strings_mem (b : List Bool) (k : Nat) :
    b ∈ strings k ↔ b.length = k := by
  induction k generalizing b with
  | zero => simp [strings_zero]
  | succ k ih =>
    cases b with
    | nil => simp [strings]
    | cons a b => cases a <;> simp [strings_step, ih]

private theorem strings_nodup (k : Nat) : (strings k).Nodup := by
  induction k with
  | zero => simp [strings_zero]
  | succ k ih =>
    rw [strings_step, List.nodup_append]
    refine ⟨List.Pairwise.map _ (by simp) ih, List.Pairwise.map _ (by simp) ih, ?_⟩
    simp

private theorem prescribe (t : List (Fin n)) (ht : t.Nodup)
    (b : List Bool) (hb : b.length = t.length) : ∃ x : Word n, t.map x = b := by
  induction t generalizing b with
  | nil => exact ⟨zero n, by simp [List.eq_nil_of_length_eq_zero hb]⟩
  | cons i t ih =>
    cases b with
    | nil => simp at hb
    | cons y b =>
      obtain ⟨hi, h⟩ := List.nodup_cons.mp ht
      obtain ⟨x, hx⟩ := ih h b (by simpa using hb)
      let v : Word n := fun j => if i = j then y else x j
      have e : t.map v = t.map x := List.map_congr_left fun j hj => by
        have hne : i ≠ j := by rintro rfl; exact hi hj
        simp [v, hne]
      exact ⟨v, by rw [List.map_cons, e, hx]; simp [v]⟩

/-- If a projection is injective, the complementary projection is
surjective by self-duality. Count the two sets of bit strings. -/
theorem SelfDual.information (h : SelfDual C) (s : List (Fin n))
    (kill : ∀ x, cut C s x → x = zero n) : n ≤ 2 * s.length := by
  let t := indices fun i => i ∉ s
  have realize : ∀ b : List Bool, ∃ c, b ∈ strings t.length → C c ∧ t.map c = b := by
    intro b
    by_cases hb : b ∈ strings t.length
    · obtain ⟨a, ha⟩ := prescribe t (nodup_indices _) b ((strings_mem _ _).mp hb)
      obtain ⟨c, hc, e⟩ := h.extend s a (by
        intro x hx
        rw [kill x hx]
        unfold dot
        rw [size_empty (by simp [zero])]
        rfl)
      exact ⟨c, fun _ => ⟨hc, (List.map_congr_left fun _ hi => e _ (mem_indices.mp hi)).trans ha⟩⟩
    · exact ⟨zero n, fun e => (hb e).elim⟩
  let f := fun b => Classical.choose (realize b)
  have spec : ∀ b, b ∈ strings t.length → C (f b) ∧ t.map (f b) = b :=
    fun b => Classical.choose_spec (realize b)
  let g := fun b => s.map (f b)
  have distinct : ((strings t.length).map g).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (strings_nodup t.length)
    intro a b ha hb ne eq
    obtain ⟨ca, ea⟩ := spec a ha
    obtain ⟨cb, eb⟩ := spec b hb
    have hz : cut C s (f a ⊞ f b) := by
      refine ⟨h.linear.add_mem ca cb, fun i hi => ?_⟩
      simp [List.map_inj_left.mp (show s.map (f a) = s.map (f b) from eq) i hi]
    have e : f a = f b := by
      funext i
      have := congrFun (kill _ hz) i
      simpa [zero] using this
    exact ne (ea.symm.trans ((congrArg (fun x => t.map x) e).trans eb))
  have card : ((strings t.length).map g).length ≤ (strings s.length).length := by
    apply distinct.length_le_of_subset
    intro y hy
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
    exact (strings_mem _ _).mpr (List.length_map _)
  rw [List.length_map, strings_length, strings_length] at card
  have tle := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp card
  have sle : size (fun i => i ∈ s) ≤ s.length :=
    (nodup_indices _).length_le_of_subset fun _ hi => mem_indices.mp hi
  have sc := size_compl (fun i => i ∈ s)
  change size (fun i => i ∈ s) + t.length = n at sc
  omega

end
end FJ.BinaryShadows
