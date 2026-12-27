import FJ.CodingTheory.BinaryShadows.Basic

/-!
A binary independent-flat bound in the form needed for the shortening.
A layer consists of pivots which eliminate only one original column class each.
-/
namespace FJ.BinaryShadows

open Classical
noncomputable section
variable {n : Nat}

def active (C : Code n) (i : Fin n) : Prop := ∃ x, C x ∧ x i = true
def same (C : Code n) (i j : Fin n) : Prop := ∀ x, C x → x i = x j
def multiple (C : Code n) (m : Nat) : Prop := ∀ i, active C i → m ≤ size (same C i)

theorem inactive {C : Code n} {i : Fin n} (h : ¬active C i) {x : Word n}
    (hx : C x) : x i = false :=
  Bool.eq_false_iff.mpr fun hi => h ⟨x, hx, hi⟩

theorem active_cut {C : Code n} {s : List (Fin n)} {i : Fin n}
    (h : active (cut C s) i) : active C i := by
  obtain ⟨x, hx, hi⟩ := h
  exact ⟨x, hx.1, hi⟩

theorem cut_cons (C : Code n) (s : List (Fin n)) (i : Fin n) :
    cut C (i :: s) = cut (cut C s) [i] := by
  funext x
  simp [cut, and_left_comm, and_comm]

theorem same_of_killed {C : Code n} (hC : Linear C) {i j : Fin n}
    (hi : active C i) (hj : active C j) (hk : ¬active (cut C [i]) j) :
    same C i j := by
  obtain ⟨v, hv, hvi⟩ := hi
  have eq : ∀ x, C x → x j = (x i && v j) := by
    intro x hx
    cases h : x i with
    | false =>
      exact inactive hk (x := x) ⟨hx, by simp [h]⟩
    | true =>
      have hz := inactive hk (x := x ⊞ v) ⟨hC.add_mem hx hv, by simp [h, hvi]⟩
      simp at hz
      exact hz
  obtain ⟨u, hu, huj⟩ := hj
  have hvj : v j = true := by
    have := eq u hu
    simp [huj] at this
    exact this.2
  intro x hx
  simpa [hvj] using (eq x hx).symm

theorem pivot_cost {C : Code n} {i : Fin n} (hi : active C i) :
    size (active (cut C [i])) + size (same C i) ≤ size (active C) := by
  apply size_disjoint (fun _ => active_cut)
  · obtain ⟨v, hv, hvi⟩ := hi
    exact fun j hj => ⟨v, hv, (hj v hv).symm.trans hvi⟩
  · rintro j ⟨v, hv, hvj⟩ hj
    have := hj v hv.1
    simp [hv.2 i (by simp), hvj] at this

theorem multiple_cut {C : Code n} {m : Nat} (h : multiple C m) (s : List (Fin n)) :
    multiple (cut C s) m := by
  intro i hi
  exact Nat.le_trans (h i (active_cut hi)) (size_mono fun j hj x hx => hj x hx.1)

theorem original_class {H K : Code n} {m : Nat} {i : Fin n}
    (sub : ∀ x, K x → H x) (hm : multiple H m) (hi : active K i)
    (small : size (same K i) < 2 * m) : ∀ j, same K i j → same H i j := by
  intro j hj
  apply Classical.byContradiction
  intro ne
  obtain ⟨u, hu, hui⟩ := hi
  have li := hm i ⟨u, sub u hu, hui⟩
  have lj := hm j ⟨u, sub u hu, (hj u hu).symm.trans hui⟩
  have total : size (same H i) + size (same H j) ≤ size (same K i) := by
    refine size_disjoint (fun a ha x hx => ha x (sub x hx))
      (fun a ha x hx => (hj x hx).trans (ha x (sub x hx))) ?_
    exact fun a ha hb => ne fun x hx => (ha x hx).trans (hb x hx).symm
  omega

/-- Twice the expected weight on a translate of a binary subspace. -/
def score (H : Code n) (x : Word n) :=
  size (active H) + 2 * size (fun i => ¬active H i ∧ x i = true)

theorem split_score {H : Code n} (hH : Linear H) {i : Fin n} {v : Word n}
    (hv : H v) (hi : v i = true) (x : Word n) :
    2 * score H x = score (cut H [i]) x + score (cut H [i]) (x ⊞ v) := by
  let K := cut H [i]
  let old := fun j => ¬active H j ∧ x j = true
  let new := fun y : Word n => fun j => ¬active K j ∧ y j = true
  let loss := fun j => active H j ∧ ¬active K j
  have flip : ∀ j, loss j → v j = true := by
    intro j hj
    exact (same_of_killed hH ⟨v, hv, hi⟩ hj.1 hj.2 v hv).symm.trans hi
  have s₁ : size (active H) = size (active K) + size loss := by
    apply size_split
    · intro j
      exact ⟨fun h => (Classical.em (active K j)).imp_right fun hn => ⟨h, hn⟩,
        fun h => h.elim active_cut And.left⟩
    · exact fun _ h h' => h'.2 h
  let p := fun j => loss j ∧ x j = true
  let q := fun j => loss j ∧ x j = false
  have s₂ : size loss = size p + size q := by
    apply size_split
    · intro j
      cases h : x j <;> simp [p, q, h]
    · exact fun _ a b => by have := a.2; have := b.2; grind
  have s₃ : size (new x) = size old + size p := by
    apply size_split
    · intro j
      have sub : active K j → active H j := active_cut
      unfold new old p loss
      grind
    · exact fun _ a b => a.1 b.1.1
  have s₄ : size (new (x ⊞ v)) = size old + size q := by
    apply size_split
    · intro j
      by_cases hj : active H j
      · by_cases hk : active K j
        · simp [new, old, q, loss, hj, hk]
        · simp [new, old, q, loss, hj, hk, flip j ⟨hj, hk⟩]
      · have hk : ¬active K j := fun h => hj (active_cut h)
        simp [new, old, q, loss, hj, hk, inactive hj hv]
    · exact fun _ a b => a.1 b.1.1
  change 2 * (size (active H) + 2 * size old) =
    size (active K) + 2 * size (new x) + (size (active K) + 2 * size (new (x ⊞ v)))
  omega

theorem mean_le {D H : Code n} (hD : Linear D) (hH : Linear H)
    (sub : ∀ x, H x → D x) {B : Nat} (bound : ∀ x, D x → weight x ≤ B)
    {x : Word n} (hx : D x) : score H x ≤ 2 * B := by
  by_cases h : ∃ i, active H i
  · obtain ⟨i, v, hv, hi⟩ := h
    let K := cut H [i]
    have dec : size (active K) < size (active H) := by
      have a := pivot_cost (C := H) (i := i) ⟨v, hv, hi⟩
      have b : 0 < size (same H i) := size_pos.mpr ⟨i, fun _ _ => rfl⟩
      unfold K
      omega
    have hK := hH.cut [i]
    have subK : ∀ y, K y → D y := fun y hy => sub y hy.1
    have h₁ := mean_le hD hK subK bound hx
    have h₂ := mean_le hD hK subK bound (hD.add_mem hx (sub v hv))
    have h₃ := split_score hH hv hi x
    omega
  · have off : ∀ i, ¬active H i := fun i hi => h ⟨i, hi⟩
    unfold score
    rw [size_empty off, size_eq (q := fun i => x i = true)
      (fun i => and_iff_right (off i))]
    have := bound x hx
    unfold weight at this
    omega
termination_by size (active H)
decreasing_by all_goals exact dec

/-- During a layer, a single word of the initial subcode can be made one
on every original column which is lost on the chosen pivots. -/
def covers (D H : Code n) (s : List (Fin n)) : Prop :=
  ∃ x, H x ∧ ∀ j, active D j → ¬active (cut D s) j → x j = true

theorem covers.step {D H : Code n} {s : List (Fin n)} {i : Fin n} {m : Nat}
    (hD : Linear D) (hH : Linear H) (sub : ∀ x, H x → D x)
    (hx : covers D H s) (hm : multiple H m)
    (hi : active (cut H s) i) (small : size (same (cut H s) i) < 2 * m) :
    covers D H (i :: s) := by
  obtain ⟨x, h, hsat⟩ := hx
  have sub' : ∀ y, cut H s y → cut D s y := fun y hy => ⟨sub y hy.1, hy.2⟩
  have eq := original_class (H := H) (fun _ hy => hy.1) hm hi small
  obtain ⟨v, hv, hvi⟩ := hi
  have hiD : active (cut D s) i := ⟨v, sub' v hv, hvi⟩
  let y := if x i then x else x ⊞ v
  have hy : H y := by unfold y; split; exact h; exact hH.add_mem h hv.1
  have hyi : y i = true := by cases b : x i <;> simp [y, b, hvi]
  refine ⟨y, hy, ?_⟩
  intro j hj hk
  by_cases a : active (cut D s) j
  · rw [cut_cons] at hk
    have e := same_of_killed (hD.cut s) hiD a hk
    exact (eq j (fun t ht => e t (sub' t ht)) y hy).symm.trans hyi
  · have hvj := inactive a (sub' v hv)
    unfold y
    split <;> simp [hsat j hj a, hvj]

theorem covers.bound {D H : Code n} {s : List (Fin n)} {B : Nat}
    (hD : Linear D) (sub : ∀ x, H x → D x) (hb : ∀ x, D x → weight x ≤ B)
    (cover : covers D H s)
    (drop : size (active (cut D s)) + s.length ≤ size (active D)) :
    size (active D) + s.length ≤ 2 * B := by
  obtain ⟨x, hx, sat⟩ := cover
  have h := mean_le hD (hD.cut s) (fun _ hy => hy.1) hb (sub x hx)
  let loss := fun j => active D j ∧ ¬active (cut D s) j
  have eq : size (active D) = size (active (cut D s)) + size loss := by
    apply size_split
    · intro j
      exact ⟨fun a => (Classical.em (active (cut D s) j)).imp_right fun b => ⟨a, b⟩,
        fun a => a.elim active_cut And.left⟩
    · exact fun _ a b => b.2 a
  have le : size loss ≤ size (fun j => ¬active (cut D s) j ∧ x j = true) :=
    size_mono fun j a => ⟨a.2, sat j a.1 a.2⟩
  unfold score at h
  omega

private theorem extend_layer {D H : Code n} {B m : Nat} (hD : Linear D)
    (hH : Linear H) (sub : ∀ x, H x → D x) (hb : ∀ x, D x → weight x ≤ B)
    (hm : multiple H m) (pos : 0 < m) (s : List (Fin n))
    (cover : covers D H s)
    (dropD : size (active (cut D s)) + s.length ≤ size (active D))
    (dropH : size (active (cut H s)) + m * s.length ≤ size (active H)) :
    ∃ t : List (Fin n), multiple (cut H t) (2 * m) ∧
      size (active D) + t.length ≤ 2 * B ∧
      size (active (cut H t)) + m * t.length ≤ size (active H) := by
  by_cases done : multiple (cut H s) (2 * m)
  · exact ⟨s, done, covers.bound hD sub hb cover dropD, dropH⟩
  have bad : ∃ i, active (cut H s) i ∧ size (same (cut H s) i) < 2 * m := by
    apply Classical.byContradiction
    exact fun h => done fun i hi => Nat.le_of_not_gt fun gt => h ⟨i, hi, gt⟩
  obtain ⟨i, hi, small⟩ := bad
  have costH := pivot_cost hi
  have payH := multiple_cut hm s i hi
  have hiD : active (cut D s) i := by
    obtain ⟨v, hv, hvi⟩ := hi
    exact ⟨v, ⟨sub v hv.1, hv.2⟩, hvi⟩
  have costD := pivot_cost hiD
  have payD : 0 < size (same (cut D s) i) := size_pos.mpr ⟨i, fun _ _ => rfl⟩
  have dec : size (active (cut H (i :: s))) < size (active (cut H s)) := by
    rw [cut_cons]
    omega
  refine extend_layer hD hH sub hb hm pos (i :: s)
    (covers.step hD hH sub cover hm hi small) ?_ ?_
  · rw [cut_cons, List.length_cons]
    omega
  · rw [cut_cons, List.length_cons, Nat.mul_succ]
    omega
termination_by size (active (cut H s))
decreasing_by exact dec

private theorem layer {D H : Code n} {B m : Nat} (hD : Linear D)
    (hH : Linear H) (sub : ∀ x, H x → D x) (hb : ∀ x, D x → weight x ≤ B)
    (hm : multiple H m) (pos : 0 < m) :
    ∃ t : List (Fin n), multiple (cut H t) (2 * m) ∧
      size (active D) + t.length ≤ 2 * B ∧
      size (active (cut H t)) + m * t.length ≤ size (active H) := by
  apply extend_layer hD hH sub hb hm pos []
  · rw [covers, cut_nil]
    exact ⟨_, hH.zero_mem, fun _ h h' => (h' h).elim⟩
  · simp [cut_nil]
  · simp [cut_nil]

private theorem finish {H : Code n} (hm : multiple H 8) :
    ∃ s : List (Fin n), (∀ x, cut H s x → x = zero n) ∧
      8 * s.length ≤ size (active H) := by
  by_cases a : ∃ i, active H i
  · obtain ⟨i, hi⟩ := a
    have c := pivot_cost hi
    have p := hm i hi
    have dec : size (active (cut H [i])) < size (active H) := by omega
    obtain ⟨s, kill, le⟩ := finish (multiple_cut hm [i])
    refine ⟨[i] ++ s, ?_, ?_⟩
    · rw [cut_append]
      exact kill
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega
  · refine ⟨[], ?_, by simp⟩
    intro x hx
    funext i
    exact inactive (C := H) (fun h => a ⟨i, h⟩) hx.1
termination_by size (active H)
decreasing_by exact dec

/-- The linear minorant of the independent-flat estimate at ranks 3 and 4.
Projection to the resulting list is injective, even with repeated columns. -/
theorem anticode {D : Code n} {B : Nat} (hD : Linear D)
    (hb : ∀ x, D x → weight x ≤ B) :
    ∃ s : List (Fin n), (∀ x, cut D s x → x = zero n) ∧
      8 * s.length + 16 * size (active D) ≤ 34 * B := by
  have hm : multiple D 1 := fun i _ => size_pos.mpr ⟨i, fun _ _ => rfl⟩
  obtain ⟨a, ha, ca, da⟩ := layer hD hD (fun _ h => h) hb hm (by decide)
  obtain ⟨b, hb', cb, db⟩ := layer hD (hD.cut a) (fun _ h => h.1) hb ha (by decide)
  obtain ⟨c, hc, cc, dc⟩ := layer hD ((hD.cut a).cut b) (fun _ h => h.1.1) hb hb' (by decide)
  obtain ⟨t, kill, ht⟩ := finish hc
  refine ⟨a ++ b ++ c ++ t, ?_, ?_⟩
  · simp only [cut_append]
    exact kill
  · simp only [List.length_append]
    omega

end
end FJ.BinaryShadows
