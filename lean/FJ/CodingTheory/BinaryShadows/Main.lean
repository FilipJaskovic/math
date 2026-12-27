import FJ.CodingTheory.BinaryShadows.Duality
import FJ.CodingTheory.BinaryShadows.Projection
import FJ.CodingTheory.BinaryShadows.Equality
import FJ.CodingTheory.BinaryShadows.Lattices
import FJ.CodingTheory.BinaryShadows.Orthogonal
import FJ.CodingTheory.BinaryShadows.RootExtension

/-! The sharp reduced length bound for binary self-dual codes. -/
namespace FJ.BinaryShadows

open Classical
noncomputable section

variable {n : Nat} {C : Code n}

theorem weight_add (x y : Word n) :
    weight (x ⊞ y) + 2 * size (fun i => x i = true ∧ y i = true) = weight x + weight y := by
  let a := fun i => x i = true ∧ y i = false
  let b := fun i => x i = false ∧ y i = true
  let c := fun i => x i = true ∧ y i = true
  have hx : weight x = size a + size c := by
    apply size_split <;> unfold a c <;> grind
  have hy : weight y = size b + size c := by
    apply size_split <;> unfold b c <;> grind
  have hz : weight (x ⊞ y) = size a + size b := by
    apply size_split <;> simp only [a, b, plus_apply] <;> grind
  rw [hx, hy, hz]
  change size a + size b + 2 * size c = _
  omega

theorem weight_complement (x : Word n) : weight (x ⊞ one n) + weight x = n := by
  have h := weight_add x (one n)
  have he : weight (one n) = n := by simpa [weight, one] using (size_all (n := n))
  rw [he, size_eq (q := fun i => x i = true) (fun _ => by simp [one])] at h
  unfold weight at *
  omega

private def half (x : Word n) := decide (weight x / 2 % 2 = 1)

private theorem half_add (h : SelfDual C) {x y : Word n} (hx : C x) (hy : C y) :
    half (x ⊞ y) = (half x ^^ half y) := by
  have h₁ := weight_add x y
  have h₂ := (h _).mp hx y hy
  have h₃ := h.even hx
  have h₄ := h.even hy
  simp [dot] at h₂
  unfold half
  grind

/-- Solve the shadow equations one coordinate at a time. -/
private theorem lift_shadow (h : SelfDual C) (s : List (Fin n)) (a : Word n)
    (ha : ∀ x, cut C s x → dot a x = half x) : ∃ x, Shadow C x := by
  induction s generalizing a with
  | nil =>
    rw [cut_nil] at ha
    exact ⟨a, ha⟩
  | cons i s ih =>
    by_cases b : ∀ x, cut C s x → dot a x = half x
    · exact ih a b
    have bad : ∃ v, cut C s v ∧ dot a v ≠ half v := by
      exact Classical.byContradiction fun k => b fun x hx =>
        Classical.byContradiction fun d => k ⟨x, hx, d⟩
    obtain ⟨v, hv, hd⟩ := bad
    have van : ∀ x, cut C s x → x i = false → dot a x = half x := by
      intro x hx xi
      exact ha x ⟨hx.1, by simp [xi]; exact hx.2⟩
    have vi : v i = true := by
      cases hi : v i
      · exact (hd (van v hv hi)).elim
      · rfl
    apply ih (a ⊞ unit i)
    intro x hx
    rw [dot_add, dot_unit]
    cases hi : x i
    · simp [van x hx hi]
    · have he := van (x ⊞ v) ((h.linear.cut s).add_mem hx hv) (by simp [hi, vi])
      have comm (p q : Word n) : dot p q = dot q p := by simp [dot, and_comm]
      rw [comm, dot_add, comm x, comm v, half_add h hx.1 hv.1] at he
      grind

private theorem minimize (P : Word n → Prop) (ex : ∃ x, P x) :
    ∃ z, P z ∧ ∀ y, P y → weight z ≤ weight y := by
  have descend (x : Word n) (hx : P x) :
      ∃ z, P z ∧ ∀ y, P y → weight z ≤ weight y := by
    induction e : weight x using Nat.strongRecOn generalizing x with
    | ind m ih =>
      by_cases good : ∀ y, P y → m ≤ weight y
      · exact ⟨x, hx, by rw [e]; exact good⟩
      have low : ∃ y, P y ∧ weight y < m :=
        Classical.byContradiction fun k => good fun y hy =>
          Nat.le_of_not_gt fun lt => k ⟨y, hy, lt⟩
      obtain ⟨y, hy, lt⟩ := low
      exact ih (weight y) lt y hy rfl
  exact ex.elim descend

theorem SelfDual.minimum (h : SelfDual C) :
    ∃ x, Shadow C x ∧ ∀ y, Shadow C y → weight x ≤ weight y := by
  have ex := lift_shadow h (List.finRange n) (zero n) (by
    intro x hx
    have e : x = zero n := funext fun i => hx.2 i (List.mem_finRange i)
    rw [e]
    unfold dot half weight
    rw [size_empty (by simp [zero]), size_empty (by simp [zero])])
  exact minimize (Shadow C) ex

/-- A word of minimum weight in its translate of the code. -/
def Leader (C : Code n) (x : Word n) : Prop :=
  ∀ c, C c → weight x ≤ weight (x ⊞ c)

private def deleted (C : Code n) (i : Fin n) : Prop :=
  ∃ c, C c ∧ weight c = 2 ∧ c i = true

private def lost (C : Code n) (x : Word n) (i : Fin n) : Prop :=
  x i = false ∧ ¬active (cut C (indices fun j => x j = true)) i

private theorem lost_pair (h : SelfDual C) {x : Word n} (least : Leader C x) {i : Fin n} (hi : lost C x i) :
    ∃ j, x j = true ∧ C (unit i ⊞ unit j) ∧ weight (unit i ⊞ unit j) = 2 := by
  let W := indices (fun j => x j = true)
  obtain ⟨c, hc, he⟩ := h.extend W (unit i) (fun y hy => by
    rw [dot_unit]; exact inactive hi.2 hy)
  have eq : ∀ a, x a = false → c a = decide (i = a) := fun a ha =>
    he a (by simp [W, ha])
  have ci : c i = true := by simp [eq i hi.1]
  let p := fun a => x a = true ∧ c a = true
  have total : weight c = size p + 1 := by
    rw [← size_single i]
    apply size_split
    · intro a
      cases ha : x a
      · simp [p, ha, eq a ha]; exact eq_comm
      · simp [p, ha]
        grind [lost]
    · exact fun _ a b => by have := hi.1; unfold p at a; grind
  have small := least _ hc
  have sum := weight_add x c
  have even := h.even hc
  change weight (x ⊞ c) + 2 * size p = _ at sum
  have count : size p = 1 := by omega
  obtain ⟨j, hxj, hcj⟩ := size_pos.mp (show 0 < size p by omega)
  have only : ∀ a, p a → a = j := by
    intro a ha
    apply Classical.byContradiction
    intro ne
    have le : size (fun b => b = j) + size (fun b => b = a) ≤ size p := by
      exact size_disjoint (by rintro _ rfl; exact ⟨hxj, hcj⟩) (by rintro _ rfl; exact ha)
        (by grind)
    rw [size_single, size_single] at le
    omega
  have ec : unit i ⊞ unit j = c := by
    funext a
    have hxi := hi.1
    cases ha : x a with
    | false =>
      have ne : j ≠ a := by grind
      simp [unit, ne, eq a ha]
    | true =>
      have ne : i ≠ a := by grind
      have hiff : c a = true ↔ j = a :=
        ⟨fun hca => (only a ⟨ha, hca⟩).symm, by rintro rfl; exact hcj⟩
      apply Bool.eq_iff_iff.mpr
      simp [unit, ne, hiff]
  exact ⟨j, hxj, ec ▸ hc, by rw [ec]; omega⟩

private theorem reduction (h : SelfDual C) {x : Word n} (least : Leader C x) :
    reducedLength C + n ≤
      2 * (size (active (cut C (indices fun j => x j = true))) + weight x) := by
  have choose : ∀ i, ∃ j, lost C x i →
      x j = true ∧ C (unit i ⊞ unit j) ∧ weight (unit i ⊞ unit j) = 2 := by
    intro i
    by_cases hi : lost C x i
    · obtain ⟨j, hj⟩ := lost_pair h least hi
      exact ⟨j, fun _ => hj⟩
    · exact ⟨i, fun a => (hi a).elim⟩
  let f := fun i => Classical.choose (choose i)
  have spec : ∀ i, lost C x i →
      x (f i) = true ∧ C (unit i ⊞ unit (f i)) ∧ weight (unit i ⊞ unit (f i)) = 2 :=
    fun i => Classical.choose_spec (choose i)
  have inj : ∀ i j, lost C x i → lost C x j → f i = f j → i = j := by
    intro i j hi hj e
    have orth := (h _).mp (spec i hi).2.1 _ (spec j hj).2.1
    have hi' := hi.1
    have hj' := hj.1
    have hf := (spec i hi).1
    have a : j ≠ f i := by grind
    have b : f i ≠ i := by grind
    rw [dot_add, dot_unit, dot_unit, ← e] at orth
    symm
    simpa [unit, a, b] using orth.symm
  have left : ∀ i, lost C x i → deleted C i := by
    intro i hi
    have ne : f i ≠ i := by have := (spec i hi).1; have := hi.1; grind
    exact ⟨_, (spec i hi).2.1, (spec i hi).2.2, by simp [unit, ne]⟩
  have right : ∀ i, lost C x i → deleted C (f i) ∧ x (f i) = true := by
    intro i hi
    have ne : i ≠ f i := by have := (spec i hi).1; have := hi.1; grind
    exact ⟨⟨_, (spec i hi).2.1, (spec i hi).2.2, by simp [unit, ne]⟩, (spec i hi).1⟩
  have rin := size_inject (q := fun i => deleted C i ∧ x i = true) f right inj
  have both : size (lost C x) + size (fun i => deleted C i ∧ x i = true) ≤
      size (deleted C) := by
    apply size_disjoint left (fun _ a => a.1)
    exact fun _ a b => by have := a.1; have := b.2; grind
  have red : size (deleted C) + reducedLength C = n := by
    have e : reducedLength C = size (fun i => ¬deleted C i) := by
      apply size_eq
      simp [deleted]
    rw [e, size_compl]
  let D := cut C (indices fun j => x j = true)
  have partition : size (fun i => ¬x i = true) = size (active D) + size (lost C x) := by
    apply size_split
    · intro i
      have off : active D i → x i = false := by
        rintro ⟨c, hc, ci⟩
        exact Bool.eq_false_iff.mpr fun a => by
          have := hc.2 i (mem_indices.mpr a)
          grind
      change _ ↔ active D i ∨ (x i = false ∧ ¬active D i)
      grind
    · exact fun _ a b => b.2 a
  have tot := size_compl (fun i => x i = true)
  unfold weight
  change reducedLength C + n ≤ 2 * (size (active D) + _)
  omega

/-- The reduction-aware inequality for an arbitrary coset leader.
For reduced C, it reads 22 * weight x ≤ 7 * n. -/
theorem coset_bound (h : SelfDual C) {x : Word n} (least : Leader C x) :
    4 * reducedLength C + 22 * weight x ≤ 11 * n := by
  let W := indices (fun i => x i = true)
  let D := cut C W
  have maxwt : ∀ y, D y → weight y ≤ n - 2 * weight x := by
    intro y hy
    have lower := least _ (h.linear.add_mem hy.1 h.one)
    rw [show x ⊞ (y ⊞ one n) = (x ⊞ y) ⊞ one n by
      funext i; simp] at lower
    have total := weight_complement (x ⊞ y)
    have e := weight_add x y
    rw [size_empty (by
      rintro i ⟨xi, yi⟩
      have := hy.2 i (mem_indices.mpr xi)
      grind)] at e
    omega
  obtain ⟨s, kill, le⟩ := anticode (h.linear.cut W) maxwt
  have info := h.information (W ++ s) (by rw [cut_append]; exact kill)
  rw [List.length_append] at info
  change n ≤ 2 * (weight x + s.length) at info
  have reduced := reduction h least
  have complement := least _ h.one
  have tot := weight_complement x
  change reducedLength C + n ≤ 2 * (size (active D) + weight x) at reduced
  change 8 * s.length + 16 * size (active D) ≤ _ at le
  omega

private theorem all_retained (red : ∀ x, C x → weight x ≠ 2) : reducedLength C = n := by
  unfold reducedLength
  rw [size_eq (q := fun _ => True) (by
    intro i
    exact iff_true_intro fun x hx hw => (red x hx hw).elim), size_all]

/-- Every translate of a reduced self-dual code contains a word of weight
at most 7n/22. -/
theorem covering (h : SelfDual C) (red : ∀ x, C x → weight x ≠ 2) (x : Word n) :
    ∃ c, C c ∧ 22 * weight (x ⊞ c) ≤ 7 * n := by
  let P := fun y => ∃ c, C c ∧ y = x ⊞ c
  obtain ⟨_, ⟨c, hc, rfl⟩, least⟩ :=
    minimize P ⟨_, zero n, h.linear.zero_mem, rfl⟩
  have leader : Leader C (x ⊞ c) := by
    intro v hv
    apply least
    refine ⟨_, h.linear.add_mem hc hv, ?_⟩
    funext i
    simp
  have estimate := coset_bound h leader
  rw [all_retained red] at estimate
  exact ⟨c, hc, by omega⟩

/-- Every binary self-dual code whose shadow has weights at least
(n - 8k)/2 has reduced length at most 22k. The hypothesis uses natural
addition to retain its ordinary meaning when n < 8k. -/
theorem sharp_length {k : Nat} (h : SelfDual C)
    (long : ∀ x, Shadow C x → n ≤ 2 * weight x + 8 * k) :
    reducedLength C ≤ 22 * k := by
  obtain ⟨x, hx, least⟩ := h.minimum
  have estimate := coset_bound h (x := x) (fun _ hc => least _ (Shadow.add h hx hc))
  have short := long x hx
  omega

theorem reduced_code {k : Nat} (h : SelfDual C)
    (red : ∀ x, C x → weight x ≠ 2)
    (long : ∀ x, Shadow C x → n ≤ 2 * weight x + 8 * k) :
    n ≤ 22 * k := by
  rw [← all_retained red]
  exact sharp_length h long

/-- Theorem B equality (forward): a coset leader `x` of a reduced self-dual code `C` attaining
`22 * weight x = 7 * n` forces `C` to be equivalent to `GolaySum k` (with `n = 22 * k`)
and `x` to lie in the shadow `S(C)`. -/
theorem covering_eq (h : SelfDual C) (red : ∀ c, C c → weight c ≠ 2)
    {x : Word n} (least : Leader C x) (heq : 22 * weight x = 7 * n) :
    (∃ k, n = 22 * k ∧ Equivalent C (GolaySum k)) ∧ Shadow C x :=
  leader_equality h red least heq

/-- Theorem B equality (full characterization): a coset leader `x` of a reduced self-dual code
`C` attains `22 * weight x = 7 * n` iff `C` is equivalent to `GolaySum k` (with `n = 22 * k`)
and `Shadow C x`. -/
theorem covering_eq_iff (h : SelfDual C) (red : ∀ c, C c → weight c ≠ 2)
    {x : Word n} (least : Leader C x) :
    22 * weight x = 7 * n ↔ (∃ k, n = 22 * k ∧ Equivalent C (GolaySum k)) ∧ Shadow C x := by
  constructor
  · exact covering_eq h red least
  · rintro ⟨⟨k, hn, heqC⟩, hx⟩
    have hle := coset_bound h least
    rw [all_retained red] at hle
    have hlong := (equivalent_golaySum_properties heqC).2.2.2.1 x hx
    omega

/-- Uniqueness of the farthest coset in Theorem B: any two coset leaders of a reduced self-dual
code attaining `22 * weight = 7 * n` lie in the same coset (the shadow `S(C)`). -/
theorem covering_unique_farthest (h : SelfDual C) (red : ∀ c, C c → weight c ≠ 2)
    {x y : Word n} (lx : Leader C x) (ly : Leader C y)
    (hx : 22 * weight x = 7 * n) (hy : 22 * weight y = 7 * n) :
    C (x ⊞ y) :=
  shadow_coset_unique h (covering_eq h red lx hx).2 (covering_eq h red ly hy).2

/-- Theorem B in terms of the covering radius itself. -/
theorem SelfDual.coveringRadius_bound (h : SelfDual C)
    (red : ∀ c, C c → weight c ≠ 2) : 22 * coveringRadius C ≤ 7 * n := by
  simpa [h.perp_eq, h.defect_zero] using h.selfOrthogonal.coveringRadius_bound red

theorem SelfDual.coveringRadius_eq_iff (h : SelfDual C)
    (red : ∀ c, C c → weight c ≠ 2) :
    22 * coveringRadius C = 7 * n ↔ ∃ k, Equivalent C (GolaySum k) := by
  simpa [h.perp_eq] using h.selfOrthogonal.coveringRadius_golay_iff red

/-- On an extremal reduced code, an arbitrary translate is farthest
exactly when its representative lies in the shadow. -/
theorem SelfDual.farthest_iff_shadow (h : SelfDual C)
    (red : ∀ c, C c → weight c ≠ 2) (heq : 22 * coveringRadius C = 7 * n) (x : Word n) :
    (∀ c, C c → coveringRadius C ≤ weight (x ⊞ c)) ↔ Shadow C x := by
  obtain ⟨c, hc, hle⟩ := (coveringRadius_spec h.linear).1 x
  constructor
  · intro hx
    have least : Leader C (x ⊞ c) := by
      intro v hv
      rw [plus_assoc]
      exact Nat.le_trans hle (hx _ (h.linear.add_mem hc hv))
    have hwt := Nat.le_antisymm hle (hx _ hc)
    have hsh := (covering_eq h red least (by rw [hwt, heq])).2
    simpa [plus_assoc] using Shadow.add h hsh hc
  · intro hx v hv
    obtain ⟨k, e⟩ := (h.coveringRadius_eq_iff red).mp heq
    have := (equivalent_golaySum_properties e).2.2.2.1 _ (Shadow.add h hx hv)
    have := equivalent_length e
    omega

end
end FJ.BinaryShadows
