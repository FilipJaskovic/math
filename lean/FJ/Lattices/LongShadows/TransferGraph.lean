import FJ.Lattices.LongShadows.TransferTensor

/-!
# Gluing along the graph

The inverse image of the graph is self-dual. This is proved directly by
testing pairings, without computing the order of the discriminant group.
Surjectivity of the second projection is what allows testing against an
arbitrary dual vector in that half.
-/

namespace FJ.Lattices.LongShadows.Transfer

open Rows

variable {n k m s D : Nat} {L : IntLattice n} {f : Rows k n → Rows k n}

/-- The subgroup in the dual of the orthogonal sum. -/
def Graph (L : IntLattice n) (f : Rows k n → Rows k n) (p : Rows (k+k) n) : Prop :=
  Dual L (left p) ∧ Dual L (right p) ∧ Base (sub (right p) (f (left p)))

theorem graph_join {x y : Rows k n} :
    Graph L f (join x y) ↔ Dual L x ∧ Dual L y ∧ Base (sub y (f x)) := by
  simp only [Graph, left_join, right_join]

theorem graph_word (hf : Mixer L (-1) f) {x : Rows k n} (hx : Dual L x) :
    Graph L f (join x (f x)) := by
  refine graph_join.mpr ⟨hx, hf.dual hx, ?_⟩
  have eq : sub (f x) (f x) = zero k n := by
    funext i j; simp only [sub, subRat, zero, zeroRat, Rat.sub_self]
  rw [eq]
  exact Base.zero_mem

theorem graph_base (hf : Mixer L (-1) f) {p : Rows (k+k) n} (hp : Base p) :
    Graph L f p := by
  obtain ⟨x, y, rfl⟩ := split_join p
  obtain ⟨hx, hy⟩ := base_join.mp hp
  exact graph_join.mpr ⟨hx.dual L, hy.dual L, hy.sub (hf.base hx)⟩

theorem graph_dual {p : Rows (k+k) n} (hp : Graph L f p) : Dual L p := by
  obtain ⟨x, y, rfl⟩ := split_join p
  obtain ⟨hx, hy, _⟩ := graph_join.mp hp
  exact dual_join.mpr ⟨hx, hy⟩

theorem graph_integral (hf : Mixer L (-1) f) {p q : Rows (k+k) n}
    (hp : Graph L f p) (hq : Graph L f q) : Integral (dot L p q) := by
  obtain ⟨x, y, rfl⟩ := split_join p
  obtain ⟨u, v, rfl⟩ := split_join q
  obtain ⟨hx, hy, hxy⟩ := graph_join.mp hp
  obtain ⟨hu, _, huv⟩ := graph_join.mp hq
  have h₁ := hf.pair hx hu
  have h₂ := dot_base hy huv
  have h₃ := dot_base (hf.dual hu) hxy
  rw [Rat.intCast_neg, Rat.intCast_one] at h₁
  rw [dot_sub_right] at h₂
  rw [dot_comm, dot_sub] at h₃
  have eq : dot L (f x) (f u) - -1 * dot L x u +
      (dot L y v - dot L y (f u)) + (dot L y (f u) - dot L (f x) (f u)) =
      dot L x u + dot L y v := by grind
  rw [dot_join, ← eq]
  exact (h₁.add h₂).add h₃

theorem graph_selfdual (hf : Mixer L (-1) f) (p : Rows (k+k) n) :
    (∀ q, Graph L f q → Integral (dot L p q)) ↔ Graph L f p := by
  refine ⟨?_, fun hp _ hq => graph_integral hf hp hq⟩
  obtain ⟨x, y, rfl⟩ := split_join p
  intro ht
  have hd := dual_of_test (fun q hq => ht q (graph_base hf hq))
  obtain ⟨hx, hy⟩ := dual_join.mp hd
  refine graph_join.mpr ⟨hx, hy, base_of_test (L := L) ?_⟩
  intro z hz
  obtain ⟨u, hu, huz⟩ := hf.onto z hz
  have hg : Graph L f (join u z) := graph_join.mpr ⟨hu, hz, huz⟩
  have h₁ := ht _ hg
  have h₂ := graph_integral hf (graph_word hf hx) hg
  rw [dot_join] at h₁ h₂
  have eq : dot L (sub y (f x)) z =
      (dot L x u + dot L y z) - (dot L x u + dot L (f x) z) := by
    rw [dot_sub]; grind
  rw [eq]
  exact h₁.sub h₂

/-- The support product is unchanged on passing to another lift of the graph word. -/
theorem graph_product (hf : Mixer L (-1) f) (hs : Spreads L s f)
    {x y : Rows k n} (h : Graph L f (join x y)) (hne : ¬Base (join x y)) :
    s ≤ wt x * wt y := by
  obtain ⟨hx, _, hxy⟩ := graph_join.mp h
  have hwt := wt_eq_of_sub_base hxy
  have hpos : 0 < wt x := by
    apply Nat.pos_of_ne_zero
    intro hz
    have hy : wt y = 0 := hwt.trans (wt_zero.mpr (hf.base (wt_zero.mp hz)))
    exact hne (base_join.mpr ⟨wt_zero.mp hz, wt_zero.mp hy⟩)
  rw [hwt]
  exact hs x hx hpos

theorem graph_short (hm : Exponent L m) (hf : Mixer L (-1) f)
    (hs : Spreads L (m*D*(m*D)+1) f)
    {p : Rows (k+k) n} (hp : Graph L f p) (hD : dot L p p ≤ D) : Base p := by
  have hw : wt p ≤ m*D := by
    apply Rat.natCast_le_natCast.mp
    rw [Rat.natCast_mul]
    exact Rat.le_trans (wt_cost hm (graph_dual hp))
      (Rat.mul_le_mul_of_nonneg_left hD (Rat.le_of_lt (rat_natCast_pos hm.pos)))
  obtain ⟨x, y, rfl⟩ := split_join p
  rw [wt_join] at hw
  apply Classical.byContradiction
  intro hne
  have hprod := graph_product hf hs hp hne
  have hbound : wt x * wt y ≤ m*D*(m*D) := Nat.mul_le_mul (by omega) (by omega)
  omega

/-- A self-dual extension in row coordinates. The projection property will
detect unimodularity of L if the extension has no new vectors at all. -/
structure Glue (L : IntLattice n) (D : Nat) (S : Rows k n → Prop) : Prop where
  base : ∀ {p}, Base p → S p
  selfdual : ∀ p, (∀ q, S q → Integral (dot L p q)) ↔ S p
  short : ∀ {p}, S p → dot L p p ≤ D → Base p
  project : ∀ {v}, L.DualMem v → ∃ p, S p ∧ ∃ i, p i = v

variable {S : Rows k n → Prop}

theorem Glue.dual (h : Glue L D S) {p : Rows k n} (hp : S p) : Dual L p :=
  dual_of_test fun _ hq => (h.selfdual p).mpr hp _ (h.base hq)

theorem Glue.integral (h : Glue L D S) {p q : Rows k n} (hp : S p) (hq : S q) :
    Integral (dot L p q) :=
  (h.selfdual p).mpr hp q hq

theorem Glue.add (h : Glue L D S) {p q : Rows k n} (hp : S p) (hq : S q) :
    S (add p q) := by
  apply (h.selfdual _).mp
  intro r hr
  rw [dot_add]
  exact (h.integral hp hr).add (h.integral hq hr)

theorem Glue.neg (h : Glue L D S) {p : Rows k n} (hp : S p) : S (neg p) := by
  apply (h.selfdual _).mp
  intro r hr
  have eq : dot L (Rows.neg p) r = -dot L p r := by
    simp only [dot, Rows.neg, L.bilin.dot_neg_left, sumFinRat_neg]
  rw [eq]
  exact (h.integral hp hr).neg

theorem Glue.unimodular_of_base (h : Glue L D S) (he : ∀ p, S p → Base p) :
    L.IsUnimodular := by
  intro v hv
  obtain ⟨p, hp, i, rfl⟩ := h.project hv
  exact (he _ hp i).to_int

theorem exists_glue (L : IntLattice n) (D : Nat) :
    ∃ k : Nat, 0 < k ∧ ∃ S : Rows k n → Prop, Glue L D S := by
  obtain ⟨m, hm⟩ := exists_exponent L
  obtain ⟨k, hk, f, hf, hs⟩ := exists_mixer hm (m*D)
  refine ⟨k+k, by omega, Graph L f, graph_base hf, graph_selfdual hf, graph_short hm hf hs, ?_⟩
  intro v hv
  let x : Rows k n := fun _ => v
  have hx : Dual L x := fun _ => hv
  refine ⟨join x (f x), graph_word hf hx, Fin.castAdd k ⟨0, hk⟩, ?_⟩
  exact congrFun (left_join x (f x)) ⟨0, hk⟩

end FJ.Lattices.LongShadows.Transfer
