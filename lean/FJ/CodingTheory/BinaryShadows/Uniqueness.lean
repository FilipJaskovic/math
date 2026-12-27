import FJ.CodingTheory.BinaryShadows.Golay

/-!
Uniqueness of the shorter binary Golay code up to coordinate permutations
(Section 4.4): every linear weight-modulo-four isomorphism
`φ : Hamming15 / Simplex4 → Word 7` yields a graph equivalent to `Golay22`.
-/
namespace FJ.BinaryShadows

open Classical
noncomputable section

/-! ### Weight-modulo-four isometries of `Word 7` -/

/-- A linear map `Word 7 → Word 7` preserving weight modulo 4. -/
def Isometry7 (f : Word 7 → Word 7) : Prop :=
  (∀ x y, f (x ⊞ y) = f x ⊞ f y) ∧ (∀ x, weight (f x) % 4 = weight x % 4)

theorem Isometry7.map_zero {f : Word 7 → Word 7} (hf : Isometry7 f) :
    f (zero 7) = zero 7 := by
  have := hf.1 (zero 7) (zero 7)
  simp only [plus_self] at this
  exact this

theorem Isometry7.dot_eq {f : Word 7 → Word 7} (hf : Isometry7 f) (x y : Word 7) :
    dot (f x) (f y) = dot x y := by
  have h1 := weight_add_mod4 (f x) (f y)
  have h2 := weight_add_mod4 x y
  have hxy : weight (f x ⊞ f y) % 4 = weight (x ⊞ y) % 4 := by
    rw [← hf.1 x y]; exact hf.2 (x ⊞ y)
  have hx := hf.2 x
  have hy := hf.2 y
  cases hd1 : dot (f x) (f y) <;> cases hd2 : dot x y
  · rfl
  · rw [hd1] at h1; rw [hd2] at h2; simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2; omega
  · rw [hd1] at h1; rw [hd2] at h2; simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2; omega
  · rfl

theorem Isometry7.inj {f : Word 7 → Word 7} (hf : Isometry7 f) {x y : Word 7}
    (h : f x = f y) : x = y := by
  have h0 : f (x ⊞ y) = zero 7 := by rw [hf.1, h, plus_self]
  have hxy : x ⊞ y = zero 7 := by
    funext j
    have hd := hf.dot_eq (x ⊞ y) (unit j)
    rw [h0, dot_zero_left, dot_comm, dot_unit] at hd
    exact hd.symm
  have := congrArg (· ⊞ y) hxy
  rwa [plus_assoc, plus_self, plus_zero, zero_plus] at this

theorem Isometry7.comp {f g : Word 7 → Word 7} (hf : Isometry7 f) (hg : Isometry7 g) :
    Isometry7 (fun x => f (g x)) :=
  ⟨fun x y => by simp only; rw [hg.1, hf.1], fun x => by simp only; rw [hf.2 (g x), hg.2 x]⟩

/-- Even-weight subspace of `Word 7`. -/
def Even7 : Code 7 := fun x => weight x % 2 = 0

theorem linear_even7 : Linear Even7 where
  zero_mem := by simp [Even7]
  add_mem hx hy := by unfold Even7 at *; rw [weight_add_mod2]; omega

theorem dim_even7 : dim Even7 = 6 := by
  have hsub : ∀ x, Even7 x ↔ perp (fun z : Word 7 => z = zero 7 ∨ z = one 7) x := by
    intro x
    constructor
    · intro hx z hz
      rcases hz with rfl | rfl
      · exact dot_zero_right x
      · unfold dot
        rw [size_eq (q := fun i => x i = true) (fun i => by simp [one])]
        exact decide_eq_false (by unfold Even7 weight at hx; omega)
    · intro hp
      have h1 := hp (one 7) (Or.inr rfl)
      unfold dot at h1
      rw [size_eq (q := fun i => x i = true) (fun i => by simp [one])] at h1
      have hne := of_decide_eq_false h1
      unfold Even7 weight; omega
  have h1L : Linear (fun z : Word 7 => z = zero 7 ∨ z = one 7) := by
    refine ⟨Or.inl rfl, ?_⟩
    rintro x y (rfl | rfl) (rfl | rfl) <;> simp
  have h1dim : dim (fun z : Word 7 => z = zero 7 ∨ z = one 7) = 1 := by
    apply dim_unique h1L
    rw [card_split (P := fun z => z = zero 7) (Q := fun z => z = one 7) (fun _ => Iff.rfl)
      (by rintro _ rfl h; have := congrFun h 0; simp [zero, one] at this),
      card_single, card_single]
  have hd := dim_add_dim_perp h1L
  rw [h1dim] at hd
  have heq : dim Even7 = dim (perp (fun z : Word 7 => z = zero 7 ∨ z = one 7)) :=
    dim_unique linear_even7 (by rw [card_eq hsub, card_eq_pow_dim (Linear.perp _)])
  omega

theorem Isometry7.fixes_one {f : Word 7 → Word 7} (hf : Isometry7 f) :
    f (one 7) = one 7 := by
  -- `f` maps `Even7` bijectively onto `Even7`, and `f (one 7)` is nonzero and orthogonal to `Even7`.
  have hf_even : ∀ y, Even7 y → Even7 (f y) := by
    intro y hy; unfold Even7 at *; have := hf.2 y; omega
  have hf_even_surj : ∀ z, Even7 z → ∃ y, Even7 y ∧ f y = z := by
    let Im : Code 7 := fun z => ∃ y, Even7 y ∧ f y = z
    have hsub : ∀ z, Im z → Even7 z := by rintro z ⟨y, hy, rfl⟩; exact hf_even y hy
    have hcard : card Im = card Even7 := by
      apply Nat.le_antisymm (card_mono hsub)
      exact card_inject f (fun y hy => ⟨y, hy, rfl⟩) (fun _ _ _ _ h => hf.inj h)
    exact subset_eq_of_card_eq hsub hcard
  have horth : ∀ z, Even7 z → dot (f (one 7)) z = false := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := hf_even_surj z hz
    rw [hf.dot_eq]
    unfold dot
    rw [size_eq (q := fun i => y i = true) (fun i => by simp [one])]
    exact decide_eq_false (by unfold Even7 weight at hy; omega)
  -- Any vector orthogonal to Even7 is either `zero 7` or `one 7`
  have hconst : ∀ i j : Fin 7, f (one 7) i = f (one 7) j := by
    intro i j
    by_cases hij : i = j
    · rw [hij]
    · have hev : Even7 (unit i ⊞ unit j) := by
        unfold Even7
        have hw := weight_add_linear (unit i) (unit j)
        rw [weight_unit, weight_unit] at hw
        omega
      have hd := horth _ hev
      rw [dot_add_right, dot_comm, dot_unit, dot_comm, dot_unit] at hd
      cases h1 : f (one 7) i <;> cases h2 : f (one 7) j <;> simp [h1, h2] at hd ⊢
  have hne0 : f (one 7) ≠ zero 7 := by
    intro h0
    have := hf.inj (h0.trans hf.map_zero.symm)
    have := congrFun this 0; simp [one, zero] at this
  obtain ⟨i0, hi0⟩ := exists_true_of_ne_zero hne0
  funext j
  rw [hconst j i0, hi0]; rfl

/-- Ordered 6-tuple of images of the hyperbolic basis `(a1, b1, a2, b2, a3, b3)`. -/
abbrev HypTuple := Word 7 × Word 7 × Word 7 × Word 7 × Word 7 × Word 7

def hypTuple (f : Word 7 → Word 7) : HypTuple :=
  (f a1, f b1, f a2, f b2, f a3, f b3)

theorem Isometry7.ext_of_hypTuple {f g : Word 7 → Word 7} (hf : Isometry7 f) (hg : Isometry7 g)
    (heq : hypTuple f = hypTuple g) : ∀ y : Word 7, f y = g y := by
  have hbasis : ∀ k : Fin 7, f (targetBasis k) = g (targetBasis k) := by
    intro k
    have h0 : f a1 = g a1 := congrArg (fun t => t.1) heq
    have h1 : f b1 = g b1 := congrArg (fun t => t.2.1) heq
    have h2 : f a2 = g a2 := congrArg (fun t => t.2.2.1) heq
    have h3 : f b2 = g b2 := congrArg (fun t => t.2.2.2.1) heq
    have h4 : f a3 = g a3 := congrArg (fun t => t.2.2.2.2.1) heq
    have h5 : f b3 = g b3 := congrArg (fun t => t.2.2.2.2.2) heq
    have h6 : f (one 7) = g (one 7) := by rw [hf.fixes_one, hg.fixes_one]
    rcases k with ⟨kv, hkv⟩
    match kv with
    | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
    | 4 => exact h4 | 5 => exact h5 | 6 => exact h6
  intro y
  rw [← targetBasis_repr y]
  have go : ∀ l : List (Fin 7),
      f (l.foldr (fun k acc => if dotB y (targetBasis (hypPartner k)) then targetBasis k ⊞ acc else acc) (zero 7)) =
      g (l.foldr (fun k acc => if dotB y (targetBasis (hypPartner k)) then targetBasis k ⊞ acc else acc) (zero 7)) := by
    intro l
    induction l with
    | nil => simp only [List.foldr_nil]; rw [hf.map_zero, hg.map_zero]
    | cons a l ih =>
      simp only [List.foldr_cons]
      split
      · rw [hf.1, hg.1, hbasis a, ih]
      · exact ih
  exact go (List.finRange 7)

/-! ### Counting ordered hyperbolic bases of `Even7` (`35 * 16 * 9 * 4 * 2 * 1 = 40320`) -/

def Singular7 (x : Word 7) : Prop := Even7 x ∧ weight x % 4 = 0

theorem singular7_add {x y : Word 7} (hx : Even7 x) (hy : Even7 y) :
    Singular7 (x ⊞ y) ↔ (Singular7 x ↔ (Singular7 y ↔ dot x y = false)) := by
  have hmod := weight_add_mod4 x y
  have hev : Even7 (x ⊞ y) := linear_even7.add_mem hx hy
  unfold Singular7 Even7 at *
  cases hd : dot x y <;> simp [hd] at hmod ⊢ <;> omega

/-- Nondegenerate subspace of `Even7`: `S ⊆ Even7` and `S ∩ perp S = {0}`. -/
def NondegEven (S : Code 7) : Prop :=
  Linear S ∧ (∀ x, S x → Even7 x) ∧ (∀ x, S x → (∀ y, S y → dot x y = false) → x = zero 7)

/-- One hyperbolic reduction step on a nondegenerate even subspace `S` of dimension `2m`. -/
private theorem hyp_step_counts {S : Code 7} (hS : NondegEven S) {u : Word 7}
    (huS : S u) (hu0 : u ≠ zero 7) (huSing : Singular7 u) :
    card (fun v => S v ∧ Singular7 v ∧ dot u v = true) = card S / 4 ∧
    ∀ v, S v → Singular7 v → dot u v = true →
      let S' : Code 7 := fun w => S w ∧ dot u w = false ∧ dot v w = false
      NondegEven S' ∧ card S' = card S / 4 ∧
      card (fun x => S x ∧ Singular7 x) =
        2 * card (fun w => S' w ∧ Singular7 w) + card S' := by
  obtain ⟨hSlin, hSeven, hSnd⟩ := hS
  -- There exists `v0 ∈ S` with `dot u v0 = true` by nondegeneracy.
  have hex_v0 : ∃ v0, S v0 ∧ dot u v0 = true := by
    apply Classical.byContradiction
    intro hno
    exact hu0 (hSnd u huS fun y hy => Bool.eq_false_iff.mpr fun hd => hno ⟨y, hy, hd⟩)
  obtain ⟨v0, hv0S, hv0dot⟩ := hex_v0
  -- Partition `S` into `S_0 = {x ∈ S | dot u x = false}` and `S_1 = {x ∈ S | dot u x = true}` (equal size `card S / 2`).
  have hS_split : card S = card (fun x => S x ∧ dot u x = false) + card (fun x => S x ∧ dot u x = true) := by
    apply card_split
    · intro x; cases dot u x <;> simp
    · intro x ha hb; rw [ha.2] at hb; exact Bool.noConfusion hb.2
  have hS_half : card (fun x => S x ∧ dot u x = false) = card (fun x => S x ∧ dot u x = true) := by
    apply card_biject (fun x => x ⊞ v0) (fun x => x ⊞ v0)
    · rintro x ⟨hxS, hxd⟩; exact ⟨hSlin.add_mem hxS hv0S, by rw [dot_add_right, hxd, hv0dot]; rfl⟩
    · rintro x ⟨hxS, hxd⟩; exact ⟨hSlin.add_mem hxS hv0S, by rw [dot_add_right, hxd, hv0dot]; rfl⟩
    · intro x _; simp [plus_assoc]
    · intro x _; simp [plus_assoc]
  -- On `S_1`, shifting by `u` flips `Singular7`.
  have hS1_split : card (fun x => S x ∧ dot u x = true) =
      card (fun x => S x ∧ Singular7 x ∧ dot u x = true) +
      card (fun x => S x ∧ ¬Singular7 x ∧ dot u x = true) := by
    apply card_split
    · intro x; by_cases h : Singular7 x <;> simp [h]
    · intro x ha hb; exact hb.2.1 ha.2.1
  have hS1_half : card (fun x => S x ∧ Singular7 x ∧ dot u x = true) =
      card (fun x => S x ∧ ¬Singular7 x ∧ dot u x = true) := by
    have hduu : dot u u = false := by
      have := hSeven u huS; unfold Even7 at this; unfold dot
      rw [size_eq (q := fun i => u i = true) (fun i => by simp)]
      exact decide_eq_false (by unfold weight at this; omega)
    apply card_biject (fun x => x ⊞ u) (fun x => x ⊞ u)
    · rintro x ⟨hxS, hxSing, hxd⟩
      refine ⟨hSlin.add_mem hxS huS, ?_, by rw [dot_add_right, hxd, hduu]; rfl⟩
      rw [singular7_add (hSeven x hxS) (hSeven u huS)]
      intro h
      have := (h.mp hxSing).mp huSing
      rw [dot_comm, hxd] at this; exact Bool.noConfusion this
    · rintro x ⟨hxS, hxNSing, hxd⟩
      refine ⟨hSlin.add_mem hxS huS, ?_, by rw [dot_add_right, hxd, hduu]; rfl⟩
      rw [singular7_add (hSeven x hxS) (hSeven u huS)]
      rw [dot_comm, hxd]
      constructor
      · intro hx; exact (hxNSing hx).elim
      · intro h; exfalso; exact Bool.noConfusion (h.mp huSing)
    · intro x _; simp [plus_assoc]
    · intro x _; simp [plus_assoc]
  have hcount_v : card (fun v => S v ∧ Singular7 v ∧ dot u v = true) = card S / 4 := by omega
  refine ⟨hcount_v, fun v hvS hvSing huv => ?_⟩
  let S' : Code 7 := fun w => S w ∧ dot u w = false ∧ dot v w = false
  have hS'lin : Linear S' :=
    ⟨⟨hSlin.zero_mem, dot_zero_right u, dot_zero_right v⟩, fun hx hy =>
      ⟨hSlin.add_mem hx.1 hy.1,
       by rw [dot_add_right, hx.2.1, hy.2.1]; rfl,
       by rw [dot_add_right, hx.2.2, hy.2.2]; rfl⟩⟩
  have hduu : dot u u = false := by
    have := hSeven u huS; unfold Even7 at this; unfold dot
    rw [size_eq (q := fun i => u i = true) (fun i => by simp)]
    exact decide_eq_false (by unfold weight at this; omega)
  have hdvv : dot v v = false := by
    have := hSeven v hvS; unfold Even7 at this; unfold dot
    rw [size_eq (q := fun i => v i = true) (fun i => by simp)]
    exact decide_eq_false (by unfold weight at this; omega)
  -- Every `x ∈ S` decomposes uniquely as `w ⊞ (if dot v x then u else 0) ⊞ (if dot u x then v else 0)` with `w ∈ S'`.
  let proj : Word 7 → Word 7 := fun x =>
    x ⊞ (if dot v x then u else zero 7) ⊞ (if dot u x then v else zero 7)
  have hproj_mem : ∀ x, S x → S' (proj x) := by
    intro x hxS
    refine ⟨hSlin.add_mem (hSlin.add_mem hxS (by split; exact huS; exact hSlin.zero_mem))
        (by split; exact hvS; exact hSlin.zero_mem), ?_, ?_⟩
    · dsimp only [proj]; rw [dot_add_right, dot_add_right]
      cases h1 : dot u x <;> cases h2 : dot v x <;>
        simp [hduu, huv]
    · dsimp only [proj]; rw [dot_add_right, dot_add_right]
      cases h1 : dot u x <;> cases h2 : dot v x <;>
        simp [hdvv, dot_comm v u, huv]
  have hS'nd : NondegEven S' := by
    refine ⟨hS'lin, fun w hw => hSeven w hw.1, fun w hw horth => ?_⟩
    apply hSnd w hw.1
    intro x hxS
    have hpx := horth (proj x) (hproj_mem x hxS)
    dsimp only [proj] at hpx
    rw [dot_add_right, dot_add_right] at hpx
    have hwu : dot w u = false := by rw [dot_comm]; exact hw.2.1
    have hwv : dot w v = false := by rw [dot_comm]; exact hw.2.2
    cases h1 : dot v x <;> cases h2 : dot u x <;> simp [h1, h2, hwu, hwv] at hpx <;> exact hpx
  -- Partition `S` into 4 cosets of `S'`: `S'`, `S' ⊞ u`, `S' ⊞ v`, `S' ⊞ (u ⊞ v)`
  have hcoset : ∀ (b1 b2 : Bool),
      card (fun x => S x ∧ dot u x = b1 ∧ dot v x = b2) = card S' := by
    intro b1 b2
    let shift : Word 7 := (if b2 then u else zero 7) ⊞ (if b1 then v else zero 7)
    have hshS : S shift := hSlin.add_mem (by split; exact huS; exact hSlin.zero_mem)
      (by split; exact hvS; exact hSlin.zero_mem)
    apply card_biject (fun x => x ⊞ shift) (fun x => x ⊞ shift)
    · rintro x ⟨hxS, h1, h2⟩
      refine ⟨hSlin.add_mem hxS hshS, ?_, ?_⟩
      · dsimp only [shift]; rw [dot_add_right, dot_add_right, h1]
        cases b1 <;> cases b2 <;> simp [hduu, huv]
      · dsimp only [shift]; rw [dot_add_right, dot_add_right, h2]
        cases b1 <;> cases b2 <;> simp [hdvv, dot_comm v u, huv]
    · rintro w ⟨hwS, h1, h2⟩
      refine ⟨hSlin.add_mem hwS hshS, ?_, ?_⟩
      · dsimp only [shift]; rw [dot_add_right, dot_add_right, h1]
        cases b1 <;> cases b2 <;> simp [hduu, huv]
      · dsimp only [shift]; rw [dot_add_right, dot_add_right, h2]
        cases b1 <;> cases b2 <;> simp [hdvv, dot_comm v u, huv]
    · intro x _; simp [plus_assoc]
    · intro x _; simp [plus_assoc]
  have hcardS' : card S' = card S / 4 := by
    have hsp1 : card S = card (fun x => S x ∧ dot u x = false) + card (fun x => S x ∧ dot u x = true) := hS_split
    have hsp0 : card (fun x => S x ∧ dot u x = false) =
        card (fun x => S x ∧ dot u x = false ∧ dot v x = false) +
        card (fun x => S x ∧ dot u x = false ∧ dot v x = true) := by
      apply card_split
      · intro x; cases dot v x <;> simp
      · intro x ha hb; rw [ha.2.2] at hb; exact Bool.noConfusion hb.2.2
    have hsp2 : card (fun x => S x ∧ dot u x = true) =
        card (fun x => S x ∧ dot u x = true ∧ dot v x = false) +
        card (fun x => S x ∧ dot u x = true ∧ dot v x = true) := by
      apply card_split
      · intro x; cases dot v x <;> simp
      · intro x ha hb; rw [ha.2.2] at hb; exact Bool.noConfusion hb.2.2
    rw [hcoset false false, hcoset false true] at hsp0
    rw [hcoset true false, hcoset true true] at hsp2
    omega
  -- Count singular vectors in each of the 4 cosets.
  have hsing_00 : card (fun x => S x ∧ Singular7 x ∧ dot u x = false ∧ dot v x = false) =
      card (fun w => S' w ∧ Singular7 w) :=
    card_eq fun x => ⟨fun ⟨a, b, c, d⟩ => ⟨⟨a, c, d⟩, b⟩, fun ⟨⟨a, c, d⟩, b⟩ => ⟨a, b, c, d⟩⟩
  have hsing_01 : card (fun x => S x ∧ Singular7 x ∧ dot u x = false ∧ dot v x = true) =
      card (fun w => S' w ∧ Singular7 w) := by
    apply card_biject (fun x => x ⊞ u) (fun x => x ⊞ u)
    · rintro x ⟨hxS, hxSing, h1, h2⟩
      refine ⟨⟨hSlin.add_mem hxS huS, by rw [dot_add_right, h1, hduu]; rfl,
        by rw [dot_add_right, h2, dot_comm v u, huv]; rfl⟩, ?_⟩
      rw [singular7_add (hSeven x hxS) (hSeven u huS), dot_comm, h1]
      exact ⟨fun _ => ⟨fun _ => rfl, fun _ => huSing⟩, fun _ => hxSing⟩
    · rintro w ⟨⟨hwS, h1, h2⟩, hwSing⟩
      refine ⟨hSlin.add_mem hwS huS, ?_,
        by rw [dot_add_right, h1, hduu]; rfl,
        by rw [dot_add_right, h2, dot_comm v u, huv]; rfl⟩
      rw [singular7_add (hSeven w hwS) (hSeven u huS), dot_comm, h1]
      exact ⟨fun _ => ⟨fun _ => rfl, fun _ => huSing⟩, fun _ => hwSing⟩
    · intro x _; simp [plus_assoc]
    · intro x _; simp [plus_assoc]
  have hsing_10 : card (fun x => S x ∧ Singular7 x ∧ dot u x = true ∧ dot v x = false) =
      card (fun w => S' w ∧ Singular7 w) := by
    apply card_biject (fun x => x ⊞ v) (fun x => x ⊞ v)
    · rintro x ⟨hxS, hxSing, h1, h2⟩
      refine ⟨⟨hSlin.add_mem hxS hvS, by rw [dot_add_right, h1, huv]; rfl,
        by rw [dot_add_right, h2, hdvv]; rfl⟩, ?_⟩
      rw [singular7_add (hSeven x hxS) (hSeven v hvS), dot_comm, h2]
      exact ⟨fun _ => ⟨fun _ => rfl, fun _ => hvSing⟩, fun _ => hxSing⟩
    · rintro w ⟨⟨hwS, h1, h2⟩, hwSing⟩
      refine ⟨hSlin.add_mem hwS hvS, ?_,
        by rw [dot_add_right, h1, huv]; rfl,
        by rw [dot_add_right, h2, hdvv]; rfl⟩
      rw [singular7_add (hSeven w hwS) (hSeven v hvS), dot_comm, h2]
      exact ⟨fun _ => ⟨fun _ => rfl, fun _ => hvSing⟩, fun _ => hwSing⟩
    · intro x _; simp [plus_assoc]
    · intro x _; simp [plus_assoc]
  have hsing_11 : card (fun x => S x ∧ Singular7 x ∧ dot u x = true ∧ dot v x = true) =
      card (fun w => S' w ∧ ¬Singular7 w) := by
    have huvNS : ¬Singular7 (u ⊞ v) := by
      rw [singular7_add (hSeven u huS) (hSeven v hvS)]
      intro h; have := (h.mp huSing).mp hvSing; rw [huv] at this; exact Bool.noConfusion this
    apply card_biject (fun x => x ⊞ (u ⊞ v)) (fun x => x ⊞ (u ⊞ v))
    · rintro x ⟨hxS, hxSing, h1, h2⟩
      refine ⟨⟨hSlin.add_mem hxS (hSlin.add_mem huS hvS),
        by rw [dot_add_right, dot_add_right, h1, hduu, huv]; rfl,
        by rw [dot_add_right, dot_add_right, h2, dot_comm v u, huv, hdvv]; rfl⟩, ?_⟩
      rw [singular7_add (hSeven x hxS) (linear_even7.add_mem (hSeven u huS) (hSeven v hvS))]
      have hdot : dot x (u ⊞ v) = false := by rw [dot_add_right, dot_comm x u, h1, dot_comm x v, h2]; rfl
      rw [hdot]
      intro h; exact huvNS ((h.mp hxSing).mpr rfl)
    · rintro w ⟨⟨hwS, h1, h2⟩, hwNS⟩
      refine ⟨hSlin.add_mem hwS (hSlin.add_mem huS hvS), ?_,
        by rw [dot_add_right, dot_add_right, h1, hduu, huv]; rfl,
        by rw [dot_add_right, dot_add_right, h2, dot_comm v u, huv, hdvv]; rfl⟩
      rw [singular7_add (hSeven w hwS) (linear_even7.add_mem (hSeven u huS) (hSeven v hvS))]
      have hdot : dot w (u ⊞ v) = false := by rw [dot_add_right, dot_comm w u, h1, dot_comm w v, h2]; rfl
      rw [hdot]
      exact ⟨fun hw => (hwNS hw).elim, fun h => (huvNS (h.mpr rfl)).elim⟩
    · intro x _; simp [plus_assoc]
    · intro x _; simp [plus_assoc]
  have hS'_sing_split : card S' = card (fun w => S' w ∧ Singular7 w) + card (fun w => S' w ∧ ¬Singular7 w) := by
    apply card_split
    · intro w; by_cases h : Singular7 w <;> simp [h]
    · intro w ha hb; exact hb.2 ha.2
  have htotal : card (fun x => S x ∧ Singular7 x) =
      card (fun x => S x ∧ Singular7 x ∧ dot u x = false ∧ dot v x = false) +
      card (fun x => S x ∧ Singular7 x ∧ dot u x = false ∧ dot v x = true) +
      card (fun x => S x ∧ Singular7 x ∧ dot u x = true ∧ dot v x = false) +
      card (fun x => S x ∧ Singular7 x ∧ dot u x = true ∧ dot v x = true) := by
    have h1 : card (fun x => S x ∧ Singular7 x) =
        card (fun x => S x ∧ Singular7 x ∧ dot u x = false) +
        card (fun x => S x ∧ Singular7 x ∧ dot u x = true) := by
      apply card_split
      · intro x; cases dot u x <;> simp
      · intro x ha hb; rw [ha.2.2] at hb; exact Bool.noConfusion hb.2.2
    have h2 : card (fun x => S x ∧ Singular7 x ∧ dot u x = false) =
        card (fun x => S x ∧ Singular7 x ∧ dot u x = false ∧ dot v x = false) +
        card (fun x => S x ∧ Singular7 x ∧ dot u x = false ∧ dot v x = true) := by
      apply card_split
      · intro x; cases dot v x <;> simp
      · intro x ha hb; rw [ha.2.2.2] at hb; exact Bool.noConfusion hb.2.2.2
    have h3 : card (fun x => S x ∧ Singular7 x ∧ dot u x = true) =
        card (fun x => S x ∧ Singular7 x ∧ dot u x = true ∧ dot v x = false) +
        card (fun x => S x ∧ Singular7 x ∧ dot u x = true ∧ dot v x = true) := by
      apply card_split
      · intro x; cases dot v x <;> simp
      · intro x ha hb; rw [ha.2.2.2] at hb; exact Bool.noConfusion hb.2.2.2
    omega
  refine ⟨hS'nd, hcardS', ?_⟩
  rw [htotal, hsing_00, hsing_01, hsing_10, hsing_11]
  dsimp only [S'] at hS'_sing_split ⊢
  omega

/-- Number of singular vectors in `Even7` (including zero) is `1 + C(7, 4) = 36`. -/
theorem card_singular7 : card (fun x : Word 7 => Even7 x ∧ Singular7 x) = 36 := by
  have hsplit : card (fun x : Word 7 => Even7 x ∧ Singular7 x) =
      card (fun x : Word 7 => x = zero 7) + card (fun x : Word 7 => weight x = 4) := by
    apply card_split
    · intro x
      have hle7 : weight x ≤ 7 := by
        unfold weight; exact Nat.le_trans (size_mono fun _ _ => trivial) (by rw [size_all]; exact Nat.le_refl _)
      unfold Singular7 Even7
      constructor
      · intro ⟨_, _, h4⟩
        by_cases hx0 : x = zero 7
        · exact Or.inl hx0
        · have hpos := weight_pos_iff.mpr hx0; right; omega
      · rintro (rfl | h4)
        · simp [weight_zero]
        · exact ⟨by omega, by omega, by omega⟩
    · rintro x rfl h4; rw [weight_zero] at h4; omega
  have hwt4 : card (fun x : Word 7 => weight x = 4) = 35 := by
    rw [← card_weight3_word7]
    apply card_biject (fun x => x ⊞ one 7) (fun x => x ⊞ one 7)
    · intro x hx
      have h := weight_add_linear x (one 7)
      have h7 : weight (one 7) = 7 := by simpa [weight, one] using (size_all (n := 7))
      rw [h7, size_eq (q := fun i => x i = true) (fun _ => by simp [one])] at h
      unfold weight at *; omega
    · intro x hx
      have h := weight_add_linear x (one 7)
      have h7 : weight (one 7) = 7 := by simpa [weight, one] using (size_all (n := 7))
      rw [h7, size_eq (q := fun i => x i = true) (fun _ => by simp [one])] at h
      unfold weight at *; omega
    · intro x _; simp [plus_assoc]
    · intro x _; simp [plus_assoc]
  rw [hsplit, card_single, hwt4]

theorem nondeg_even7 : NondegEven Even7 := by
  refine ⟨linear_even7, fun _ h => h, fun x hx horth => ?_⟩
  have hconst : ∀ i j : Fin 7, x i = x j := by
    intro i j
    by_cases hij : i = j
    · rw [hij]
    · have hev : Even7 (unit i ⊞ unit j) := by
        unfold Even7
        have hw := weight_add_linear (unit i) (unit j)
        rw [weight_unit, weight_unit] at hw; omega
      have hd := horth _ hev
      rw [dot_add_right, dot_comm, dot_unit, dot_comm, dot_unit] at hd
      cases h1 : x i <;> cases h2 : x j <;> simp [h1, h2] at hd ⊢
  cases h0 : x 0
  · funext j; rw [hconst j 0, h0]; rfl
  · exfalso
    have hone : x = one 7 := funext fun j => by rw [hconst j 0, h0]; rfl
    have h7 : weight x = 7 := by rw [hone]; simpa [weight, one] using (size_all (n := 7))
    unfold Even7 at hx; omega

/-- Predicate characterizing ordered hyperbolic bases of `Even7`. -/
def IsHypBasis (t : HypTuple) : Prop :=
  let (u1, v1, u2, v2, u3, v3) := t
  Singular7 u1 ∧ u1 ≠ zero 7 ∧
  Singular7 v1 ∧ dot u1 v1 = true ∧
  Singular7 u2 ∧ u2 ≠ zero 7 ∧ dot u1 u2 = false ∧ dot v1 u2 = false ∧
  Singular7 v2 ∧ dot u1 v2 = false ∧ dot v1 v2 = false ∧ dot u2 v2 = true ∧
  Singular7 u3 ∧ u3 ≠ zero 7 ∧ dot u1 u3 = false ∧ dot v1 u3 = false ∧ dot u2 u3 = false ∧ dot v2 u3 = false ∧
  Singular7 v3 ∧ dot u1 v3 = false ∧ dot v1 v3 = false ∧ dot u2 v3 = false ∧ dot v2 v3 = false ∧ dot u3 v3 = true

theorem Isometry7.hypTuple_isHypBasis {f : Word 7 → Word 7} (hf : Isometry7 f) :
    IsHypBasis (hypTuple f) := by
  have hwt : ∀ k : Fin 7, k.val < 6 → weight (targetBasis k) = 4 := by
    intro k hk; rw [weight_eq_wtB]; revert k hk; decide
  have hsing : ∀ k : Fin 7, k.val < 6 → Singular7 (f (targetBasis k)) := by
    intro k hk
    have hm := hf.2 (targetBasis k)
    have h4 := hwt k hk
    unfold Singular7 Even7; omega
  have hnz : ∀ k : Fin 7, k.val < 6 → f (targetBasis k) ≠ zero 7 := by
    intro k hk hz
    have h4 := hwt k hk
    have hne : targetBasis k ≠ zero 7 := fun h => by rw [h, weight_zero] at h4; omega
    exact hne (hf.inj (hz.trans hf.map_zero.symm))
  have hd : ∀ j k : Fin 7, dot (f (targetBasis j)) (f (targetBasis k)) = decide (k = hypPartner j) := by
    intro j k; rw [hf.dot_eq, targetBasis_dot]
  exact ⟨hsing 0 (by decide), hnz 0 (by decide),
    hsing 1 (by decide), (hd 0 1).trans (by decide),
    hsing 2 (by decide), hnz 2 (by decide), (hd 0 2).trans (by decide), (hd 1 2).trans (by decide),
    hsing 3 (by decide), (hd 0 3).trans (by decide), (hd 1 3).trans (by decide), (hd 2 3).trans (by decide),
    hsing 4 (by decide), hnz 4 (by decide), (hd 0 4).trans (by decide), (hd 1 4).trans (by decide),
      (hd 2 4).trans (by decide), (hd 3 4).trans (by decide),
    hsing 5 (by decide), (hd 0 5).trans (by decide), (hd 1 5).trans (by decide), (hd 2 5).trans (by decide),
      (hd 3 5).trans (by decide), (hd 4 5).trans (by decide)⟩

private theorem length_flatMap_const {α β : Type} (l : List α) (f : α → List β) (c : Nat)
    (hc : ∀ a ∈ l, (f a).length = c) : (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      hc a List.mem_cons_self, ih fun x hx => hc x (List.mem_cons_of_mem a hx)]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem nodup_flatMap_disj {α β : Type} (l : List α) (f : α → List β)
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ y, y ∈ f a → y ∉ f b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨hanl, hlnd⟩ := List.nodup_cons.mp hl
    simp only [List.flatMap_cons, List.nodup_append]
    refine ⟨hf a List.mem_cons_self,
      ih hlnd (fun x hx => hf x (List.mem_cons_of_mem a hx))
        (fun x hx y hy hne => hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hne), ?_⟩
    intro z hza z' hz' heq
    subst heq
    obtain ⟨b, hbl, hzb⟩ := List.mem_flatMap.mp hz'
    have hne : a ≠ b := fun h => hanl (h ▸ hbl)
    exact hdisj a List.mem_cons_self b (List.mem_cons_of_mem a hbl) hne z hza hzb

/-- Complete nodup list of all 40320 ordered hyperbolic bases of `Even7`. -/
def allHypBases : List HypTuple :=
  (wlist fun u1 : Word 7 => Even7 u1 ∧ Singular7 u1 ∧ u1 ≠ zero 7).flatMap fun u1 =>
  (wlist fun v1 : Word 7 => Even7 v1 ∧ Singular7 v1 ∧ dot u1 v1 = true).flatMap fun v1 =>
  let S1 : Code 7 := fun w => Even7 w ∧ dot u1 w = false ∧ dot v1 w = false
  (wlist fun u2 : Word 7 => S1 u2 ∧ Singular7 u2 ∧ u2 ≠ zero 7).flatMap fun u2 =>
  (wlist fun v2 : Word 7 => S1 v2 ∧ Singular7 v2 ∧ dot u2 v2 = true).flatMap fun v2 =>
  let S2 : Code 7 := fun w => S1 w ∧ dot u2 w = false ∧ dot v2 w = false
  (wlist fun u3 : Word 7 => S2 u3 ∧ Singular7 u3 ∧ u3 ≠ zero 7).flatMap fun u3 =>
  (wlist fun v3 : Word 7 => S2 v3 ∧ Singular7 v3 ∧ dot u3 v3 = true).map fun v3 =>
    (u1, v1, u2, v2, u3, v3)

theorem mem_allHypBases (t : HypTuple) : t ∈ allHypBases ↔ IsHypBasis t := by
  rcases t with ⟨u1, v1, u2, v2, u3, v3⟩
  simp only [allHypBases, List.mem_flatMap, List.mem_map, mem_wlist, IsHypBasis]
  constructor
  · rintro ⟨u1', hu1, v1', hv1, u2', hu2, v2', hv2, u3', hu3, v3', hv3, heq⟩
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
    exact ⟨hu1.2.1, hu1.2.2, hv1.2.1, hv1.2.2, hu2.2.1, hu2.2.2, hu2.1.2.1, hu2.1.2.2,
      hv2.2.1, hv2.1.2.1, hv2.1.2.2, hv2.2.2, hu3.2.1, hu3.2.2, hu3.1.1.2.1, hu3.1.1.2.2,
      hu3.1.2.1, hu3.1.2.2, hv3.2.1, hv3.1.1.2.1, hv3.1.1.2.2, hv3.1.2.1, hv3.1.2.2, hv3.2.2⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21, h22, h23, h24⟩
    exact ⟨u1, ⟨h1.1, h1, h2⟩, v1, ⟨h3.1, h3, h4⟩, u2, ⟨⟨h5.1, h7, h8⟩, h5, h6⟩,
      v2, ⟨⟨h9.1, h10, h11⟩, h9, h12⟩, u3, ⟨⟨⟨h13.1, h15, h16⟩, h17, h18⟩, h13, h14⟩,
      v3, ⟨⟨⟨h19.1, h20, h21⟩, h22, h23⟩, h19, h24⟩, rfl⟩

theorem length_allHypBases : allHypBases.length = 40320 := by
  have hnz_count : ∀ (S : Code 7), Linear S →
      card (fun x => S x ∧ Singular7 x ∧ x ≠ zero 7) = card (fun x => S x ∧ Singular7 x) - 1 := by
    intro S hS
    have hsp : card (fun x => S x ∧ Singular7 x) =
        card (fun x => x = zero 7) + card (fun x => S x ∧ Singular7 x ∧ x ≠ zero 7) := by
      apply card_split
      · intro x; by_cases hx0 : x = zero 7
        · subst hx0; simp [hS.zero_mem, Singular7, Even7]
        · simp [hx0]
      · rintro x rfl h; exact h.2.2 rfl
    rw [card_single] at hsp; omega
  have hcard_even7 : card Even7 = 64 := by rw [card_eq_pow_dim linear_even7, dim_even7]
  unfold allHypBases
  rw [length_flatMap_const _ _ (16 * (9 * (4 * (2 * 1))))]
  · have hlen1 : (wlist fun u1 : Word 7 => Even7 u1 ∧ Singular7 u1 ∧ u1 ≠ zero 7).length = 35 := by
      change card (fun u1 => Even7 u1 ∧ Singular7 u1 ∧ u1 ≠ zero 7) = 35
      rw [hnz_count Even7 linear_even7, card_singular7]
    rw [hlen1]
  · intro u1 hu1
    obtain ⟨hu1E, hu1S, hu10⟩ := mem_wlist.mp hu1
    obtain ⟨hv1_cnt, hstep1⟩ := hyp_step_counts nondeg_even7 hu1E hu10 hu1S
    rw [length_flatMap_const _ _ (9 * (4 * (2 * 1)))]
    · change card (fun v1 => Even7 v1 ∧ Singular7 v1 ∧ dot u1 v1 = true) * _ = _
      rw [hv1_cnt, hcard_even7]
    · intro v1 hv1
      obtain ⟨hv1E, hv1S, huv1⟩ := mem_wlist.mp hv1
      obtain ⟨hS1nd, hcardS1, hsing1⟩ := hstep1 v1 hv1E hv1S huv1
      have hcardS1' : card (fun w => Even7 w ∧ dot u1 w = false ∧ dot v1 w = false) = 16 := by
        rw [hcardS1, hcard_even7]
      have hsing1' : card (fun w => (Even7 w ∧ dot u1 w = false ∧ dot v1 w = false) ∧ Singular7 w) = 10 := by
        dsimp only at hsing1; rw [card_singular7, hcardS1'] at hsing1; omega
      rw [length_flatMap_const _ _ (4 * (2 * 1))]
      · change card (fun u2 => (Even7 u2 ∧ dot u1 u2 = false ∧ dot v1 u2 = false) ∧ Singular7 u2 ∧ u2 ≠ zero 7) * _ = _
        rw [hnz_count _ hS1nd.1, hsing1']
      · intro u2 hu2
        obtain ⟨hu2S1, hu2Sing, hu20⟩ := mem_wlist.mp hu2
        obtain ⟨hv2_cnt, hstep2⟩ := hyp_step_counts hS1nd hu2S1 hu20 hu2Sing
        rw [length_flatMap_const _ _ (2 * 1)]
        · change card (fun v2 => (Even7 v2 ∧ dot u1 v2 = false ∧ dot v1 v2 = false) ∧ Singular7 v2 ∧ dot u2 v2 = true) * _ = _
          rw [hv2_cnt, hcardS1']
        · intro v2 hv2
          obtain ⟨hv2S1, hv2Sing, huv2⟩ := mem_wlist.mp hv2
          obtain ⟨hS2nd, hcardS2, hsing2⟩ := hstep2 v2 hv2S1 hv2Sing huv2
          have hcardS2' : card (fun w => (Even7 w ∧ dot u1 w = false ∧ dot v1 w = false) ∧ dot u2 w = false ∧ dot v2 w = false) = 4 := by
            rw [hcardS2, hcardS1']
          have hsing2' : card (fun w => ((Even7 w ∧ dot u1 w = false ∧ dot v1 w = false) ∧ dot u2 w = false ∧ dot v2 w = false) ∧ Singular7 w) = 3 := by
            dsimp only at hsing2; rw [hsing1', hcardS2'] at hsing2; omega
          rw [length_flatMap_const _ _ 1]
          · change card (fun u3 => ((Even7 u3 ∧ dot u1 u3 = false ∧ dot v1 u3 = false) ∧ dot u2 u3 = false ∧ dot v2 u3 = false) ∧ Singular7 u3 ∧ u3 ≠ zero 7) * _ = _
            rw [hnz_count _ hS2nd.1, hsing2']
          · intro u3 hu3
            obtain ⟨hu3S2, hu3Sing, hu30⟩ := mem_wlist.mp hu3
            obtain ⟨hv3_cnt, _⟩ := hyp_step_counts hS2nd hu3S2 hu30 hu3Sing
            rw [List.length_map]
            change card (fun v3 => ((Even7 v3 ∧ dot u1 v3 = false ∧ dot v1 v3 = false) ∧ dot u2 v3 = false ∧ dot v2 v3 = false) ∧ Singular7 v3 ∧ dot u3 v3 = true) = 1
            rw [hv3_cnt, hcardS2']

/-! ### `GL(4, 2)` ordered bases (`20160`) and faithful action on `Hamming15 / Simplex4` -/

abbrev Basis4 := Word 4 × Word 4 × Word 4 × Word 4

def span0 : Code 4 := fun x => x = zero 4
def span1 (v1 : Word 4) : Code 4 := adjoin span0 v1
def span2 (v1 v2 : Word 4) : Code 4 := adjoin (span1 v1) v2
def span3 (v1 v2 v3 : Word 4) : Code 4 := adjoin (span2 v1 v2) v3

def IsBasis4 (B : Basis4) : Prop :=
  ¬span0 B.1 ∧ ¬span1 B.1 B.2.1 ∧ ¬span2 B.1 B.2.1 B.2.2.1 ∧ ¬span3 B.1 B.2.1 B.2.2.1 B.2.2.2

def allBases4 : List Basis4 :=
  (wlist fun v1 : Word 4 => ¬span0 v1).flatMap fun v1 =>
  (wlist fun v2 : Word 4 => ¬span1 v1 v2).flatMap fun v2 =>
  (wlist fun v3 : Word 4 => ¬span2 v1 v2 v3).flatMap fun v3 =>
  (wlist fun v4 : Word 4 => ¬span3 v1 v2 v3 v4).map fun v4 => (v1, v2, v3, v4)

theorem mem_allBases4 (B : Basis4) : B ∈ allBases4 ↔ IsBasis4 B := by
  rcases B with ⟨v1, v2, v3, v4⟩
  simp only [allBases4, List.mem_flatMap, List.mem_map, mem_wlist, IsBasis4]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, d, hd, heq⟩
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    exact ⟨ha, hb, hc, hd⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨v1, h1, v2, h2, v3, h3, v4, h4, rfl⟩

theorem nodup_allBases4 : allBases4.Nodup := by
  unfold allBases4
  apply nodup_flatMap_disj _ _ (nodup_wlist _)
  · intro v1 _
    apply nodup_flatMap_disj _ _ (nodup_wlist _)
    · intro v2 _
      apply nodup_flatMap_disj _ _ (nodup_wlist _)
      · intro v3 _
        apply List.pairwise_map.mpr
        exact List.Pairwise.imp_of_mem (fun _ _ hne he => hne (by simp at he; exact he)) (nodup_wlist _)
      · intro v3 _ v3' _ hne y hy hy'
        simp only [List.mem_map] at hy hy'
        obtain ⟨_, _, rfl⟩ := hy
        obtain ⟨_, _, heq⟩ := hy'
        simp only [Prod.mk.injEq] at heq
        exact hne heq.2.2.1.symm
    · intro v2 _ v2' _ hne y hy hy'
      simp only [List.mem_flatMap, List.mem_map] at hy hy'
      obtain ⟨_, _, _, _, rfl⟩ := hy
      obtain ⟨_, _, _, _, heq⟩ := hy'
      simp only [Prod.mk.injEq] at heq
      exact hne heq.2.1.symm
  · intro v1 _ v1' _ hne y hy hy'
    simp only [List.mem_flatMap, List.mem_map] at hy hy'
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hy
    obtain ⟨_, _, _, _, _, _, heq⟩ := hy'
    simp only [Prod.mk.injEq] at heq
    exact hne heq.1.symm

theorem length_allBases4 : allBases4.length = 20160 := by
  have hL0 : Linear span0 := ⟨rfl, by rintro _ _ rfl rfl; exact plus_self _⟩
  have hd0 : dim span0 = 0 := dim_zero_code
  have hcompl : ∀ (S : Code 4), Linear S → card (fun x => ¬S x) = 16 - 2 ^ dim S := by
    intro S hS
    have h1 := card_compl S
    rw [card_eq_pow_dim hS] at h1
    omega
  unfold allBases4
  rw [length_flatMap_const _ _ (14 * (12 * 8))]
  · change card (fun v1 => ¬span0 v1) * _ = _
    rw [hcompl span0 hL0, hd0]
  · intro v1 hv1
    have hv1' : ¬span0 v1 := mem_wlist.mp hv1
    have hL1 : Linear (span1 v1) := hL0.adjoin v1
    have hd1 : dim (span1 v1) = 1 := by unfold span1; rw [dim_adjoin_of_not_mem hL0 hv1', hd0]
    rw [length_flatMap_const _ _ (12 * 8)]
    · change card (fun v2 => ¬span1 v1 v2) * _ = _
      rw [hcompl (span1 v1) hL1, hd1]
    · intro v2 hv2
      have hv2' : ¬span1 v1 v2 := mem_wlist.mp hv2
      have hL2 : Linear (span2 v1 v2) := hL1.adjoin v2
      have hd2 : dim (span2 v1 v2) = 2 := by unfold span2; rw [dim_adjoin_of_not_mem hL1 hv2', hd1]
      rw [length_flatMap_const _ _ 8]
      · change card (fun v3 => ¬span2 v1 v2 v3) * _ = _
        rw [hcompl (span2 v1 v2) hL2, hd2]
      · intro v3 hv3
        have hv3' : ¬span2 v1 v2 v3 := mem_wlist.mp hv3
        have hL3 : Linear (span3 v1 v2 v3) := hL2.adjoin v3
        have hd3 : dim (span3 v1 v2 v3) = 3 := by unfold span3; rw [dim_adjoin_of_not_mem hL2 hv3', hd2]
        rw [List.length_map]
        change card (fun v4 => ¬span3 v1 v2 v3 v4) = 8
        rw [hcompl (span3 v1 v2 v3) hL3, hd3]

/-- Linear map `Word 4 → Word 4` defined by a basis `B`. -/
def applyBasis4 (B : Basis4) (c : Word 4) : Word 4 :=
  (if c 0 then B.1 else zero 4) ⊞
  (if c 1 then B.2.1 else zero 4) ⊞
  (if c 2 then B.2.2.1 else zero 4) ⊞
  (if c 3 then B.2.2.2 else zero 4)

theorem applyBasis4_add (B : Basis4) (x y : Word 4) :
    applyBasis4 B (x ⊞ y) = applyBasis4 B x ⊞ applyBasis4 B y := by
  have hterm : ∀ (a b : Bool) (v : Word 4),
      (if (a ^^ b) = true then v else zero 4) =
      (if a = true then v else zero 4) ⊞ (if b = true then v else zero 4) := by
    intro a b v; cases a <;> cases b <;> simp [plus_self, zero_plus, plus_zero]
  have hx : ∀ a0 b0 a1 b1 a2 b2 a3 b3 : Bool,
      ((a0 ^^ b0) ^^ (a1 ^^ b1) ^^ (a2 ^^ b2) ^^ (a3 ^^ b3)) =
      ((a0 ^^ a1 ^^ a2 ^^ a3) ^^ (b0 ^^ b1 ^^ b2 ^^ b3)) := by decide
  change ((if (x 0 ^^ y 0) = true then B.1 else zero 4) ⊞
    (if (x 1 ^^ y 1) = true then B.2.1 else zero 4) ⊞
    (if (x 2 ^^ y 2) = true then B.2.2.1 else zero 4) ⊞
    (if (x 3 ^^ y 3) = true then B.2.2.2 else zero 4)) =
    (((if x 0 = true then B.1 else zero 4) ⊞
      (if x 1 = true then B.2.1 else zero 4) ⊞
      (if x 2 = true then B.2.2.1 else zero 4) ⊞
      (if x 3 = true then B.2.2.2 else zero 4)) ⊞
     ((if y 0 = true then B.1 else zero 4) ⊞
      (if y 1 = true then B.2.1 else zero 4) ⊞
      (if y 2 = true then B.2.2.1 else zero 4) ⊞
      (if y 3 = true then B.2.2.2 else zero 4)))
  rw [hterm, hterm, hterm, hterm]
  funext i; simp only [plus_apply]
  exact hx _ _ _ _ _ _ _ _

theorem applyBasis4_zero (B : Basis4) : applyBasis4 B (zero 4) = zero 4 := by
  simp [applyBasis4, zero]

theorem applyBasis4_unit (B : Basis4) :
    applyBasis4 B (unit 0) = B.1 ∧
    applyBasis4 B (unit 1) = B.2.1 ∧
    applyBasis4 B (unit 2) = B.2.2.1 ∧
    applyBasis4 B (unit 3) = B.2.2.2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [applyBasis4, unit]

theorem applyBasis4_inj {B : Basis4} (hB : IsBasis4 B) {x y : Word 4}
    (heq : applyBasis4 B x = applyBasis4 B y) : x = y := by
  suffices ∀ c : Word 4, applyBasis4 B c = zero 4 → c = zero 4 by
    have h0 := this (x ⊞ y) (by rw [applyBasis4_add, heq, plus_self])
    have := congrArg (· ⊞ y) h0
    rwa [plus_assoc, plus_self, plus_zero, zero_plus] at this
  intro c hc
  obtain ⟨h1, h2, h3, h4⟩ := hB
  unfold applyBasis4 at hc
  have hL0 : Linear span0 := ⟨rfl, by rintro _ _ rfl rfl; exact plus_self _⟩
  have hL1 : Linear (span1 B.1) := hL0.adjoin B.1
  have hL2 : Linear (span2 B.1 B.2.1) := hL1.adjoin B.2.1
  have hL3 : Linear (span3 B.1 B.2.1 B.2.2.1) := hL2.adjoin B.2.2.1
  have hc3 : c 3 = false := by
    cases h : c 3
    · rfl
    · exfalso; apply h4
      rw [h] at hc; simp only [↓reduceIte] at hc
      have h012 : span3 B.1 B.2.1 B.2.2.1 ((if c 0 then B.1 else zero 4) ⊞
          (if c 1 then B.2.1 else zero 4) ⊞ (if c 2 then B.2.2.1 else zero 4)) := by
        apply hL3.add_mem (hL3.add_mem _ _) _
        · split; exact Or.inl (Or.inl (mem_adjoin_self hL0 B.1)); exact hL3.zero_mem
        · split; exact Or.inl (mem_adjoin_self hL1 B.2.1); exact hL3.zero_mem
        · split; exact mem_adjoin_self hL2 B.2.2.1; exact hL3.zero_mem
      have hbe : B.2.2.2 = (if c 0 then B.1 else zero 4) ⊞
          (if c 1 then B.2.1 else zero 4) ⊞ (if c 2 then B.2.2.1 else zero 4) := by
        have := congrArg (· ⊞ B.2.2.2) hc
        rw [plus_assoc, plus_self, plus_zero, zero_plus] at this
        exact this.symm
      exact hbe ▸ h012
  rw [hc3] at hc; simp only [Bool.false_eq_true, ↓reduceIte, plus_zero] at hc
  have hc2 : c 2 = false := by
    cases h : c 2
    · rfl
    · exfalso; apply h3
      rw [h] at hc; simp only [↓reduceIte] at hc
      have h01 : span2 B.1 B.2.1 ((if c 0 then B.1 else zero 4) ⊞ (if c 1 then B.2.1 else zero 4)) := by
        apply hL2.add_mem _ _
        · split; exact Or.inl (mem_adjoin_self hL0 B.1); exact hL2.zero_mem
        · split; exact mem_adjoin_self hL1 B.2.1; exact hL2.zero_mem
      have hbe : B.2.2.1 = (if c 0 then B.1 else zero 4) ⊞ (if c 1 then B.2.1 else zero 4) := by
        have := congrArg (· ⊞ B.2.2.1) hc
        rw [plus_assoc, plus_self, plus_zero, zero_plus] at this
        exact this.symm
      exact hbe ▸ h01
  rw [hc2] at hc; simp only [Bool.false_eq_true, ↓reduceIte, plus_zero] at hc
  have hc1 : c 1 = false := by
    cases h : c 1
    · rfl
    · exfalso; apply h2
      rw [h] at hc; simp only [↓reduceIte] at hc
      have h0 : span1 B.1 (if c 0 then B.1 else zero 4) := by
        split; exact mem_adjoin_self hL0 B.1; exact hL1.zero_mem
      have hbe : B.2.1 = if c 0 then B.1 else zero 4 := by
        have := congrArg (· ⊞ B.2.1) hc
        rw [plus_assoc, plus_self, plus_zero, zero_plus] at this
        exact this.symm
      exact hbe ▸ h0
  rw [hc1] at hc; simp only [Bool.false_eq_true, ↓reduceIte, plus_zero] at hc
  have hc0 : c 0 = false := by
    cases h : c 0
    · rfl
    · exfalso; apply h1; rw [h] at hc; simpa [span0] using hc
  funext j; rcases j with ⟨jv, hjv⟩
  match jv with | 0 => exact hc0 | 1 => exact hc1 | 2 => exact hc2 | 3 => exact hc3

theorem applyBasis4_surj {B : Basis4} (hB : IsBasis4 B) (y : Word 4) :
    ∃ x : Word 4, applyBasis4 B x = y := by
  let Im : Word 4 → Prop := fun z => ∃ x, applyBasis4 B x = z
  have hcard : card Im = card (fun _ : Word 4 => True) := by
    apply Nat.le_antisymm (card_mono fun _ _ => trivial)
    exact card_inject (applyBasis4 B) (fun x _ => ⟨x, rfl⟩) (fun _ _ _ _ h => applyBasis4_inj hB h)
  exact subset_eq_of_card_eq (fun _ _ => trivial) hcard y trivial

/-- Permutation of `Fin 15` induced by `B ∈ GL(4, 2)`. -/
def perm15 (B : Basis4) (hB : IsBasis4 B) (i : Fin 15) : Fin 15 :=
  Classical.choose (label_surj (u := applyBasis4 B (label i)) fun h0 =>
    label_ne_zero i (applyBasis4_inj hB (h0.trans (applyBasis4_zero B).symm)))

theorem label_perm15 (B : Basis4) (hB : IsBasis4 B) (i : Fin 15) :
    label (perm15 B hB i) = applyBasis4 B (label i) :=
  Classical.choose_spec (label_surj (u := applyBasis4 B (label i)) fun h0 =>
    label_ne_zero i (applyBasis4_inj hB (h0.trans (applyBasis4_zero B).symm)))

def perm15Inv (B : Basis4) (hB : IsBasis4 B) (j : Fin 15) : Fin 15 :=
  have hex : ∃ i : Fin 15, perm15 B hB i = j := by
    obtain ⟨x, hx⟩ := applyBasis4_surj hB (label j)
    have hx0 : x ≠ zero 4 := fun h => label_ne_zero j (by rw [← hx, h, applyBasis4_zero])
    obtain ⟨i, rfl⟩ := label_surj hx0
    exact ⟨i, label_inj (by rw [label_perm15, hx])⟩
  Classical.choose hex

theorem perm15_inv_right (B : Basis4) (hB : IsBasis4 B) (j : Fin 15) :
    perm15 B hB (perm15Inv B hB j) = j := by
  unfold perm15Inv
  exact Classical.choose_spec (show ∃ i : Fin 15, perm15 B hB i = j from by
    obtain ⟨x, hx⟩ := applyBasis4_surj hB (label j)
    have hx0 : x ≠ zero 4 := fun h => label_ne_zero j (by rw [← hx, h, applyBasis4_zero])
    obtain ⟨i, rfl⟩ := label_surj hx0
    exact ⟨i, label_inj (by rw [label_perm15, hx])⟩)

theorem perm15_inj (B : Basis4) (hB : IsBasis4 B) {i j : Fin 15}
    (h : perm15 B hB i = perm15 B hB j) : i = j :=
  label_inj (applyBasis4_inj hB (by rw [← label_perm15 B hB i, ← label_perm15 B hB j, h]))

theorem perm15_inv_left (B : Basis4) (hB : IsBasis4 B) (i : Fin 15) :
    perm15Inv B hB (perm15 B hB i) = i :=
  perm15_inj B hB (perm15_inv_right B hB (perm15 B hB i))

/-- Action of `B ∈ GL(4, 2)` on `Word 15` by pulling back along `perm15 B`. -/
def act15 (B : Basis4) (hB : IsBasis4 B) (v : Word 15) : Word 15 :=
  fun i => v (perm15 B hB i)

theorem act15_add (B : Basis4) (hB : IsBasis4 B) (u v : Word 15) :
    act15 B hB (u ⊞ v) = act15 B hB u ⊞ act15 B hB v := rfl

theorem act15_weight (B : Basis4) (hB : IsBasis4 B) (v : Word 15) :
    weight (act15 B hB v) = weight v :=
  weight_perm (perm15Inv B hB) (perm15 B hB) (perm15_inv_right B hB) (perm15_inv_left B hB) v

theorem act15_dot (B : Basis4) (hB : IsBasis4 B) (u v : Word 15) :
    dot (act15 B hB u) (act15 B hB v) = dot u v :=
  dot_perm (perm15Inv B hB) (perm15 B hB) (perm15_inv_right B hB) (perm15_inv_left B hB) u v

theorem act15_simplex (B : Basis4) (hB : IsBasis4 B) {v : Word 15} (hv : Simplex4 v) :
    Simplex4 (act15 B hB v) := by
  obtain ⟨a, ha⟩ := hv
  -- Pull back `a` via transpose of `applyBasis4 B`.
  let a' : Word 4 := fun j => dot a (applyBasis4 B (unit j))
  refine ⟨a', fun i => ?_⟩
  change v (perm15 B hB i) = dot a' (label i)
  rw [ha (perm15 B hB i), label_perm15]
  -- Check `dot a (applyBasis4 B u) = dot a' u` for all `u : Word 4`
  have htr : ∀ u : Word 4, dot a (applyBasis4 B u) = dot a' u := by
    intro u
    rw [dot_word4 a' u]
    unfold applyBasis4
    repeat rw [dot_add_right]
    have e0 : dot a (if u 0 then B.1 else zero 4) = (a' 0 && u 0) := by
      cases u 0 <;> simp [a', (applyBasis4_unit B).1]
    have e1 : dot a (if u 1 then B.2.1 else zero 4) = (a' 1 && u 1) := by
      cases u 1 <;> simp [a', (applyBasis4_unit B).2.1]
    have e2 : dot a (if u 2 then B.2.2.1 else zero 4) = (a' 2 && u 2) := by
      cases u 2 <;> simp [a', (applyBasis4_unit B).2.2.1]
    have e3 : dot a (if u 3 then B.2.2.2 else zero 4) = (a' 3 && u 3) := by
      cases u 3 <;> simp [a', (applyBasis4_unit B).2.2.2]
    rw [e0, e1, e2, e3]
  exact htr (label i)

theorem act15_hamming (B : Basis4) (hB : IsBasis4 B) {v : Word 15} (hv : Hamming15 v) :
    Hamming15 (act15 B hB v) := by
  -- Use `act15_dot` and surjectivity of `act15` on `Simplex4` (via inverse basis, or directly).
  intro u hu
  -- We need `dot (act15 B hB v) u = false`; write `u = act15 B hB u'` where `u' j = u (perm15Inv B hB j)`.
  let u' : Word 15 := fun j => u (perm15Inv B hB j)
  have hu_eq : u = act15 B hB u' := funext fun i => by
    simp [act15, u', perm15_inv_left]
  have hu'S : Simplex4 u' := by
    -- `act15` preserves `Simplex4` and is injective, so it maps `Simplex4` onto `Simplex4`.
    let Im : Code 15 := fun w => ∃ s, Simplex4 s ∧ act15 B hB s = w
    have hsub : ∀ w, Im w → Simplex4 w := by rintro w ⟨s, hs, rfl⟩; exact act15_simplex B hB hs
    have hcard : card Im = card Simplex4 := by
      apply Nat.le_antisymm (card_mono hsub)
      exact card_inject (act15 B hB) (fun s hs => ⟨s, hs, rfl⟩) (fun s₁ s₂ _ _ heq => by
        funext j
        have := congrFun heq (perm15Inv B hB j)
        simpa [act15, perm15_inv_right] using this)
    obtain ⟨s, hs, hsu⟩ := subset_eq_of_card_eq hsub hcard u hu
    have heqs : s = u' := by
      funext j
      have := congrFun hsu (perm15Inv B hB j)
      simpa [act15, u', perm15_inv_right] using this
    exact heqs ▸ hs
  rw [hu_eq, act15_dot]
  exact hv u' hu'S

/-- Induced weight-mod-4 isometry `Word 7 → Word 7` from `B ∈ GL(4, 2)`. -/
def induce7 (B : Basis4) (hB : IsBasis4 B) (y : Word 7) : Word 7 :=
  phi0 (act15 B hB (psi0 y))

theorem induce7_comm (B : Basis4) (hB : IsBasis4 B) {v : Word 15} (hv : Hamming15 v) :
    induce7 B hB (phi0 v) = phi0 (act15 B hB v) := by
  unfold induce7
  have hs : Simplex4 (v ⊞ psi0 (phi0 v)) :=
    (phi0_ker_iff (linear_hamming15.add_mem hv (psi0_mem_hamming _))).mp
      (by rw [phi0_add, phi0_psi0, plus_self])
  have h0 : phi0 (act15 B hB (v ⊞ psi0 (phi0 v))) = zero 7 :=
    phi0_simplex (act15_simplex B hB hs)
  rw [act15_add, phi0_add] at h0
  have := congrArg (· ⊞ phi0 (act15 B hB (psi0 (phi0 v)))) h0
  rw [plus_assoc, plus_self, plus_zero, zero_plus] at this
  exact this.symm

theorem induce7_isometry (B : Basis4) (hB : IsBasis4 B) : Isometry7 (induce7 B hB) := by
  refine ⟨fun x y => by unfold induce7; rw [psi0_add, act15_add, phi0_add], fun x => ?_⟩
  unfold induce7
  rw [phi0_weight_mod4 (act15_hamming B hB (psi0_mem_hamming x)), act15_weight,
    ← phi0_weight_mod4 (psi0_mem_hamming x), phi0_psi0]

/-- Faithfulness: distinct bases in `GL(4, 2)` induce distinct isometries on `Word 7`. -/
theorem induce7_faithful {B₁ B₂ : Basis4} (hB₁ : IsBasis4 B₁) (hB₂ : IsBasis4 B₂)
    (heq : hypTuple (induce7 B₁ hB₁) = hypTuple (induce7 B₂ hB₂)) : B₁ = B₂ := by
  have hfn : ∀ y, induce7 B₁ hB₁ y = induce7 B₂ hB₂ y :=
    (induce7_isometry B₁ hB₁).ext_of_hypTuple (induce7_isometry B₂ hB₂) heq
  -- For every triple `t` of `Hamming15`, `act15 B₁ t = act15 B₂ t`.
  have htriples : ∀ t, Hamming15 t → weight t = 3 → act15 B₁ hB₁ t = act15 B₂ hB₂ t := by
    intro t ht hw3
    have hphi : phi0 (act15 B₁ hB₁ t) = phi0 (act15 B₂ hB₂ t) := by
      rw [← induce7_comm B₁ hB₁ ht, ← induce7_comm B₂ hB₂ ht, hfn]
    exact phi0_triples_bijection.2.2.2.1 _ _
      (act15_hamming B₁ hB₁ ht) (by rw [act15_weight]; exact hw3)
      (act15_hamming B₂ hB₂ ht) (by rw [act15_weight]; exact hw3) hphi
  -- Intersecting two triples through `i` shows `perm15Inv B₁ i = perm15Inv B₂ i` for all `i : Fin 15`.
  have hperm_inv : ∀ i : Fin 15, perm15Inv B₁ hB₁ i = perm15Inv B₂ hB₂ i := by
    intro i
    -- Pick `j ≠ i`, and `k` distinct from `i, j, i⊞j`.
    have hex_j : ∃ j : Fin 15, j ≠ i := by
      by_cases h0 : i = ⟨0, by decide⟩
      · exact ⟨⟨1, by decide⟩, by rw [h0]; decide⟩
      · exact ⟨⟨0, by decide⟩, Ne.symm h0⟩
    obtain ⟨j, hji⟩ := hex_j
    have hij0 : label i ⊞ label j ≠ zero 4 := fun h => hji (label_inj (by
      have := congrArg (· ⊞ label j) h
      rw [plus_assoc, plus_self, plus_zero, zero_plus] at this
      exact this.symm))
    obtain ⟨ij, hij⟩ := label_surj hij0
    have hex_k : ∃ k : Fin 15, k ≠ i ∧ k ≠ j ∧ k ≠ ij := by
      have hcard : size (fun k : Fin 15 => k = i ∨ k = j ∨ k = ij) ≤ 3 := by
        have hi_ne_ij : i ≠ ij := fun h => label_ne_zero j (by
          rw [← h] at hij
          have := congrArg (plus (label i)) hij
          rw [plus_self, ← plus_assoc, plus_self, zero_plus] at this
          exact this.symm)
        have h1 : size (fun k : Fin 15 => k = i ∨ k = j ∨ k = ij) =
            size (fun k : Fin 15 => k = i) + size (fun k : Fin 15 => k = j ∨ k = ij) := by
          apply size_split (fun _ => Iff.rfl)
          rintro _ rfl (h | h)
          · exact hji h.symm
          · exact hi_ne_ij h
        have h2 : size (fun k : Fin 15 => k = j ∨ k = ij) ≤ 2 := by
          by_cases hjij : j = ij
          · rw [size_eq (q := fun k => k = j) (fun k => by simp [hjij]), size_single]; omega
          · rw [size_split (p := fun k => k = j) (q := fun k => k = ij) (fun _ => Iff.rfl)
              (by rintro _ rfl h; exact hjij h), size_single, size_single]; omega
        rw [size_single] at h1; omega
      have hcompl := size_compl (fun k : Fin 15 => k = i ∨ k = j ∨ k = ij)
      obtain ⟨k, hk⟩ := size_pos.mp (show 0 < size (fun k : Fin 15 => ¬(k = i ∨ k = j ∨ k = ij)) by omega)
      exact ⟨k, fun h => hk (Or.inl h), fun h => hk (Or.inr (Or.inl h)), fun h => hk (Or.inr (Or.inr h))⟩
    obtain ⟨k, hki, hkj, hkij⟩ := hex_k
    have hik0 : label i ⊞ label k ≠ zero 4 := fun h => hki (label_inj (by
      have := congrArg (· ⊞ label k) h
      rw [plus_assoc, plus_self, plus_zero, zero_plus] at this
      exact this.symm))
    obtain ⟨ik, hik⟩ := label_surj hik0
    have mkTriple : ∀ (a b ab : Fin 15), a ≠ b → label ab = label a ⊞ label b →
        let t := unit a ⊞ unit b ⊞ unit ab
        Hamming15 t ∧ weight t = 3 ∧ ∀ x, t x = true ↔ (x = a ∨ x = b ∨ x = ab) := by
      intro a b ab hab hlab
      have ha_ab : a ≠ ab := fun h => label_ne_zero b (by
        rw [← h] at hlab
        have := congrArg (plus (label a)) hlab
        rw [plus_self, ← plus_assoc, plus_self, zero_plus] at this; exact this.symm)
      have hb_ab : b ≠ ab := fun h => label_ne_zero a (by
        rw [← h] at hlab
        have := congrArg (· ⊞ label b) hlab
        rw [plus_self, plus_assoc, plus_self, plus_zero] at this; exact this.symm)
      have hsupp : ∀ x : Fin 15, (unit a ⊞ unit b ⊞ unit ab) x = true ↔ (x = a ∨ x = b ∨ x = ab) := by
        intro x; simp only [plus_apply, unit]
        by_cases h1 : a = x <;> by_cases h2 : b = x <;> by_cases h3 : ab = x
        · subst h1; exact (hab h2.symm).elim
        · subst h1; exact (hab h2.symm).elim
        · subst h1; exact (ha_ab h3.symm).elim
        · subst h1; simp [h2, h3]
        · subst h2; exact (hb_ab h3.symm).elim
        · subst h2; simp [h1, h3]
        · subst h3; simp [h1, h2]
        · simp [h1, h2, h3, Ne.symm h1, Ne.symm h2, Ne.symm h3]
      refine ⟨?_, ?_, hsupp⟩
      · intro u ⟨c, hc⟩
        simp only [dot_add, dot_unit, hc a, hc b, hc ab, hlab, dot_add_right]
        cases dot c (label a) <;> cases dot c (label b) <;> rfl
      · unfold weight
        rw [size_eq hsupp,
          size_split (p := fun x => x = a) (q := fun x => x = b ∨ x = ab) (fun _ => Iff.rfl)
            (by rintro _ rfl (h | h); exact hab h; exact ha_ab h),
          size_split (p := fun x => x = b) (q := fun x => x = ab) (fun _ => Iff.rfl)
            (by rintro _ rfl h; exact hb_ab h),
          size_single, size_single, size_single]
    obtain ⟨ht1H, ht1w, ht1s⟩ := mkTriple i j ij (Ne.symm hji) hij
    obtain ⟨ht2H, ht2w, ht2s⟩ := mkTriple i k ik (Ne.symm hki) hik
    have heq1 := congrFun (htriples _ ht1H ht1w) (perm15Inv B₁ hB₁ i)
    have heq2 := congrFun (htriples _ ht2H ht2w) (perm15Inv B₁ hB₁ i)
    simp only [act15, perm15_inv_right] at heq1 heq2
    have hm1 : (unit i ⊞ unit j ⊞ unit ij) (perm15 B₂ hB₂ (perm15Inv B₁ hB₁ i)) = true := by
      rw [← heq1, ht1s]; exact Or.inl rfl
    have hm2 : (unit i ⊞ unit k ⊞ unit ik) (perm15 B₂ hB₂ (perm15Inv B₁ hB₁ i)) = true := by
      rw [← heq2, ht2s]; exact Or.inl rfl
    have h1 := (ht1s _).mp hm1
    have h2 := (ht2s _).mp hm2
    have hpi : perm15 B₂ hB₂ (perm15Inv B₁ hB₁ i) = i := by
      have hik_ne_j : ik ≠ j := fun h => hkij (label_inj (by
        rw [h] at hik
        have hk : label k = label i ⊞ label j := by
          have := congrArg (plus (label i)) hik
          rw [← plus_assoc, plus_self, zero_plus] at this
          exact this.symm
        exact hk.trans hij.symm))
      have hik_ne_ij : ik ≠ ij := fun h => hkj (label_inj (by
        rw [h] at hik
        have := hik.symm.trans hij
        exact (plus_cancel_left (label i) (label k) (label j)).mp this))
      rcases h1 with h | h | h
      · exact h
      · rcases h2 with h' | h' | h'
        · exact h'
        · exact (hkj (h'.symm.trans h)).elim
        · exact (hik_ne_j (h'.symm.trans h)).elim
      · rcases h2 with h' | h' | h'
        · exact h'
        · exact (hkij (h'.symm.trans h)).elim
        · exact (hik_ne_ij (h'.symm.trans h)).elim
    have := congrArg (perm15Inv B₂ hB₂) hpi
    rw [perm15_inv_left] at this
    exact this
  have hperm : ∀ i : Fin 15, perm15 B₁ hB₁ i = perm15 B₂ hB₂ i := by
    intro i
    have h := hperm_inv (perm15 B₁ hB₁ i)
    rw [perm15_inv_left] at h
    have := congrArg (perm15 B₂ hB₂) h
    rw [perm15_inv_right] at this
    exact this.symm
  have happ : ∀ u : Word 4, applyBasis4 B₁ u = applyBasis4 B₂ u := by
    intro u
    by_cases hu0 : u = zero 4
    · rw [hu0, applyBasis4_zero, applyBasis4_zero]
    · obtain ⟨i, rfl⟩ := label_surj hu0
      rw [← label_perm15 B₁ hB₁ i, ← label_perm15 B₂ hB₂ i, hperm i]
  have e0 : B₁.1 = B₂.1 := by
    rw [← (applyBasis4_unit B₁).1, ← (applyBasis4_unit B₂).1, happ]
  have e1 : B₁.2.1 = B₂.2.1 := by
    rw [← (applyBasis4_unit B₁).2.1, ← (applyBasis4_unit B₂).2.1, happ]
  have e2 : B₁.2.2.1 = B₂.2.2.1 := by
    rw [← (applyBasis4_unit B₁).2.2.1, ← (applyBasis4_unit B₂).2.2.1, happ]
  have e3 : B₁.2.2.2 = B₂.2.2.2 := by
    rw [← (applyBasis4_unit B₁).2.2.2, ← (applyBasis4_unit B₂).2.2.2, happ]
  rcases B₁ with ⟨a1, a2, a3, a4⟩
  rcases B₂ with ⟨b1, b2, b3, b4⟩
  simp only at e0 e1 e2 e3
  subst e0; subst e1; subst e2; subst e3; rfl

/-! ### Coordinate swap `swap01` is outside `GL(4, 2)` -/

def swap01Idx (j : Fin 7) : Fin 7 :=
  if j = ⟨0, by decide⟩ then ⟨1, by decide⟩
  else if j = ⟨1, by decide⟩ then ⟨0, by decide⟩
  else j

theorem swap01Idx_invol (j : Fin 7) : swap01Idx (swap01Idx j) = j := by
  revert j; decide

def swap01 (y : Word 7) : Word 7 := fun j => y (swap01Idx j)

theorem swap01_invol (y : Word 7) : swap01 (swap01 y) = y := by
  funext j; simp [swap01, swap01Idx_invol]

theorem swap01_isometry : Isometry7 swap01 :=
  ⟨fun _ _ => rfl, fun y => by
    unfold swap01
    rw [weight_perm swap01Idx swap01Idx swap01Idx_invol swap01Idx_invol y]⟩

/-- Any product of two linear forms `dot w2 ∧ dot w` on `Word 4 \ {0}` is orthogonal to
`dot w2 ∧ dot w4` whenever `w2, w4` are linearly independent. -/
private theorem quad_orth_common (w2 w4 w : Word 4) :
    dot (fun i : Fin 15 => dot w2 (label i) && dot w (label i))
        (fun i : Fin 15 => dot w2 (label i) && dot w4 (label i)) = false := by
  -- Count `u ∈ Word 4` with `dot w2 u = true ∧ dot w4 u = true ∧ dot w u = true`: always even.
  have hcount : size (fun i : Fin 15 =>
      (dot w2 (label i) && dot w (label i)) = true ∧
      (dot w2 (label i) && dot w4 (label i)) = true) =
      card (fun u : Word 4 => dot w2 u = true ∧ dot w4 u = true ∧ dot w u = true) := by
    have hperm : ((indices fun i : Fin 15 =>
        (dot w2 (label i) && dot w (label i)) = true ∧
        (dot w2 (label i) && dot w4 (label i)) = true).map label).Perm
        (wlist fun u : Word 4 => dot w2 u = true ∧ dot w4 u = true ∧ dot w u = true) := by
      have hnd : ((indices fun i : Fin 15 =>
          (dot w2 (label i) && dot w (label i)) = true ∧
          (dot w2 (label i) && dot w4 (label i)) = true).map label).Nodup := by
        apply List.pairwise_map.mpr
        exact List.Pairwise.imp_of_mem (fun _ _ hne' he => hne' (label_inj he)) (nodup_indices _)
      apply (List.perm_ext_iff_of_nodup hnd (nodup_wlist _)).mpr
      intro u
      rw [List.mem_map, mem_wlist]
      constructor
      · rintro ⟨i, hi, rfl⟩
        rw [mem_indices] at hi
        simp only [Bool.and_eq_true] at hi
        exact ⟨hi.1.1, hi.2.2, hi.1.2⟩
      · rintro ⟨hu2, hu4, huw⟩
        have hu0 : u ≠ zero 4 := fun hz => by rw [hz, dot_zero_right] at hu2; exact Bool.noConfusion hu2
        obtain ⟨i, rfl⟩ := label_surj hu0
        exact ⟨i, mem_indices.mpr (by simp [hu2, hu4, huw]), rfl⟩
    have := hperm.length_eq
    rw [List.length_map] at this
    exact this
  change decide ((size fun i => (dot w2 (label i) && dot w (label i)) = true ∧
      (dot w2 (label i) && dot w4 (label i)) = true) % 2 = 1) = false
  rw [hcount]
  apply decide_eq_false
  -- Let `K = {u : Word 4 | dot w2 u = false ∧ dot w4 u = false}` (dim 2, card 4).
  -- If `P = {u | dot w2 u = true ∧ dot w4 u = true ∧ dot w u = true}` is empty, card = 0 (even!).
  -- Otherwise pick `u0 ∈ P`; then `P = u0 ⊞ {k ∈ K | dot w k = false}`, which is a subspace of `K` of dim 1 or 2 (card 2 or 4, ALWAYS EVEN).
  by_cases hempty : ¬∃ u : Word 4, dot w2 u = true ∧ dot w4 u = true ∧ dot w u = true
  · rw [card_empty fun u hu => hempty ⟨u, hu⟩]; omega
  · have hex : ∃ u : Word 4, dot w2 u = true ∧ dot w4 u = true ∧ dot w u = true :=
      Classical.not_not.mp hempty
    obtain ⟨u0, hu02, hu04, hu0w⟩ := hex
    let K0 : Code 4 := fun k => dot w2 k = false ∧ dot w4 k = false ∧ dot w k = false
    have hK0 : Linear K0 := ⟨⟨dot_zero_right _, dot_zero_right _, dot_zero_right _⟩,
      fun hx hy => ⟨by rw [dot_add_right, hx.1, hy.1]; rfl,
                    by rw [dot_add_right, hx.2.1, hy.2.1]; rfl,
                    by rw [dot_add_right, hx.2.2, hy.2.2]; rfl⟩⟩
    have hbij : card (fun u : Word 4 => dot w2 u = true ∧ dot w4 u = true ∧ dot w u = true) = card K0 := by
      apply card_biject (fun u => u ⊞ u0) (fun k => k ⊞ u0)
      · rintro u ⟨h1, h3, h5⟩
        exact ⟨by rw [dot_add_right, h1, hu02]; rfl,
               by rw [dot_add_right, h3, hu04]; rfl,
               by rw [dot_add_right, h5, hu0w]; rfl⟩
      · rintro k ⟨h1, h3, h5⟩
        exact ⟨by rw [dot_add_right, h1, hu02]; rfl,
               by rw [dot_add_right, h3, hu04]; rfl,
               by rw [dot_add_right, h5, hu0w]; rfl⟩
      · intro u _; simp [plus_assoc]
      · intro k _; simp [plus_assoc]
    -- Show `dim K0 ≥ 1` (because `K0 = perp (span {w2, w4, w})` and `dim span {w2, w4, w} ≤ 3`, so `dim K0 ≥ 4 - 3 = 1`!).
    let S3 : Code 4 := adjoin (adjoin (adjoin span0 w2) w4) w
    have hL0 : Linear span0 := ⟨rfl, by rintro _ _ rfl rfl; exact plus_self _⟩
    have hS3 : Linear S3 := ((hL0.adjoin w2).adjoin w4).adjoin w
    have hdimS3 : dim S3 ≤ 3 := by
      have d1 := dim_adjoin_le hL0 w2
      have d2 := dim_adjoin_le (hL0.adjoin w2) w4
      have d3 := dim_adjoin_le ((hL0.adjoin w2).adjoin w4) w
      have d0 : dim span0 = 0 := dim_zero_code
      dsimp only [S3]
      omega
    have hsub : ∀ k, perp S3 k → K0 k := by
      intro k hk
      refine ⟨?_, ?_, ?_⟩
      · rw [dot_comm]; exact hk w2 (Or.inl (Or.inl (mem_adjoin_self hL0 w2)))
      · rw [dot_comm]; exact hk w4 (Or.inl (mem_adjoin_self (hL0.adjoin w2) w4))
      · rw [dot_comm]; exact hk w (mem_adjoin_self ((hL0.adjoin w2).adjoin w4) w)
    have hdimK0 : 1 ≤ dim K0 := by
      have hp := dim_add_dim_perp hS3
      have hle := dim_mono (Linear.perp S3) hK0 hsub
      omega
    rw [hbij, card_eq_pow_dim hK0]
    have h2 : 2 ^ dim K0 = 2 * 2 ^ (dim K0 - 1) := by
      have he : 2 ^ dim K0 = 2 ^ ((dim K0 - 1) + 1) := congrArg (2 ^ ·) (by omega)
      rw [he, Nat.pow_succ, Nat.mul_comm]
    omega

private theorem isBasis4_of_inj {B : Basis4}
    (hinj : ∀ c, applyBasis4 B c = zero 4 → c = zero 4) : IsBasis4 B := by
  have hneq : ∀ c, c ≠ zero 4 → applyBasis4 B c ≠ zero 4 := fun c hc h0 => hc (hinj c h0)
  have solve3 : ∀ (a b c z : Word 4), ((z ⊞ c) ⊞ b) ⊞ a = zero 4 → z = a ⊞ b ⊞ c := by
    intro a b c z h
    funext t; have ht := congrFun h t; simp only [plus_apply, zero] at ht ⊢
    generalize z t = bz at ht ⊢; generalize a t = ba at ht ⊢
    generalize b t = bb at ht ⊢; generalize c t = bc at ht ⊢
    cases bz <;> cases ba <;> cases bb <;> cases bc <;> simp at ht <;> rfl
  have solve2 : ∀ (a b z : Word 4), (z ⊞ b) ⊞ a = zero 4 → z = a ⊞ b := by
    intro a b z h
    funext t; have ht := congrFun h t; simp only [plus_apply, zero] at ht ⊢
    generalize z t = bz at ht ⊢; generalize a t = ba at ht ⊢; generalize b t = bb at ht ⊢
    cases bz <;> cases ba <;> cases bb <;> simp at ht <;> rfl
  have solve1 : ∀ (a z : Word 4), z ⊞ a = zero 4 → z = a := by
    intro a z h
    have := congrArg (· ⊞ a) h
    rwa [plus_assoc, plus_self, plus_zero, zero_plus] at this
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; exact hneq (unit 0) (fun e => by have := congrFun e 0; simp [unit, zero] at this)
      (by rw [(applyBasis4_unit B).1]; exact h)
  · rintro (h | h)
    · exact hneq (unit 1) (fun e => by have := congrFun e 1; simp [unit, zero] at this)
        (by rw [(applyBasis4_unit B).2.1]; exact h)
    · exact hneq (unit 0 ⊞ unit 1) (fun e => by have := congrFun e 0; simp [unit, zero] at this)
        (by rw [applyBasis4_add, (applyBasis4_unit B).1, (applyBasis4_unit B).2.1, plus_comm]; exact h)
  · rintro ((h | h) | (h | h))
    · exact hneq (unit 2) (fun e => by have := congrFun e 2; simp [unit, zero] at this)
        (by rw [(applyBasis4_unit B).2.2.1]; exact h)
    · exact hneq (unit 0 ⊞ unit 2) (fun e => by have := congrFun e 2; simp [unit, zero] at this)
        (by rw [applyBasis4_add, (applyBasis4_unit B).1, (applyBasis4_unit B).2.2.1, plus_comm]; exact h)
    · exact hneq (unit 1 ⊞ unit 2) (fun e => by have := congrFun e 2; simp [unit, zero] at this)
        (by rw [applyBasis4_add, (applyBasis4_unit B).2.1, (applyBasis4_unit B).2.2.1, plus_comm]; exact h)
    · exact hneq (unit 0 ⊞ unit 1 ⊞ unit 2) (fun e => by have := congrFun e 2; simp [unit, zero] at this)
        (by rw [applyBasis4_add, applyBasis4_add, (applyBasis4_unit B).1, (applyBasis4_unit B).2.1,
            (applyBasis4_unit B).2.2.1]
            have h' := solve2 B.1 B.2.1 B.2.2.1 h
            rw [h', plus_self])
  · intro h3
    have hspan3_sub : ∀ z, span3 B.1 B.2.1 B.2.2.1 z →
        ∃ c : Word 4, c 3 = false ∧ applyBasis4 B c = z := by
      intro z hz
      rcases hz with ((hz | hz) | (hz | hz)) | ((hz | hz) | (hz | hz))
      · exact ⟨zero 4, rfl, by rw [applyBasis4_zero]; exact hz.symm⟩
      · exact ⟨unit 0, rfl, by rw [(applyBasis4_unit B).1]; exact (solve1 B.1 z hz).symm⟩
      · exact ⟨unit 1, rfl, by rw [(applyBasis4_unit B).2.1]; exact (solve1 B.2.1 z hz).symm⟩
      · exact ⟨unit 0 ⊞ unit 1, rfl, by
          rw [applyBasis4_add, (applyBasis4_unit B).1, (applyBasis4_unit B).2.1]
          exact (solve2 B.1 B.2.1 z hz).symm⟩
      · exact ⟨unit 2, rfl, by rw [(applyBasis4_unit B).2.2.1]; exact (solve1 B.2.2.1 z hz).symm⟩
      · exact ⟨unit 0 ⊞ unit 2, rfl, by
          rw [applyBasis4_add, (applyBasis4_unit B).1, (applyBasis4_unit B).2.2.1]
          exact (solve2 B.1 B.2.2.1 z hz).symm⟩
      · exact ⟨unit 1 ⊞ unit 2, rfl, by
          rw [applyBasis4_add, (applyBasis4_unit B).2.1, (applyBasis4_unit B).2.2.1]
          exact (solve2 B.2.1 B.2.2.1 z hz).symm⟩
      · exact ⟨unit 0 ⊞ unit 1 ⊞ unit 2, rfl, by
          rw [applyBasis4_add, applyBasis4_add, (applyBasis4_unit B).1, (applyBasis4_unit B).2.1, (applyBasis4_unit B).2.2.1]
          exact (solve3 B.1 B.2.1 B.2.2.1 z hz).symm⟩
    obtain ⟨c, hc3, hce⟩ := hspan3_sub B.2.2.2 h3
    apply hneq (c ⊞ unit 3) (fun e => by have := congrFun e 3; simp [hc3, unit, zero] at this)
    rw [applyBasis4_add, hce, (applyBasis4_unit B).2.2.2, plus_self]

/-- `swap01` is NOT induced by any element of `GL(4, 2)`. -/
theorem swap01_not_in_GL4 (B : Basis4) (hB : IsBasis4 B) :
    ¬(∀ y : Word 7, induce7 B hB y = swap01 y) := by
  intro heq
  -- First, `applyBasis4 B ≠ id` (otherwise `induce7 B = id ≠ swap01`)
  have hne_id : ∃ x : Word 4, applyBasis4 B x ≠ x := by
    apply Classical.byContradiction
    intro hall
    have hid : ∀ x, applyBasis4 B x = x := fun x => Classical.byContradiction fun h => hall ⟨x, h⟩
    have hperm_id : ∀ i : Fin 15, perm15 B hB i = i := fun i =>
      label_inj (by rw [label_perm15, hid])
    have hind_id : ∀ y, induce7 B hB y = y := fun y => by
      unfold induce7 act15
      have : (fun i => psi0 y (perm15 B hB i)) = psi0 y := funext fun i => by rw [hperm_id i]
      rw [this, phi0_psi0]
    have h0 := (hind_id (unit 0)).symm.trans (heq (unit 0))
    have := congrFun h0 0
    simp [unit, swap01, swap01Idx] at this
  obtain ⟨x0, hx0⟩ := hne_id
  -- Pick a coordinate `c0 : Fin 4` where `(applyBasis4 B x0) c0 ≠ x0 c0`
  have hex_c0 : ∃ c0 : Fin 4, applyBasis4 B x0 c0 ≠ x0 c0 := by
    apply Classical.byContradiction
    intro h; apply hx0; funext c; exact Classical.byContradiction fun hc => h ⟨c, hc⟩
  obtain ⟨c0, hc0⟩ := hex_c0
  -- Define `w1 = unit c0` and `w2 = (applyBasis4 B)^T (unit c0)`, so `dot w2 u = (applyBasis4 B u) c0`.
  let w1 : Word 4 := unit c0
  let w2 : Word 4 := fun j => applyBasis4 B (unit j) c0
  have hw2_dot : ∀ u : Word 4, dot w2 u = applyBasis4 B u c0 := by
    intro u
    rw [dot_word4]
    unfold applyBasis4
    simp only [plus_apply]
    have e0 : (w2 0 && u 0) = (if u 0 then B.1 else zero 4) c0 := by
      cases u 0 <;> simp [w2, (applyBasis4_unit B).1, zero]
    have e1 : (w2 1 && u 1) = (if u 1 then B.2.1 else zero 4) c0 := by
      cases u 1 <;> simp [w2, (applyBasis4_unit B).2.1, zero]
    have e2 : (w2 2 && u 2) = (if u 2 then B.2.2.1 else zero 4) c0 := by
      cases u 2 <;> simp [w2, (applyBasis4_unit B).2.2.1, zero]
    have e3 : (w2 3 && u 3) = (if u 3 then B.2.2.2 else zero 4) c0 := by
      cases u 3 <;> simp [w2, (applyBasis4_unit B).2.2.2, zero]
    rw [e0, e1, e2, e3]
  have hw1_ne : w1 ≠ zero 4 := fun h => by
    have := congrFun h c0; simp [w1, unit, zero] at this
  have hw2_ne : w2 ≠ zero 4 := by
    intro h0
    obtain ⟨u, hu⟩ := applyBasis4_surj hB (unit c0)
    have := hw2_dot u
    rw [h0, dot_zero_left, hu] at this
    simp [unit] at this
  have hw12_ne : w1 ≠ w2 := by
    intro h
    have h1 := hw2_dot x0
    rw [← h, dot_unit] at h1
    exact hc0 h1.symm
  -- Extend `(w1, w2)` to a basis `G = (w1, w2, w3, w4)` of `Word 4`.
  have hL0 : Linear span0 := ⟨rfl, by rintro _ _ rfl rfl; exact plus_self _⟩
  have h1not0 : ¬span0 w1 := hw1_ne
  have h2not1 : ¬span1 w1 w2 := by
    rintro (h | h)
    · exact hw2_ne h
    · exact hw12_ne (by
        have := congrArg (· ⊞ w1) h
        rw [plus_assoc, plus_self, plus_zero, zero_plus] at this
        exact this.symm)
  have hL1 : Linear (span1 w1) := hL0.adjoin w1
  have hL2 : Linear (span2 w1 w2) := hL1.adjoin w2
  have hd2 : dim (span2 w1 w2) = 2 := by
    have d1 : dim (span1 w1) = 1 := by
      unfold span1; rw [dim_adjoin_of_not_mem hL0 h1not0]; unfold span0; rw [dim_zero_code]
    unfold span2; rw [dim_adjoin_of_not_mem hL1 h2not1, d1]
  have hex_w3 : ∃ w3 : Word 4, ¬span2 w1 w2 w3 := by
    have h1 := card_compl (span2 w1 w2)
    rw [card_eq_pow_dim hL2, hd2] at h1
    exact card_pos.mp (by omega)
  obtain ⟨w3, h3not2⟩ := hex_w3
  have hL3 : Linear (span3 w1 w2 w3) := hL2.adjoin w3
  have hd3 : dim (span3 w1 w2 w3) = 3 := by unfold span3; rw [dim_adjoin_of_not_mem hL2 h3not2, hd2]
  have hex_w4 : ∃ w4 : Word 4, ¬span3 w1 w2 w3 w4 := by
    have h1 := card_compl (span3 w1 w2 w3)
    rw [card_eq_pow_dim hL3, hd3] at h1
    exact card_pos.mp (by omega)
  obtain ⟨w4, h4not3⟩ := hex_w4
  let G : Basis4 := (w1, w2, w3, w4)
  have hG : IsBasis4 G := ⟨h1not0, h2not1, h3not2, h4not3⟩
  let GT (u : Word 4) : Word 4 := fun k => match k with
    | ⟨0, _⟩ => dot w1 u | ⟨1, _⟩ => dot w2 u | ⟨2, _⟩ => dot w3 u | ⟨3, _⟩ => dot w4 u
  have hGT_add : ∀ x y, GT (x ⊞ y) = GT x ⊞ GT y := fun x y => by
    funext k; rcases k with ⟨kv, hkv⟩
    match kv with
    | 0 => exact dot_add_right w1 x y | 1 => exact dot_add_right w2 x y
    | 2 => exact dot_add_right w3 x y | 3 => exact dot_add_right w4 x y
  have hGT_inj : ∀ x y, GT x = GT y → x = y := by
    suffices ∀ u, GT u = zero 4 → u = zero 4 by
      intro x y h
      have h0 := this (x ⊞ y) (by rw [hGT_add, h, plus_self])
      have := congrArg (· ⊞ y) h0
      rwa [plus_assoc, plus_self, plus_zero, zero_plus] at this
    intro u hu
    have h0 : dot u w1 = false := by rw [dot_comm]; exact congrFun hu 0
    have h1 : dot u w2 = false := by rw [dot_comm]; exact congrFun hu 1
    have h2 : dot u w3 = false := by rw [dot_comm]; exact congrFun hu 2
    have h3 : dot u w4 = false := by rw [dot_comm]; exact congrFun hu 3
    have hall : ∀ z : Word 4, dot u z = false := by
      intro z
      obtain ⟨c, rfl⟩ := applyBasis4_surj hG z
      unfold applyBasis4
      dsimp only [G]
      repeat rw [dot_add_right]
      have e0 : dot u (if c 0 then w1 else zero 4) = false := by cases c 0 <;> simp [h0]
      have e1 : dot u (if c 1 then w2 else zero 4) = false := by cases c 1 <;> simp [h1]
      have e2 : dot u (if c 2 then w3 else zero 4) = false := by cases c 2 <;> simp [h2]
      have e3 : dot u (if c 3 then w4 else zero 4) = false := by cases c 3 <;> simp [h3]
      rw [e0, e1, e2, e3]; rfl
    funext j; have := hall (unit j); rwa [dot_comm, dot_unit] at this
  let BGT : Basis4 := (GT (unit 0), GT (unit 1), GT (unit 2), GT (unit 3))
  have hBGT_app : ∀ u : Word 4, applyBasis4 BGT u = GT u := by
    intro u
    have hu : u = (if u 0 then unit 0 else zero 4) ⊞ (if u 1 then unit 1 else zero 4) ⊞
        (if u 2 then unit 2 else zero 4) ⊞ (if u 3 then unit 3 else zero 4) := by
      funext j; rcases j with ⟨jv, hjv⟩
      cases h0 : u 0 <;> cases h1 : u 1 <;> cases h2 : u 2 <;> cases h3 : u 3 <;>
        (match jv with | 0 => simp [unit, zero, h0] | 1 => simp [unit, zero, h1]
                       | 2 => simp [unit, zero, h2] | 3 => simp [unit, zero, h3])
    have hGT0 : GT (zero 4) = zero 4 := by
      have := hGT_add (zero 4) (zero 4); simpa using this
    have e0 : (if u 0 then GT (unit 0) else zero 4) = GT (if u 0 then unit 0 else zero 4) := by
      cases u 0 <;> simp [hGT0]
    have e1 : (if u 1 then GT (unit 1) else zero 4) = GT (if u 1 then unit 1 else zero 4) := by
      cases u 1 <;> simp [hGT0]
    have e2 : (if u 2 then GT (unit 2) else zero 4) = GT (if u 2 then unit 2 else zero 4) := by
      cases u 2 <;> simp [hGT0]
    have e3 : (if u 3 then GT (unit 3) else zero 4) = GT (if u 3 then unit 3 else zero 4) := by
      cases u 3 <;> simp [hGT0]
    calc applyBasis4 BGT u
        = GT (if u 0 then unit 0 else zero 4) ⊞ GT (if u 1 then unit 1 else zero 4) ⊞
          GT (if u 2 then unit 2 else zero 4) ⊞ GT (if u 3 then unit 3 else zero 4) := by
            unfold applyBasis4 BGT; rw [e0, e1, e2, e3]
      _ = GT ((if u 0 then unit 0 else zero 4) ⊞ (if u 1 then unit 1 else zero 4) ⊞
          (if u 2 then unit 2 else zero 4) ⊞ (if u 3 then unit 3 else zero 4)) := by
            repeat rw [hGT_add]
      _ = GT u := congrArg GT hu.symm
  have hBGT : IsBasis4 BGT := isBasis4_of_inj fun c h0 => by
    have hGT0 : GT (zero 4) = zero 4 := by have := hGT_add (zero 4) (zero 4); simpa using this
    exact hGT_inj c (zero 4) (by rw [← hBGT_app, h0, hGT0])
  -- Pull back `m13, m14, m23, m24` along `BGT` to get `q13, q14, q23, q24 ∈ Hamming15`.
  let q13 := act15 BGT hBGT m13
  let q14 := act15 BGT hBGT m14
  let q23 := act15 BGT hBGT m23
  let q24 := act15 BGT hBGT m24
  have hq13H : Hamming15 q13 := act15_hamming BGT hBGT (hamBasis_in_hamming ⟨2, by decide⟩)
  have hq14H : Hamming15 q14 := act15_hamming BGT hBGT (hamBasis_in_hamming ⟨4, by decide⟩)
  have hq23H : Hamming15 q23 := act15_hamming BGT hBGT (hamBasis_in_hamming ⟨5, by decide⟩)
  have hq24H : Hamming15 q24 := act15_hamming BGT hBGT (hamBasis_in_hamming ⟨3, by decide⟩)
  have hq13_val : q13 = fun i => dot w1 (label i) && dot w3 (label i) := by
    funext i; simp only [q13, act15, m13, quadMon, label_perm15, hBGT_app, GT]
  have hq14_val : q14 = fun i => dot w1 (label i) && dot w4 (label i) := by
    funext i; simp only [q14, act15, m14, quadMon, label_perm15, hBGT_app, GT]
  have hq23_val : q23 = fun i => dot w2 (label i) && dot w3 (label i) := by
    funext i; simp only [q23, act15, m23, quadMon, label_perm15, hBGT_app, GT]
  have hq24_val : q24 = fun i => dot w2 (label i) && dot w4 (label i) := by
    funext i; simp only [q24, act15, m24, quadMon, label_perm15, hBGT_app, GT]
  -- Compute `act15 B hB q13` and `act15 B hB q14`: both have factor `dot w2 (label i)`.
  let w3' : Word 4 := fun j => dot w3 (applyBasis4 B (unit j))
  let w4' : Word 4 := fun j => dot w4 (applyBasis4 B (unit j))
  have htr : ∀ (a : Word 4) (u : Word 4),
      dot a (applyBasis4 B u) = dot (fun j => dot a (applyBasis4 B (unit j))) u := by
    intro a u
    have e0 : dot a (if u 0 then B.1 else zero 4) = (dot a (applyBasis4 B (unit 0)) && u 0) := by
      cases u 0 <;> simp [(applyBasis4_unit B).1]
    have e1 : dot a (if u 1 then B.2.1 else zero 4) = (dot a (applyBasis4 B (unit 1)) && u 1) := by
      cases u 1 <;> simp [(applyBasis4_unit B).2.1]
    have e2 : dot a (if u 2 then B.2.2.1 else zero 4) = (dot a (applyBasis4 B (unit 2)) && u 2) := by
      cases u 2 <;> simp [(applyBasis4_unit B).2.2.1]
    have e3 : dot a (if u 3 then B.2.2.2 else zero 4) = (dot a (applyBasis4 B (unit 3)) && u 3) := by
      cases u 3 <;> simp [(applyBasis4_unit B).2.2.2]
    calc dot a (applyBasis4 B u)
        = (dot a (if u 0 then B.1 else zero 4) ^^ dot a (if u 1 then B.2.1 else zero 4) ^^
           dot a (if u 2 then B.2.2.1 else zero 4) ^^ dot a (if u 3 then B.2.2.2 else zero 4)) := by
            unfold applyBasis4; repeat rw [dot_add_right]
      _ = ((dot a (applyBasis4 B (unit 0)) && u 0) ^^ (dot a (applyBasis4 B (unit 1)) && u 1) ^^
           (dot a (applyBasis4 B (unit 2)) && u 2) ^^ (dot a (applyBasis4 B (unit 3)) && u 3)) := by
            rw [e0, e1, e2, e3]
      _ = dot (fun j => dot a (applyBasis4 B (unit j))) u :=
            (dot_word4 (fun j => dot a (applyBasis4 B (unit j))) u).symm
  have ha13 : act15 B hB q13 = fun i => dot w2 (label i) && dot w3' (label i) := by
    funext i
    dsimp only [act15]
    rw [hq13_val]
    dsimp only
    rw [label_perm15]
    have h1 : dot w1 (applyBasis4 B (label i)) = dot w2 (label i) := by
      dsimp only [w1]; rw [dot_unit, ← hw2_dot]
    rw [h1, htr w3]
  have ha14 : act15 B hB q14 = fun i => dot w2 (label i) && dot w4' (label i) := by
    funext i
    dsimp only [act15]
    rw [hq14_val]
    dsimp only
    rw [label_perm15]
    have h1 : dot w1 (applyBasis4 B (label i)) = dot w2 (label i) := by
      dsimp only [w1]; rw [dot_unit, ← hw2_dot]
    rw [h1, htr w4]
  -- All 4 dot products of `act15 B q13` and `act15 B q14` with `q23` and `q24` are `false`.
  have hd_a13_24 : dot (act15 B hB q13) q24 = false := by
    rw [ha13, hq24_val]; exact quad_orth_common w2 w4 w3'
  have hd_a13_23 : dot (act15 B hB q13) q23 = false := by
    rw [ha13, hq23_val]; exact quad_orth_common w2 w3 w3'
  have hd_a14_24 : dot (act15 B hB q14) q24 = false := by
    rw [ha14, hq24_val]; exact quad_orth_common w2 w4 w4'
  have hd_a14_23 : dot (act15 B hB q14) q23 = false := by
    rw [ha14, hq23_val]; exact quad_orth_common w2 w3 w4'
  -- Meanwhile the dot products of `q13, q14` with `q23, q24` are `true, false, false, true`.
  have hd_13_24 : dot q13 q24 = true := by
    rw [act15_dot]; exact hamBasis_dot ⟨2, by decide⟩ ⟨3, by decide⟩
  have hd_13_23 : dot q13 q23 = false := by
    rw [act15_dot]; exact hamBasis_dot ⟨2, by decide⟩ ⟨5, by decide⟩
  have hd_14_24 : dot q14 q24 = false := by
    rw [act15_dot]; exact hamBasis_dot ⟨4, by decide⟩ ⟨3, by decide⟩
  have hd_14_23 : dot q14 q23 = true := by
    rw [act15_dot]; exact hamBasis_dot ⟨4, by decide⟩ ⟨5, by decide⟩
  -- Compare `d13 = phi0 (act15 B q13 ⊞ q13)` and `d14 = phi0 (act15 B q14 ⊞ q14)`.
  let d13 := swap01 (phi0 q13) ⊞ phi0 q13
  let d14 := swap01 (phi0 q14) ⊞ phi0 q14
  have hd13_eq : d13 = phi0 (act15 B hB q13 ⊞ q13) := by
    rw [phi0_add, ← induce7_comm B hB hq13H, heq]
  have hd14_eq : d14 = phi0 (act15 B hB q14 ⊞ q14) := by
    rw [phi0_add, ← induce7_comm B hB hq14H, heq]
  -- Every `swap01 z ⊞ z` is either `zero 7` or `unit 0 ⊞ unit 1`.
  have hswap_diff : ∀ z : Word 7, swap01 z ⊞ z = zero 7 ∨ swap01 z ⊞ z = unit 0 ⊞ unit 1 := by
    intro z
    cases h0 : z 0 <;> cases h1 : z 1
    · left; funext j; rcases j with ⟨jv, hjv⟩
      match jv with | 0 => simp [swap01, swap01Idx, h0, h1, zero]
                    | 1 => simp [swap01, swap01Idx, h0, h1, zero]
                    | 2 => simp [swap01, swap01Idx, zero]
                    | 3 => simp [swap01, swap01Idx, zero]
                    | 4 => simp [swap01, swap01Idx, zero]
                    | 5 => simp [swap01, swap01Idx, zero]
                    | 6 => simp [swap01, swap01Idx, zero]
    · right; funext j; rcases j with ⟨jv, hjv⟩
      match jv with | 0 => simp [swap01, swap01Idx, h0, h1, unit]
                    | 1 => simp [swap01, swap01Idx, h0, h1, unit]
                    | 2 => simp [swap01, swap01Idx, unit]
                    | 3 => simp [swap01, swap01Idx, unit]
                    | 4 => simp [swap01, swap01Idx, unit]
                    | 5 => simp [swap01, swap01Idx, unit]
                    | 6 => simp [swap01, swap01Idx, unit]
    · right; funext j; rcases j with ⟨jv, hjv⟩
      match jv with | 0 => simp [swap01, swap01Idx, h0, h1, unit]
                    | 1 => simp [swap01, swap01Idx, h0, h1, unit]
                    | 2 => simp [swap01, swap01Idx, unit]
                    | 3 => simp [swap01, swap01Idx, unit]
                    | 4 => simp [swap01, swap01Idx, unit]
                    | 5 => simp [swap01, swap01Idx, unit]
                    | 6 => simp [swap01, swap01Idx, unit]
    · left; funext j; rcases j with ⟨jv, hjv⟩
      match jv with | 0 => simp [swap01, swap01Idx, h0, h1, zero]
                    | 1 => simp [swap01, swap01Idx, h0, h1, zero]
                    | 2 => simp [swap01, swap01Idx, zero]
                    | 3 => simp [swap01, swap01Idx, zero]
                    | 4 => simp [swap01, swap01Idx, zero]
                    | 5 => simp [swap01, swap01Idx, zero]
                    | 6 => simp [swap01, swap01Idx, zero]
  -- Compute the 4 dot products of `d13, d14` with `phi0 q24, phi0 q23`.
  have hp1 : dot d13 (phi0 q24) = true := by
    rw [hd13_eq, phi0_dot (linear_hamming15.add_mem (act15_hamming B hB hq13H) hq13H) hq24H,
      dot_add, hd_a13_24, hd_13_24]; rfl
  have hp2 : dot d14 (phi0 q24) = false := by
    rw [hd14_eq, phi0_dot (linear_hamming15.add_mem (act15_hamming B hB hq14H) hq14H) hq24H,
      dot_add, hd_a14_24, hd_14_24]; rfl
  have hp3 : dot d14 (phi0 q23) = true := by
    rw [hd14_eq, phi0_dot (linear_hamming15.add_mem (act15_hamming B hB hq14H) hq14H) hq23H,
      dot_add, hd_a14_23, hd_14_23]; rfl
  rcases hswap_diff (phi0 q13) with h13 | h13 <;> rcases hswap_diff (phi0 q14) with h14 | h14
  · rw [show d13 = zero 7 from h13, dot_zero_left] at hp1; exact Bool.noConfusion hp1
  · rw [show d13 = zero 7 from h13, dot_zero_left] at hp1; exact Bool.noConfusion hp1
  · rw [show d14 = zero 7 from h14, dot_zero_left] at hp3; exact Bool.noConfusion hp3
  · have hsame : d13 = d14 := h13.trans h14.symm
    rw [hsame, hp2] at hp1; exact Bool.noConfusion hp1

/-! ### Full classification of `Isometry7` and uniqueness of the Golay graph -/

/-- Composition of two `GL(4, 2)` bases: `applyBasis4 (compBasis4 B₁ B₂) = applyBasis4 B₁ ∘ applyBasis4 B₂`. -/
def compBasis4 (B₁ B₂ : Basis4) : Basis4 :=
  (applyBasis4 B₁ B₂.1, applyBasis4 B₁ B₂.2.1, applyBasis4 B₁ B₂.2.2.1, applyBasis4 B₁ B₂.2.2.2)

theorem applyBasis4_comp (B₁ B₂ : Basis4) (u : Word 4) :
    applyBasis4 (compBasis4 B₁ B₂) u = applyBasis4 B₁ (applyBasis4 B₂ u) := by
  have e0 : (if u 0 then applyBasis4 B₁ B₂.1 else zero 4) = applyBasis4 B₁ (if u 0 then B₂.1 else zero 4) := by
    cases u 0 <;> simp [applyBasis4_zero]
  have e1 : (if u 1 then applyBasis4 B₁ B₂.2.1 else zero 4) = applyBasis4 B₁ (if u 1 then B₂.2.1 else zero 4) := by
    cases u 1 <;> simp [applyBasis4_zero]
  have e2 : (if u 2 then applyBasis4 B₁ B₂.2.2.1 else zero 4) = applyBasis4 B₁ (if u 2 then B₂.2.2.1 else zero 4) := by
    cases u 2 <;> simp [applyBasis4_zero]
  have e3 : (if u 3 then applyBasis4 B₁ B₂.2.2.2 else zero 4) = applyBasis4 B₁ (if u 3 then B₂.2.2.2 else zero 4) := by
    cases u 3 <;> simp [applyBasis4_zero]
  calc applyBasis4 (compBasis4 B₁ B₂) u
      = (if u 0 then applyBasis4 B₁ B₂.1 else zero 4) ⊞
        (if u 1 then applyBasis4 B₁ B₂.2.1 else zero 4) ⊞
        (if u 2 then applyBasis4 B₁ B₂.2.2.1 else zero 4) ⊞
        (if u 3 then applyBasis4 B₁ B₂.2.2.2 else zero 4) := rfl
    _ = applyBasis4 B₁ (if u 0 then B₂.1 else zero 4) ⊞
        applyBasis4 B₁ (if u 1 then B₂.2.1 else zero 4) ⊞
        applyBasis4 B₁ (if u 2 then B₂.2.2.1 else zero 4) ⊞
        applyBasis4 B₁ (if u 3 then B₂.2.2.2 else zero 4) := by rw [e0, e1, e2, e3]
    _ = applyBasis4 B₁ ((if u 0 then B₂.1 else zero 4) ⊞
        (if u 1 then B₂.2.1 else zero 4) ⊞
        (if u 2 then B₂.2.2.1 else zero 4) ⊞
        (if u 3 then B₂.2.2.2 else zero 4)) := by repeat rw [← applyBasis4_add]
    _ = applyBasis4 B₁ (applyBasis4 B₂ u) := rfl

/-- Inverse basis of `B ∈ GL(4, 2)`. -/
def invBasis4 (B : Basis4) (hB : IsBasis4 B) : Basis4 :=
  (Classical.choose (applyBasis4_surj hB (unit 0)),
   Classical.choose (applyBasis4_surj hB (unit 1)),
   Classical.choose (applyBasis4_surj hB (unit 2)),
   Classical.choose (applyBasis4_surj hB (unit 3)))

theorem applyBasis4_inv_right (B : Basis4) (hB : IsBasis4 B) (u : Word 4) :
    applyBasis4 B (applyBasis4 (invBasis4 B hB) u) = u := by
  rw [← applyBasis4_comp]
  unfold compBasis4 invBasis4
  have e0 : applyBasis4 B (Classical.choose (applyBasis4_surj hB (unit 0))) = unit 0 :=
    Classical.choose_spec (applyBasis4_surj hB (unit 0))
  have e1 : applyBasis4 B (Classical.choose (applyBasis4_surj hB (unit 1))) = unit 1 :=
    Classical.choose_spec (applyBasis4_surj hB (unit 1))
  have e2 : applyBasis4 B (Classical.choose (applyBasis4_surj hB (unit 2))) = unit 2 :=
    Classical.choose_spec (applyBasis4_surj hB (unit 2))
  have e3 : applyBasis4 B (Classical.choose (applyBasis4_surj hB (unit 3))) = unit 3 :=
    Classical.choose_spec (applyBasis4_surj hB (unit 3))
  rw [e0, e1, e2, e3]
  funext j; rcases j with ⟨jv, hjv⟩
  unfold applyBasis4
  cases h0 : u 0 <;> cases h1 : u 1 <;> cases h2 : u 2 <;> cases h3 : u 3 <;>
    (match jv with | 0 => simp [unit, zero, h0] | 1 => simp [unit, zero, h1]
                   | 2 => simp [unit, zero, h2] | 3 => simp [unit, zero, h3])

theorem isBasis4_comp {B₁ B₂ : Basis4} (h₁ : IsBasis4 B₁) (h₂ : IsBasis4 B₂) :
    IsBasis4 (compBasis4 B₁ B₂) :=
  isBasis4_of_inj fun c h0 => by
    rw [applyBasis4_comp] at h0
    exact applyBasis4_inj h₂ ((applyBasis4_inj h₁ (h0.trans (applyBasis4_zero B₁).symm)).trans (applyBasis4_zero B₂).symm)

theorem isBasis4_inv {B : Basis4} (hB : IsBasis4 B) : IsBasis4 (invBasis4 B hB) :=
  isBasis4_of_inj fun c h0 => by
    have := congrArg (applyBasis4 B) h0
    rwa [applyBasis4_inv_right, applyBasis4_zero] at this

theorem induce7_comp (B₁ B₂ : Basis4) (h₁ : IsBasis4 B₁) (h₂ : IsBasis4 B₂) (y : Word 7) :
    induce7 (compBasis4 B₁ B₂) (isBasis4_comp h₁ h₂) y = induce7 B₂ h₂ (induce7 B₁ h₁ y) := by
  have hact : ∀ v, act15 (compBasis4 B₁ B₂) (isBasis4_comp h₁ h₂) v =
      act15 B₂ h₂ (act15 B₁ h₁ v) := by
    intro v; funext i
    unfold act15
    congr 1
    apply label_inj
    rw [label_perm15, label_perm15, label_perm15, applyBasis4_comp]
  unfold induce7
  rw [hact, ← induce7_comm B₂ h₂ (act15_hamming B₁ h₁ (psi0_mem_hamming y))]
  rfl

/-- Every weight-mod-4 isometry `f : Word 7 → Word 7` is either `induce7 B` or `swap01 ∘ induce7 B`. -/
theorem isometry7_classification {f : Word 7 → Word 7} (hf : Isometry7 f) :
    ∃ (B : Basis4) (hB : IsBasis4 B),
      (∀ y, f y = induce7 B hB y) ∨ (∀ y, f y = swap01 (induce7 B hB y)) := by
  let g1 : Basis4 → HypTuple := fun B =>
    if hB : IsBasis4 B then hypTuple (induce7 B hB) else (zero 7, zero 7, zero 7, zero 7, zero 7, zero 7)
  let g2 : Basis4 → HypTuple := fun B =>
    if hB : IsBasis4 B then hypTuple (fun y => swap01 (induce7 B hB y))
    else (zero 7, zero 7, zero 7, zero 7, zero 7, zero 7)
  let combined := allBases4.map g1 ++ allBases4.map g2
  have hnd1 : (allBases4.map g1).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem (fun ha hb hne he => hne ?_) nodup_allBases4
    have hA := (mem_allBases4 _).mp ha
    have hB := (mem_allBases4 _).mp hb
    simp only [g1, dif_pos hA, dif_pos hB] at he
    exact induce7_faithful hA hB he
  have hnd2 : (allBases4.map g2).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem (fun ha hb hne he => hne ?_) nodup_allBases4
    have hA := (mem_allBases4 _).mp ha
    have hB := (mem_allBases4 _).mp hb
    simp only [g2, dif_pos hA, dif_pos hB] at he
    have hfn := (swap01_isometry.comp (induce7_isometry _ hA)).ext_of_hypTuple
      (swap01_isometry.comp (induce7_isometry _ hB)) he
    have hfn' : ∀ y, induce7 _ hA y = induce7 _ hB y := fun y => by
      have := congrArg swap01 (hfn y); simpa [swap01_invol] using this
    exact induce7_faithful hA hB (by simp [hypTuple, hfn'])
  have hdisj : ∀ x ∈ allBases4.map g1, ∀ y ∈ allBases4.map g2, x ≠ y := by
    intro x hx y hy heq
    subst heq
    obtain ⟨B₁, hB₁m, rfl⟩ := List.mem_map.mp hx
    obtain ⟨B₂, hB₂m, h2eq⟩ := List.mem_map.mp hy
    have h₁ := (mem_allBases4 B₁).mp hB₁m
    have h₂ := (mem_allBases4 B₂).mp hB₂m
    simp only [g1, g2, dif_pos h₁, dif_pos h₂] at h2eq
    have hfn := (swap01_isometry.comp (induce7_isometry B₂ h₂)).ext_of_hypTuple
      (induce7_isometry B₁ h₁) h2eq
    -- Compose on the right with `invBasis4 B₂ h₂` to get `induce7 (B₁ ∘ B₂⁻¹) = swap01`.
    let B₃ := compBasis4 B₁ (invBasis4 B₂ h₂)
    have h₃ := isBasis4_comp h₁ (isBasis4_inv h₂)
    apply swap01_not_in_GL4 B₃ h₃
    intro z
    have hcomp := induce7_comp B₁ (invBasis4 B₂ h₂) h₁ (isBasis4_inv h₂) z
    -- Compose with the inverse second basis to realize the transposition.
    exfalso
    let B₄ := compBasis4 (invBasis4 B₂ h₂) B₁
    have h₄ := isBasis4_comp (isBasis4_inv h₂) h₁
    apply swap01_not_in_GL4 B₄ h₄
    intro w
    rw [induce7_comp (invBasis4 B₂ h₂) B₁ (isBasis4_inv h₂) h₁ w]
    rw [← hfn (induce7 (invBasis4 B₂ h₂) (isBasis4_inv h₂) w)]
    rw [← induce7_comp (invBasis4 B₂ h₂) B₂ (isBasis4_inv h₂) h₂ w]
    have hact_id : ∀ v, act15 (compBasis4 (invBasis4 B₂ h₂) B₂) (isBasis4_comp (isBasis4_inv h₂) h₂) v = v := by
      intro v; funext i; unfold act15; congr 1; apply label_inj
      rw [label_perm15, applyBasis4_comp]
      -- `applyBasis4 (invBasis4 B₂ h₂) (applyBasis4 B₂ u) = u`
      apply applyBasis4_inj h₂
      rw [applyBasis4_inv_right]
    unfold induce7; rw [hact_id, phi0_psi0]
  have hnd : combined.Nodup := List.nodup_append.mpr ⟨hnd1, hnd2, hdisj⟩
  have hsub : ∀ t ∈ combined, t ∈ allHypBases := by
    intro t ht
    rw [mem_allHypBases]
    rcases List.mem_append.mp ht with h1 | h2
    · obtain ⟨B, hBm, rfl⟩ := List.mem_map.mp h1
      have hB := (mem_allBases4 B).mp hBm
      simp only [g1, dif_pos hB]
      exact (induce7_isometry B hB).hypTuple_isHypBasis
    · obtain ⟨B, hBm, rfl⟩ := List.mem_map.mp h2
      have hB := (mem_allBases4 B).mp hBm
      simp only [g2, dif_pos hB]
      exact (swap01_isometry.comp (induce7_isometry B hB)).hypTuple_isHypBasis
  have hlen : combined.length = allHypBases.length := by
    simp only [combined, List.length_append, List.length_map, length_allBases4, length_allHypBases]
  have hmem := list_mem_of_nodup_subset_length hnd hsub hlen (hypTuple f)
    ((mem_allHypBases _).mpr hf.hypTuple_isHypBasis)
  rcases List.mem_append.mp hmem with h1 | h2
  · obtain ⟨B, hBm, heq⟩ := List.mem_map.mp h1
    have hB := (mem_allBases4 B).mp hBm
    simp only [g1, dif_pos hB] at heq
    exact ⟨B, hB, Or.inl (hf.ext_of_hypTuple (induce7_isometry B hB) heq.symm)⟩
  · obtain ⟨B, hBm, heq⟩ := List.mem_map.mp h2
    have hB := (mem_allBases4 B).mp hBm
    simp only [g2, dif_pos hB] at heq
    exact ⟨B, hB, Or.inr (hf.ext_of_hypTuple (swap01_isometry.comp (induce7_isometry B hB)) heq.symm)⟩

/-- Any graph `{(v, φ v) | Hamming15 v}` of a weight-mod-4 linear map `φ : Hamming15 → Word 7`
vanishing on `Simplex4` is equivalent to `Golay22` via a coordinate permutation preserving the
15+7 block split. -/
theorem graph_equiv_golay22 {φ : Word 15 → Word 7}
    (hadd : ∀ u v, Hamming15 u → Hamming15 v → φ (u ⊞ v) = φ u ⊞ φ v)
    (hker : ∀ u, Simplex4 u → φ u = zero 7)
    (hwt : ∀ v, Hamming15 v → weight (φ v) % 4 = weight v % 4) :
    ∃ (σ σ_inv : Fin 15 → Fin 15) (τ τ_inv : Fin 7 → Fin 7),
      (∀ i, σ_inv (σ i) = i) ∧ (∀ i, σ (σ_inv i) = i) ∧
      (∀ j, τ_inv (τ j) = j) ∧ (∀ j, τ (τ_inv j) = j) ∧
      (∀ v : Word 15, Hamming15 v ↔ Hamming15 (fun i => v (σ_inv i))) ∧
      (∀ v : Word 15, Hamming15 v →
        (fun j => φ v (τ_inv j)) = phi0 (fun i => v (σ_inv i))) := by
  -- Define `f : Word 7 → Word 7 := fun y => φ (psi0 y)`.
  let f : Word 7 → Word 7 := fun y => φ (psi0 y)
  have hf : Isometry7 f := by
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · dsimp only [f]; rw [psi0_add, hadd _ _ (psi0_mem_hamming x) (psi0_mem_hamming y)]
    · dsimp only [f]; rw [hwt _ (psi0_mem_hamming x), ← phi0_weight_mod4 (psi0_mem_hamming x), phi0_psi0]
  have hf_phi0 : ∀ v, Hamming15 v → φ v = f (phi0 v) := by
    intro v hv
    have hs : Simplex4 (v ⊞ psi0 (phi0 v)) :=
      (phi0_ker_iff (linear_hamming15.add_mem hv (psi0_mem_hamming _))).mp
        (by rw [phi0_add, phi0_psi0, plus_self])
    have h0 := hker _ hs
    rw [hadd v (psi0 (phi0 v)) hv (psi0_mem_hamming _)] at h0
    have := congrArg (· ⊞ φ (psi0 (phi0 v))) h0
    rwa [plus_assoc, plus_self, plus_zero, zero_plus] at this
  obtain ⟨B, hB, hcase⟩ := isometry7_classification hf
  have hham_iff : ∀ v : Word 15, Hamming15 v ↔ Hamming15 (act15 B hB v) := by
    intro v
    constructor
    · exact act15_hamming B hB
    · intro hact
      have heq : v = act15 (invBasis4 B hB) (isBasis4_inv hB) (act15 B hB v) := by
        funext i; unfold act15; congr 1; apply label_inj
        rw [label_perm15, label_perm15, applyBasis4_inv_right]
      rw [heq]; exact act15_hamming _ (isBasis4_inv hB) hact
  rcases hcase with h_id | h_sw
  · refine ⟨perm15Inv B hB, perm15 B hB, id, id,
      perm15_inv_right B hB, perm15_inv_left B hB, fun _ => rfl, fun _ => rfl,
      hham_iff, fun v hv => ?_⟩
    change φ v = phi0 (act15 B hB v)
    rw [hf_phi0 v hv, h_id (phi0 v), induce7_comm B hB hv]
  · refine ⟨perm15Inv B hB, perm15 B hB, swap01Idx, swap01Idx,
      perm15_inv_right B hB, perm15_inv_left B hB, swap01Idx_invol, swap01Idx_invol,
      hham_iff, fun v hv => ?_⟩
    change swap01 (φ v) = phi0 (act15 B hB v)
    rw [hf_phi0 v hv, h_sw (phi0 v), swap01_invol, induce7_comm B hB hv]

end
end FJ.BinaryShadows