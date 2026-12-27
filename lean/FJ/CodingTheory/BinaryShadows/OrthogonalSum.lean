import FJ.CodingTheory.BinaryShadows.OrthogonalPerm

/-!
Length-four repetition summands. The unique nonzero coset of the dual is
odd, whereas the shadow is even. This distinction separates the two
equality classifications.
-/
namespace FJ.BinaryShadows

open Classical
noncomputable section

variable {n m : Nat} {C : Code n} {D : Code m}

/-- The binary length-four repetition code. -/
def Rep4 : Code 4 := fun y => y = zero 4 ∨ y = one 4

namespace Rep4

def base (x : Word (n + 4)) : Word n := fun i => x (Fin.castAdd 4 i)
def last (x : Word (n + 4)) : Word 4 := fun j => x (Fin.natAdd n j)
def join (v : Word n) (y : Word 4) : Word (n + 4) :=
  Fin.addCases (motive := fun _ => Bool) v y

@[simp] theorem base_join (v : Word n) (y : Word 4) : base (join v y) = v :=
  by funext i; simp [base, join, Fin.addCases_left]

@[simp] theorem last_join (v : Word n) (y : Word 4) : last (join v y) = y :=
  by funext j; simp [last, join, Fin.addCases_right]

@[simp] theorem join_eta (x : Word (n + 4)) : join (base x) (last x) = x := by
  funext i
  cases i using Fin.addCases
  · exact Fin.addCases_left _
  · exact Fin.addCases_right _

theorem join_add (v w : Word n) (y z : Word 4) :
    join v y ⊞ join w z = join (v ⊞ w) (y ⊞ z) := by
  funext i
  cases i using Fin.addCases <;> simp [join, Fin.addCases_left, Fin.addCases_right]

private theorem range_add (a b : Nat) : List.finRange (a + b) =
    (List.finRange a).map (Fin.castAdd b) ++ (List.finRange b).map (Fin.natAdd a) := by
  induction b with
  | zero =>
    rw [show List.finRange 0 = [] from rfl, List.map_nil, List.append_nil]
    exact (List.map_id _).symm
  | succ b ih =>
    change List.finRange (a + b + 1) = _
    rw [List.finRange_succ_last, ih, List.finRange_succ_last,
      List.map_append, List.map_append, List.map_map, List.map_map, List.map_map, List.append_assoc]
    rfl

private theorem size_add (p : Fin (n + m) → Prop) :
    size p = size (fun i => p (Fin.castAdd m i)) + size (fun j => p (Fin.natAdd n j)) := by
  simp only [size, indices, ← List.countP_eq_length_filter, range_add n m,
    List.countP_append, List.countP_map, Function.comp_def]

theorem weight_parts (x : Word (n + 4)) : weight x = weight (base x) + weight (last x) :=
  size_add _

theorem dot_parts (x y : Word (n + 4)) :
    dot x y = (dot (base x) (base y) ^^ dot (last x) (last y)) := by
  unfold dot base last
  rw [size_add]
  cases ha : decide (size (fun i => x (Fin.castAdd 4 i) = true ∧ y (Fin.castAdd 4 i) = true)
      % 2 = 1) <;>
    cases hb : decide (size (fun j => x (Fin.natAdd n j) = true ∧ y (Fin.natAdd n j) = true)
      % 2 = 1) <;>
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at ha hb <;>
    (first | exact decide_eq_true (by omega) | exact decide_eq_false (by omega))

@[simp] theorem weight_join (v : Word n) (y : Word 4) :
    weight (join v y) = weight v + weight y := by
  rw [weight_parts, base_join, last_join]

@[simp] theorem dot_join (v w : Word n) (y z : Word 4) :
    dot (join v y) (join w z) = (dot v w ^^ dot y z) := by
  rw [dot_parts, base_join, base_join, last_join, last_join]

theorem weight_one : weight (one 4) = 4 := by simpa [weight, one] using (size_all (n := 4))

private theorem dot_one (y : Word 4) : dot y (one 4) = decide (weight y % 2 = 1) := by
  unfold dot weight
  rw [size_eq (q := fun i => y i = true) (by simp [one])]

theorem perp_iff (y : Word 4) : perp Rep4 y ↔ weight y % 2 = 0 := by
  constructor
  · intro h
    have := h _ (Or.inr rfl)
    rw [dot_one, decide_eq_false_iff_not] at this
    omega
  · intro h z hz
    rcases hz with rfl | rfl
    · exact dot_zero_right _
    · simp [dot_one, h]

theorem orthogonal : SelfOrthogonal Rep4 where
  zero_mem := Or.inl rfl
  add_mem := by
    rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp [Rep4]
  sub := by
    rintro _ (rfl | rfl) <;> simp [perp_iff, weight_one]

theorem shadow_iff (y : Word 4) : Shadow Rep4 y ↔ weight y % 2 = 0 := by
  rw [← perp_iff]
  have he : ∀ c, Rep4 c → decide (weight c / 2 % 2 = 1) = false := by
    rintro _ (rfl | rfl) <;> simp [weight_one]
  exact ⟨fun h z hz => (h z hz).trans (he z hz), fun h z hz => (h z hz).trans (he z hz).symm⟩

theorem leader_iff (y : Word 4) : DualLeader Rep4 y ↔ weight y ≤ 1 := by
  constructor
  · intro hy
    rcases Nat.mod_two_eq_zero_or_one (weight y) with even | odd
    · have h := hy y ((perp_iff y).mpr even)
      rw [plus_self, weight_zero] at h
      omega
    · have hp : perp Rep4 (y ⊞ unit 0) := by
        rw [perp_iff, weight_add_mod2, weight_unit]
        omega
      simpa only [← plus_assoc, plus_self, zero_plus, weight_unit] using hy _ hp
  · intro hy v hv
    have := (perp_iff v).mp hv
    have := weight_add_mod2 y v
    omega

end Rep4

open Rep4

/-- Direct sum with one copy of the length-four repetition code. -/
def withRep4 (C : Code n) : Code (n + 4) :=
  fun x => C (base x) ∧ Rep4 (last x)

/-- A sum of `k` shorter Golay codes followed by `b` repetition blocks. -/
def GolayRepSum (k : Nat) : (b : Nat) → Code (22 * k + 4 * b)
  | 0 => GolaySum k
  | b + 1 => withRep4 (GolayRepSum k b)

/-- Shadow on the Golay positions and odd parity on each repetition block. -/
def GolayRepCoset (k : Nat) : (b : Nat) → Code (22 * k + 4 * b)
  | 0 => Shadow (GolaySum k)
  | b + 1 => fun x => GolayRepCoset k b (base x) ∧ weight (last x) % 2 = 1

@[simp] theorem withRep4_join (v : Word n) (y : Word 4) :
    withRep4 C (join v y) ↔ C v ∧ Rep4 y := by simp [withRep4]

theorem Linear.withRep4 (h : Linear C) : Linear (BinaryShadows.withRep4 C) where
  zero_mem := ⟨h.zero_mem, Rep4.orthogonal.zero_mem⟩
  add_mem hx hy := ⟨h.add_mem hx.1 hy.1, Rep4.orthogonal.add_mem hx.2 hy.2⟩

theorem withRep4_perp_iff (h : Linear C) (x : Word (n + 4)) :
    perp (withRep4 C) x ↔ perp C (base x) ∧ perp Rep4 (last x) := by
  constructor
  · intro hx
    constructor
    · intro v hv
      have hh := hx _ (withRep4_join v (zero 4) |>.mpr ⟨hv, Or.inl rfl⟩)
      simpa only [dot_parts x, base_join, last_join, dot_zero_right, Bool.xor_false] using hh
    · intro y hy
      have hh := hx _ (withRep4_join (zero n) y |>.mpr ⟨h.zero_mem, hy⟩)
      simpa only [dot_parts x, base_join, last_join, dot_zero_right, Bool.false_xor] using hh
  · rintro ⟨hv, hy⟩ z hz
    rw [dot_parts, hv _ hz.1, hy _ hz.2, Bool.false_xor]

theorem withRep4_orthogonal_iff : SelfOrthogonal (withRep4 C) ↔ SelfOrthogonal C := by
  constructor
  · intro h
    have hc : ∀ v, C v → withRep4 C (join v (zero 4)) := fun v hv =>
      (withRep4_join _ _).mpr ⟨hv, Or.inl rfl⟩
    refine ⟨⟨h.zero_mem.1, ?_⟩, ?_⟩
    · intro v w hv hw
      have hh := h.add_mem (hc v hv) (hc w hw)
      rw [join_add, withRep4_join] at hh
      exact hh.1
    · intro v hv w hw
      simpa using h.sub (hc v hv) _ (hc w hw)
  · intro h
    refine ⟨h.linear.withRep4, ?_⟩
    intro x hx
    exact (withRep4_perp_iff h.linear x).mpr ⟨h.sub hx.1, Rep4.orthogonal.sub hx.2⟩

theorem withRep4_reduced_iff :
    (∀ x, withRep4 C x → weight x ≠ 2) ↔ (∀ v, C v → weight v ≠ 2) := by
  constructor
  · intro red v hv
    have hh := red _ ((withRep4_join v (zero 4)).mpr ⟨hv, Or.inl rfl⟩)
    simpa using hh
  · intro red x hx
    rw [weight_parts]
    have hr := red (base x) hx.1
    rcases hx.2 with hz | ho
    · rw [hz, weight_zero, Nat.add_zero]
      exact hr
    · rw [ho, Rep4.weight_one]
      omega

theorem withRep4_dim (h : Linear C) : dim (withRep4 C) = dim C + 1 := by
  let i := Fin.natAdd n (0 : Fin 4)
  have he : withRep4 C (join (zero n) (one 4)) :=
    (withRep4_join _ _).mpr ⟨h.zero_mem, Or.inr rfl⟩
  have hi : join (zero n) (one 4) i = true := by
    change last (join _ _) 0 = true
    rw [last_join]
    rfl
  rw [dim_cut_active h.withRep4 he hi]
  congr 1
  apply dim_unique (h.withRep4.cut [i])
  rw [← card_eq_pow_dim h]
  apply card_biject base (fun v => join v (zero 4))
  · exact fun _ hx => hx.1.1
  · intro v hv
    refine ⟨(withRep4_join _ _).mpr ⟨hv, Or.inl rfl⟩, ?_⟩
    intro j hj
    have hji := List.mem_singleton.mp hj
    subst j
    change last (join _ _) 0 = false
    rw [last_join]
    rfl
  · intro x hx
    have hz : last x = zero 4 := by
      rcases hx.1.2 with hz | ho
      · exact hz
      · have hb : last x 0 = false := hx.2 i (by simp)
        rw [ho] at hb
        exact Bool.noConfusion hb
    rw [← hz, join_eta]
  · exact fun _ _ => base_join _ _

theorem withRep4_defect (h : SelfOrthogonal C) : defect (withRep4 C) = defect C + 2 := by
  have := h.two_mul_dim_le
  unfold defect
  rw [withRep4_dim h.linear]
  omega

theorem withRep4_shadow_iff (h : Linear C) (x : Word (n + 4)) :
    Shadow (withRep4 C) x ↔ Shadow C (base x) ∧ weight (last x) % 2 = 0 := by
  rw [← Rep4.shadow_iff]
  constructor
  · intro hx
    constructor
    · intro v hv
      have hh := hx _ ((withRep4_join v (zero 4)).mpr ⟨hv, Or.inl rfl⟩)
      rw [dot_parts, base_join, last_join, dot_zero_right, Bool.xor_false,
        weight_join, weight_zero, Nat.add_zero] at hh
      exact hh
    · intro y hy
      have hh := hx _ ((withRep4_join (zero n) y).mpr ⟨h.zero_mem, hy⟩)
      rw [dot_parts, base_join, last_join, dot_zero_right, Bool.false_xor,
        weight_join, weight_zero, Nat.zero_add] at hh
      exact hh
  · rintro ⟨hv, hy⟩ z hz
    rw [dot_parts, hv _ hz.1, hy _ hz.2, weight_parts z]
    rcases hz.2 with he | he
    · rw [he, weight_zero, Nat.add_zero]
      exact Bool.xor_false _
    · rw [he, Rep4.weight_one]
      rw [show decide (4 / 2 % 2 = 1) = false from rfl, Bool.xor_false]
      congr 2
      omega

theorem withRep4_leader_iff (h : Linear C) (x : Word (n + 4)) :
    DualLeader (withRep4 C) x ↔ DualLeader C (base x) ∧ weight (last x) ≤ 1 := by
  rw [← Rep4.leader_iff]
  have hw (v : Word n) (y : Word 4) : weight (x ⊞ join v y) =
      weight (base x ⊞ v) + weight (last x ⊞ y) := by
    rw [← join_eta x, join_add, weight_join, join_eta]
  constructor
  · intro hx
    constructor
    · intro v hv
      have hp : perp (withRep4 C) (join v (zero 4)) := by
        rw [withRep4_perp_iff h, base_join, last_join]
        exact ⟨hv, (Linear.perp Rep4).zero_mem⟩
      have hl := hx _ hp
      rw [hw, plus_zero, weight_parts x] at hl
      omega
    · intro y hy
      have hp : perp (withRep4 C) (join (zero n) y) := by
        rw [withRep4_perp_iff h, base_join, last_join]
        exact ⟨(Linear.perp C).zero_mem, hy⟩
      have hl := hx _ hp
      rw [hw, plus_zero, weight_parts x] at hl
      omega
  · rintro ⟨hv, hy⟩ z hz
    obtain ⟨hp, hq⟩ := (withRep4_perp_iff h z).mp hz
    rw [weight_parts x, ← join_eta z, hw]
    exact Nat.add_le_add (hv _ hp) (hy _ hq)

namespace CodePerm

private def extendFour (f : Fin n → Fin m) : Fin (n + 4) → Fin (m + 4) :=
  Fin.addCases (motive := fun _ => Fin (m + 4)) (fun i => Fin.castAdd 4 (f i)) (Fin.natAdd m)

private theorem extendFour_inv (f : Fin n → Fin m) (g : Fin m → Fin n)
    (gf : ∀ i, g (f i) = i) (i : Fin (n + 4)) :
    extendFour g (extendFour f i) = i := by
  cases i using Fin.addCases <;> simp [extendFour, Fin.addCases_left, Fin.addCases_right, gf]

/-- Extend a coordinate permutation by the identity on the last block. -/
def appendRep4 (e : CodePerm C D) : CodePerm (withRep4 C) (withRep4 D) where
  f := extendFour e.f
  g := extendFour e.g
  gf := extendFour_inv e.f e.g e.gf
  fg := extendFour_inv e.g e.f e.fg
  mem x := by
    unfold withRep4
    rw [e.mem]
    unfold base last extendFour
    simp only [Fin.addCases_left, Fin.addCases_right]

@[simp] theorem base_appendRep4 (e : CodePerm C D) (x : Word (n + 4)) :
    base (e.appendRep4.push x) = e.push (base x) := by
  funext i
  simp only [base, push, appendRep4, extendFour, Fin.addCases_left]

@[simp] theorem last_appendRep4 (e : CodePerm C D) (x : Word (n + 4)) :
    last (e.appendRep4.push x) = last x := by
  funext i
  simp only [last, push, appendRep4, extendFour, Fin.addCases_right]

end CodePerm

end
end FJ.BinaryShadows
