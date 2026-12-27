import FJ.Combinatorics.HadamardOrders.Ordinary

/-! Gluing weighing matrices on overlapping sets.
Each site has its own orthogonal frame on the incident labels.
The frames on the two axes may be different. -/
namespace Skew.LocalFrames
open Index
set_option linter.unusedSectionVars false

variable {α β κ : Type} [Index α] [Index β] [Index κ]
  [DecidableEq α] [DecidableEq β] [DecidableEq κ]

def Sign (x : Int) := x = 1 ∨ x = -1

theorem Sign.prod {x y : Int} (hx : Sign x) (hy : Sign y) : Sign (x*y) := by
  rcases hx with e|e <;> rcases hy with f|f <;> simp [e,f,Sign]

abbrev Frame (α κ β : Type) := α → κ → β → Int

structure Local (p : α → β → Bool) (L : Frame α κ β) : Prop where
  sign : ∀ i c b, p i b = true → Sign (L i c b)
  zero : ∀ i c b, p i b = false → L i c b = 0
  cols : ∀ i b d, sum elems (fun c => L i c b * L i c d) =
    if b = d then (if p i b then (size κ : Int) else 0) else 0
  rows : ∀ i c f, sum elems (fun b => L i c b * L i f b) =
    if c = f then (size κ : Int) else 0

structure Cover (p q : α → β → Bool) (A : β → Mat α) (v : Int) : Prop where
  active : ∀ b i j, A b i j ≠ 0 → p i b = true ∧ q j b = true
  unique : ∀ i j, ∃ b, Sign (A b i j) ∧ ∀ d, d ≠ b → A d i j = 0
  gram : ∀ b i j, sum elems (fun k => A b i k * A b j k) =
    if i = j then (if p i b then v else 0) else 0

def glue (L R : Frame α κ β) (A : β → Mat α) : Mat (α × κ) :=
  ⟨fun i j => sum elems (fun b => L i.1 i.2 b * A b i.1 j.1 * R j.1 j.2 b)⟩

variable {p q : α → β → Bool} {v : Int} {L R : Frame α κ β} {A : β → Mat α}

theorem signs (l : Local p L) (r : Local q R) (a : Cover p q A v)
    (i j : α × κ) : Sign (glue L R A i j) := by
  obtain ⟨b,hb,h0⟩ := a.unique i.1 j.1
  have act := a.active b i.1 j.1 (by unfold Sign at hb; omega)
  let f d := L i.1 i.2 d * A d i.1 j.1 * R j.1 j.2 d
  have ef : f = (fun d => if b = d then f d else 0) := by
    funext d
    by_cases h : b = d
    · simp [h]
    · simp [f,h,h0 d (Ne.symm h)]
  change Sign (sum elems f)
  conv => arg 1; arg 2; rw [ef]
  rw [sum_delta elems nodup,if_pos (mem b)]
  exact ((l.sign _ _ _ act.1).prod hb).prod (r.sign _ _ _ act.2)

/-- The inner frame removes all pairs of distinct labels at a site. -/
theorem contract (r : Local q R) (k : α) (x y : β → Int)
    (hx : ∀ b, q k b = false → x b = 0) :
    sum elems (fun u =>
      sum elems (fun b => x b * R k u b) *
      sum elems (fun d => y d * R k u d)) =
      (size κ : Int) * sum elems (fun b => x b * y b) := by
  have h (u : κ) :
      sum elems (fun b => x b * R k u b) * sum elems (fun d => y d * R k u d) =
      sum elems (fun b => sum elems (fun d => x b * y d * (R k u b * R k u d))) := by
    rw [← sum_scale_right]
    apply congrArg (sum elems)
    funext b
    rw [← sum_scale]
    apply congrArg (sum elems)
    funext d
    grind
  simp only [h]
  rw [sum_swap,← sum_scale]
  apply congrArg (sum elems)
  funext b
  rw [sum_swap]
  simp only [sum_scale,r.cols]
  have e (d : β) : x b * y d * (if b = d then (if q k b then
      (size κ : Int) else 0) else 0) = if b = d then x b * y d * (size κ : Int) else 0 := by
    by_cases g : q k b = true
    · simp [g]; split <;> simp
    · simp [hx b (by simpa using g)]
  simp only [e]
  rw [sum_delta elems nodup, if_pos (mem b)]
  exact Int.mul_comm _ _

/-- The Gram calculation for pieces with arbitrary holes. -/
theorem gram_of_incidence (l : Local p L) (r : Local q R)
    (active : ∀ b i j, A b i j ≠ 0 → p i b = true ∧ q j b = true)
    (weights : ∀ b i j, sum elems (fun k => A b i k * A b j k) =
      if i = j then (if p i b then v else 0) else 0) :
    glue L R A * (glue L R A)ᵀ = ((size κ : Int)*size κ*v) •ₘ 1 := by
  ext ⟨i,c⟩ ⟨j,f⟩
  simp only [mul_at,tr_at]
  change sum (pairs elems elems)
      (fun z : α × κ => glue L R A (i,c) z * glue L R A (j,f) z) = _
  rw [sum_pairs]
  have h (k : α) :
      sum elems (fun u => glue L R A (i,c) (k,u) * glue L R A (j,f) (k,u)) =
      (size κ : Int) * sum elems (fun b => L i c b * L j f b * (A b i k * A b j k)) := by
    have H := contract r k (fun b => L i c b * A b i k)
      (fun b => L j f b * A b j k) (by
        intro b hb
        have h0 : A b i k = 0 := by
          apply Classical.byContradiction
          intro e
          exact Bool.false_ne_true (hb.symm.trans (active b i k e).2)
        simp [h0])
    refine H.trans ?_
    congr 1
    apply congrArg (sum elems)
    funext b
    grind
  simp only [h,sum_scale]
  rw [sum_swap]
  simp only [sum_scale,weights]
  by_cases ij : i = j
  · subst j
    have e (b : β) : L i c b * L i f b *
        (if p i b then v else 0) = L i c b * L i f b * v := by
      cases g : p i b <;> simp [g,l.zero]
    have eq : sum elems (fun b => L i c b * L i f b *
          (if i = i then if p i b then v else 0 else 0)) =
          (if c = f then (size κ : Int) else 0) * v := by
      rw [← l.rows, ← sum_scale_right]
      apply congrArg (sum elems)
      funext b
      rw [if_pos (Eq.refl i),e]
    rw [eq]
    by_cases cf : c = f <;> simp [cf] <;> grind
  · have z (u : List β) : sum u (fun _ => (0 : Int)) = 0 := by
      induction u with
      | nil => rfl
      | cons x u ih => rw [sum_cons,ih]; rfl
    simp [ij,z]

theorem gram (l : Local p L) (r : Local q R) (a : Cover p q A v) :
    glue L R A * (glue L R A)ᵀ = ((size κ : Int)*size κ*v) •ₘ 1 :=
  gram_of_incidence l r a.active a.gram

theorem symmetric (L : Frame α κ β) (h : ∀ b, (A b)ᵀ = A b) :
    (glue L L A)ᵀ = glue L L A := by
  ext i j
  apply congrArg (sum elems)
  funext b
  have e : A b j.1 i.1 = A b i.1 j.1 := by
    change (A b)ᵀ i.1 j.1 = _
    rw [h]
  rw [e]
  grind

end Skew.LocalFrames
