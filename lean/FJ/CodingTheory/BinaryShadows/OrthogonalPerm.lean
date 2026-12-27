import FJ.CodingTheory.BinaryShadows.OrthogonalBasic

/-!
Coordinate permutations act on words, their cosets and their shortenings.
-/
namespace FJ.BinaryShadows

open Classical
noncomputable section

variable {n m k : Nat} {C : Code n} {D : Code m} {E : Code k}

/-- An explicit witness of coordinate equivalence. -/
structure CodePerm (C : Code n) (D : Code m) where
  f : Fin n → Fin m
  g : Fin m → Fin n
  gf : ∀ i, g (f i) = i
  fg : ∀ j, f (g j) = j
  mem : ∀ x, C x ↔ D (fun j => x (g j))

theorem Equivalent.exists_perm (h : Equivalent C D) : Nonempty (CodePerm C D) := by
  obtain ⟨f, g, gf, fg, mem⟩ := h
  exact ⟨⟨f, g, gf, fg, mem⟩⟩

namespace CodePerm

variable (e : CodePerm C D)
include e

def push (x : Word n) : Word m := fun j => x (e.g j)

theorem equivalent : Equivalent C D := ⟨e.f, e.g, e.gf, e.fg, e.mem⟩

theorem length_eq : n = m := equivalent_length e.equivalent

theorem mem_iff (x : Word n) : C x ↔ D (e.push x) := e.mem x

def symm : CodePerm D C where
  f := e.g
  g := e.f
  gf := e.fg
  fg := e.gf
  mem y := by
    rw [e.mem]
    simp only [e.fg]

def trans (d : CodePerm D E) : CodePerm C E where
  f := fun i => d.f (e.f i)
  g := fun j => e.g (d.g j)
  gf i := by rw [d.gf, e.gf]
  fg j := by rw [e.fg, d.fg]
  mem x := (e.mem x).trans (d.mem _)

@[simp] theorem symm_push (x : Word n) : e.symm.push (e.push x) = x := by
  funext i
  exact congrArg x (e.gf i)

@[simp] theorem push_symm (y : Word m) : e.push (e.symm.push y) = y := by
  funext j
  exact congrArg y (e.fg j)

theorem push_surj (y : Word m) : ∃ x, e.push x = y := ⟨e.symm.push y, e.push_symm y⟩

@[simp] theorem push_zero : e.push (zero n) = zero m := rfl
@[simp] theorem push_add (x y : Word n) : e.push (x ⊞ y) = e.push x ⊞ e.push y := rfl
@[simp] theorem weight_push (x : Word n) : weight (e.push x) = weight x :=
  weight_perm e.f e.g e.gf e.fg x

@[simp] theorem dot_push (x y : Word n) : dot (e.push x) (e.push y) = dot x y :=
  dot_perm e.f e.g e.gf e.fg x y

theorem perp_iff (x : Word n) : perp C x ↔ perp D (e.push x) := by
  constructor
  · intro hx y
    obtain ⟨z, rfl⟩ := e.push_surj y
    rw [← e.mem_iff, e.dot_push]
    exact hx z
  · intro hx y hy
    rw [← e.dot_push x y]
    exact hx _ ((e.mem_iff y).mp hy)

theorem shadow_iff (x : Word n) : Shadow C x ↔ Shadow D (e.push x) := by
  constructor
  · intro hx y
    obtain ⟨z, rfl⟩ := e.push_surj y
    rw [← e.mem_iff, e.dot_push, e.weight_push]
    exact hx z
  · intro hx y hy
    rw [← e.dot_push x y, ← e.weight_push y]
    exact hx _ ((e.mem_iff y).mp hy)

theorem leader_iff (x : Word n) : DualLeader C x ↔ DualLeader D (e.push x) := by
  constructor
  · intro hx y
    obtain ⟨z, rfl⟩ := e.push_surj y
    rw [← e.perp_iff, ← e.push_add, e.weight_push, e.weight_push]
    exact hx z
  · intro hx y hy
    rw [← e.weight_push x, ← e.weight_push (x ⊞ y)]
    exact hx _ ((e.perp_iff y).mp hy)

theorem linear (h : Linear C) : Linear D where
  zero_mem := (e.mem_iff _).mp h.zero_mem
  add_mem := by
    intro x y
    obtain ⟨v, rfl⟩ := e.push_surj x
    obtain ⟨w, rfl⟩ := e.push_surj y
    rw [← e.push_add, ← e.mem_iff, ← e.mem_iff, ← e.mem_iff]
    exact h.add_mem

theorem orthogonal (h : SelfOrthogonal C) : SelfOrthogonal D where
  toLinear := e.linear h.linear
  sub := by
    intro x
    obtain ⟨v, rfl⟩ := e.push_surj x
    rw [← e.mem_iff, ← e.perp_iff]
    exact fun hv => h.sub hv

theorem reduced (red : ∀ c, C c → weight c ≠ 2) : ∀ d, D d → weight d ≠ 2 := by
  intro d
  obtain ⟨c, rfl⟩ := e.push_surj d
  rw [← e.mem_iff, e.weight_push]
  exact red c

theorem dim_eq (h : Linear C) : dim C = dim D := by
  apply dim_unique h
  rw [← card_eq_pow_dim (e.linear h)]
  exact card_biject e.push e.symm.push (fun x => (e.mem_iff x).mp)
    (fun y => (e.symm.mem_iff y).mp) (fun x _ => e.symm_push x) (fun y _ => e.push_symm y)

theorem defect_eq (h : Linear C) : defect C = defect D := by
  unfold defect
  have := e.length_eq
  have := e.dim_eq h
  omega

end CodePerm

end
end FJ.BinaryShadows
