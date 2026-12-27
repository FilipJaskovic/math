import FJ.Combinatorics.PartialHadamards.PairedBasic
import FJ.Combinatorics.PartialHadamards.PathsCyclic
import FJ.Combinatorics.PartialHadamards.SignsBasic

/-!
# Parallel classes on the finite coordinates

Coordinate zero is infinity. A class partitions all the other coordinates
into equal lines. The incidence argument only needs that lines in different
classes intersect once. There is no field assumption on the points or the
coefficient ring.
-/

namespace FJ.Combinatorics.PartialHadamards.Affine

open FJ.Lattices.LongShadows

variable {m r ν : Nat}

structure Params (m r ν : Nat) : Prop where
  hr : 3 ≤ r
  odd : r % 2 = 1
  square : m + m = r * r + 1
  width : ν = r * r + 1

def K (r : Nat) : Nat := (r - 1) / 2

namespace Params

variable (A : Params m r ν)
include A

theorem root : Paired.Root m r := Paired.root_of_square A.odd A.square

theorem hm : 3 ≤ m := Paired.modulus_ge_three A.hr A.square

theorem hν : ν = 2 * m := by rw [A.width, ← A.square]; omega

theorem pos : 0 < ν := by rw [A.width]; omega

theorem square_int : (r : Int) * r + 1 = 2 * m := by
  have h := congrArg (fun k : Nat => (k : Int)) A.square
  simp only [Int.natCast_add, Int.natCast_mul, Int.cast_ofNat_Int] at h
  omega

theorem split : 2 * K r + 1 = r := by
  have := A.odd; unfold K; omega

theorem r_lt_m : r < m := by
  have hs := A.square
  have h := Nat.mul_le_mul_right r A.hr
  omega

def inf : Fin ν := ⟨0, A.pos⟩

end Params

/-- Characteristic function of the finite coordinates. -/
def plane (ν : Nat) : IntVec ν := fun i => if i.val = 0 then 0 else 1

def fiber (f : Fin ν → Fin r) (t : Fin r) : List (Fin ν) :=
  (List.finRange ν).filter fun i => decide (i.val ≠ 0 ∧ f i = t)

/-- A partition into `r` lines of length `r`. The value of `idx` at infinity is ignored. -/
structure Parallel (r ν : Nat) where
  idx : Fin ν → Fin r
  size : ∀ t, (fiber idx t).length = r

namespace Parallel

variable (e : Parallel r ν)

def points (t : Fin r) : List (Fin ν) := fiber e.idx t

theorem mem_points {t : Fin r} {i : Fin ν} : i ∈ e.points t ↔ i.val ≠ 0 ∧ e.idx i = t := by
  simp [points, fiber]

theorem points_length (t : Fin r) : (e.points t).length = r := e.size t

theorem points_nodup (t : Fin r) : (e.points t).Nodup := (List.nodup_finRange ν).filter _

def inc (t : Fin r) : IntVec ν := fun i => if i.val ≠ 0 ∧ e.idx i = t then 1 else 0

/-- A centered line indicator. Here `-1/r = r` modulo `m`. -/
def ell (t : Fin r) : IntVec ν := addInt (e.inc t) (smulInt r (plane ν))

/-- The submodule spanned by the centered indicators of a class. -/
def code (m : Nat) : ModCode m ν := ModCode.span m (fun x => ∃ t, x = e.ell t)

theorem ell_mem (m : Nat) (t : Fin r) : e.ell t ∈ e.code m :=
  ModCode.mem_span m (P := fun x => ∃ s, x = e.ell s) ⟨t, rfl⟩

def lineSum (t : Fin r) (x : IntVec ν) : Int := sumListInt ((e.points t).map x)

/-- Every pair of lines from the two classes meets in exactly one finite point. -/
def Cross (g : Parallel r ν) : Prop :=
  ∀ t u, ∃ i ∈ e.points t, i ∈ g.points u ∧ ∀ j ∈ e.points t, j ∈ g.points u → j = i

theorem Cross.symm {e g : Parallel r ν} (h : e.Cross g) : g.Cross e := by
  intro u t
  obtain ⟨i, hi, hi', hu⟩ := h t u
  exact ⟨i, hi', hi, fun j hj hj' => hu j hj' hj⟩

end Parallel

/-- The old classes, with the constant direction included. -/
def full (m : Nat) (S : List (Parallel r ν)) : ModCode m ν :=
  ModCode.span m (fun x => x = ones ν ∨ ∃ e ∈ S, ∃ t, x = e.ell t)

theorem ones_mem_full (m : Nat) (S : List (Parallel r ν)) : ones ν ∈ full m S :=
  ModCode.mem_span m (P := fun x => x = ones ν ∨ ∃ e ∈ S, ∃ t, x = e.ell t) (Or.inl rfl)

theorem ell_mem_full {S : List (Parallel r ν)} {e : Parallel r ν} (he : e ∈ S) (m : Nat) (t : Fin r) :
    e.ell t ∈ full m S :=
  ModCode.mem_span m (P := fun x => x = ones ν ∨ ∃ f ∈ S, ∃ u, x = f.ell u)
    (Or.inr ⟨e, he, t, rfl⟩)

theorem full_cons (m : Nat) (e : Parallel r ν) (S : List (Parallel r ν)) :
    full m (e :: S) = (full m S).add (e.code m) := by
  apply ModCode.le_antisymm
  · apply ModCode.span_le
    rintro x (rfl | ⟨f, hf, t, rfl⟩)
    · exact (full m S).le_add_left _ (ones_mem_full _ _)
    · rcases List.mem_cons.mp hf with rfl | hf
      · exact (full m S).le_add_right _ (f.ell_mem m t)
      · exact (full m S).le_add_left _ (ell_mem_full hf m t)
  · apply ModCode.add_le
    · apply ModCode.span_le
      rintro x (rfl | ⟨f, hf, t, rfl⟩)
      · exact ones_mem_full _ _
      · exact ell_mem_full (List.mem_cons_of_mem _ hf) _ _
    · apply ModCode.span_le
      rintro x ⟨t, rfl⟩
      exact ell_mem_full List.mem_cons_self _ _

/-- A list of pairwise transverse parallel classes, without repetition. -/
structure Compatible (S : List (Parallel r ν)) : Prop where
  nodup : S.Nodup
  cross : ∀ f ∈ S, ∀ g ∈ S, f ≠ g → f.Cross g

theorem Compatible.tail {e : Parallel r ν} {S : List (Parallel r ν)} (h : Compatible (e :: S)) :
    Compatible S :=
  ⟨(List.nodup_cons.mp h.nodup).2, fun f hf g hg =>
    h.cross f (List.mem_cons_of_mem e hf) g (List.mem_cons_of_mem e hg)⟩

theorem Compatible.head_cross {e f : Parallel r ν} {S : List (Parallel r ν)}
    (h : Compatible (e :: S)) (hf : f ∈ S) : e.Cross f :=
  h.cross e List.mem_cons_self f (List.mem_cons_of_mem e hf)
    (fun he => (List.nodup_cons.mp h.nodup).1 (he.symm ▸ hf))

end FJ.Combinatorics.PartialHadamards.Affine
