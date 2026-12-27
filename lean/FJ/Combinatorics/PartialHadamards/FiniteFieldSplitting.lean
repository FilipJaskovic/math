import FJ.Combinatorics.PartialHadamards.FiniteFieldExtension

/-!
# Splitting a monic polynomial over a finite extension

Synthetic division gives a shorter monic polynomial after adjoining
one root. We track the formal derivative at the same time so that
the resulting list of roots has no repetitions for simple roots.
-/
namespace FJ.Combinatorics.PartialHadamards.FieldOps

variable {α β : Type} (F : FieldOps α)

def derivative : List α → α → α
  | [], _ => F.zero
  | _ :: l, x => F.add (F.eval l x) (F.mul x (derivative l x))

/-- The monic quotient by `X - r`, with the empty case unused. -/
def quotient (r : α) : List α → List α
  | [] => []
  | [_] => []
  | _ :: b :: l => F.eval (b :: l) r :: quotient r (b :: l)

theorem quotient_length (r : α) {l : List α} (hl : 0 < l.length) :
    (F.quotient r l).length + 1 = l.length := by
  cases l with
  | nil => simp at hl
  | cons a l =>
    induction l generalizing a with
    | nil => rfl
    | cons b l ih =>
      rw [quotient, List.length_cons, ih b (by simp)]; rfl

theorem Hom.quotient {F : FieldOps α} {G : FieldOps β}
    (f : F.Hom G) (r : α) (l : List α) :
    (F.quotient r l).map f.map = G.quotient (f.map r) (l.map f.map) := by
  cases l with
  | nil => rfl
  | cons a l =>
    induction l generalizing a with
    | nil => rfl
    | cons b l ih =>
      rw [FieldOps.quotient, List.map_cons, f.eval, ih b]
      rfl

private theorem quotient_step (a b x r y : α) :
    F.add a (F.mul x (F.add b (F.mul (F.sub x r) y))) =
      F.add (F.add a (F.mul r b)) (F.mul (F.sub x r) (F.add b (F.mul x y))) := by
  rw [F.mul_add, F.mul_add, F.add_assoc a, ← F.add_assoc (F.mul r b),
    ← F.add_mul, F.add_comm r, F.sub_add_cancel, F.mul_left_comm x]

theorem quotient_spec (r x : α) {l : List α} (hl : 0 < l.length) :
    F.eval l x = F.add (F.eval l r) (F.mul (F.sub x r) (F.eval (F.quotient r l) x)) ∧
    F.derivative l x = F.add (F.eval (F.quotient r l) x)
      (F.mul (F.sub x r) (F.derivative (F.quotient r l) x)) := by
  cases l with
  | nil => simp at hl
  | cons a l =>
    induction l generalizing a with
    | nil =>
      simp only [quotient, eval, derivative, F.mul_one, F.mul_zero, F.add_zero]
      rw [F.add_assoc, F.add_comm r, F.sub_add_cancel]
      exact ⟨rfl, trivial⟩
    | cons b l ih =>
      obtain ⟨he, hd⟩ := ih b (by simp)
      rw [quotient]
      constructor
      · change F.add a (F.mul x (F.eval (b :: l) x)) =
          F.add (F.add a (F.mul r (F.eval (b :: l) r)))
            (F.mul (F.sub x r) (F.add (F.eval (b :: l) r) (F.mul x (F.eval (F.quotient r (b :: l)) x))))
        rw [he]
        exact F.quotient_step _ _ _ _ _
      · change F.add (F.eval (b :: l) x) (F.mul x (F.derivative (b :: l) x)) =
          F.add (F.add (F.eval (b :: l) r) (F.mul x (F.eval (F.quotient r (b :: l)) x)))
            (F.mul (F.sub x r) (F.add (F.eval (F.quotient r (b :: l)) x)
              (F.mul x (F.derivative (F.quotient r (b :: l)) x))))
        rw [he, hd]
        simp only [F.mul_add]
        ac_rfl

/-- All the roots, counted with multiplicity. For the application only
the implication from simplicity to distinctness is needed. -/
structure Splits (l roots : List α) : Prop where
  length : roots.length = l.length
  mem : ∀ x, x ∈ roots ↔ F.eval l x = F.zero
  distinct : (∀ x, F.eval l x = F.zero → F.derivative l x ≠ F.zero) → roots.Nodup

namespace Splits

variable {F : FieldOps α}

theorem nil (F : FieldOps α) : F.Splits [] [] where
  length := rfl
  mem x := by simp [eval, Ne.symm F.zero_ne_one]
  distinct _ := List.nodup_nil

theorem prepend {r : α} {l roots : List α} (hl : 0 < l.length)
    (hr : F.eval l r = F.zero) (h : F.Splits (F.quotient r l) roots) :
    F.Splits l (r :: roots) := by
  have he (x : α) : F.eval l x = F.zero ↔
      x = r ∨ F.eval (F.quotient r l) x = F.zero := by
    rw [(F.quotient_spec r x hl).1, hr, F.zero_add, F.mul_eq_zero_iff, F.sub_eq_zero_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.length_cons, h.length, F.quotient_length r hl]
  · intro x
    rw [List.mem_cons, h.mem, he]
  · intro hd
    rw [List.nodup_cons]
    constructor
    · intro hm
      apply hd r hr
      rw [(F.quotient_spec r r hl).2, (h.mem r).mp hm, F.sub_self, F.zero_mul, F.add_zero]
    · apply h.distinct
      intro x hx hz
      apply hd x ((he x).mpr (.inr hx))
      rw [(F.quotient_spec r x hl).2, hx, hz, F.mul_zero, F.add_zero]

end Splits

/-- A finite extension in which the chosen polynomial splits. -/
theorem split (hf : Listed α) (l : List α) :
    ∃ (β : Type) (G : FieldOps β) (f : F.Hom G) (roots : List β),
      Listed β ∧ G.Splits (l.map f.map) roots := by
  generalize he : l.length = n
  induction n generalizing α with
  | zero =>
    have hl := List.length_eq_zero_iff.mp he
    subst l
    exact ⟨α, F, Hom.id F, [], hf, Splits.nil F⟩
  | succ n ih =>
    obtain ⟨β, G, f, r, hg, hr⟩ := F.adjoin hf (by omega : 0 < l.length)
    have hlen : (G.quotient r (l.map f.map)).length = n := by
      have ht := G.quotient_length r (show 0 < (l.map f.map).length by simp [he])
      rw [List.length_map] at ht
      omega
    obtain ⟨γ, K, g, roots, hk, hs⟩ := ih G hg _ hlen
    refine ⟨γ, K, g.comp f, g.map r :: roots, hk, ?_⟩
    have hm : l.map (g.comp f).map = (l.map f.map).map g.map := by
      rw [List.map_map]
      rfl
    rw [hm]
    rw [g.quotient] at hs
    apply Splits.prepend (by simp [he]) _ hs
    rw [← g.eval, hr, g.zero]

end FJ.Combinatorics.PartialHadamards.FieldOps
