import FJ.CodingTheory.BinaryShadows.OrthogonalShortening
import FJ.CodingTheory.BinaryShadows.OrthogonalSum

/-!
Peeling off a repetition summand. Order the coordinates off the summand
first. The code on these coordinates is independent of the last block.
-/
namespace FJ.BinaryShadows

open Classical Rep4
noncomputable section

variable {n : Nat} {C : Code n}

private theorem order_block {u : Word n} (hu : weight u = 4) :
    ∃ (m : Nat) (f : Fin n → Fin (m + 4)) (g : Fin (m + 4) → Fin n),
      (∀ i, g (f i) = i) ∧ (∀ j, f (g j) = j) ∧
      (∀ i, u (g (Fin.castAdd 4 i)) = false) ∧ (∀ j, u (g (Fin.natAdd m j)) = true) := by
  let a := indices (fun i => u i = false)
  let b := indices (fun i => u i = true)
  let m := a.length
  have hb : b.length = 4 := hu
  have hm (i : Fin n) : i ∉ a → i ∈ b := by simp [a, b]
  let f (i : Fin n) : Fin (m + 4) :=
    if hi : i ∈ a then Fin.castAdd 4 ⟨a.idxOf i, List.idxOf_lt_length_of_mem hi⟩
    else Fin.natAdd m ⟨b.idxOf i, by rw [← hb]; exact List.idxOf_lt_length_of_mem (hm i hi)⟩
  let g : Fin (m + 4) → Fin n := Fin.addCases (motive := fun _ => Fin n)
    (fun i => a[i.val]'i.isLt)
    (fun j => b[j.val]'(by rw [hb]; exact j.isLt))
  have hg (i : Fin m) : g (Fin.castAdd 4 i) = a[i.val]'i.isLt := by
    simp [g, Fin.addCases_left]
  have hk (j : Fin 4) : g (Fin.natAdd m j) = b[j.val]'(by rw [hb]; exact j.isLt) := by
    simp [g, Fin.addCases_right]
  have off : ∀ i, u (g (Fin.castAdd 4 i)) = false := by
    intro i
    rw [hg]
    have ha : a[i.val]'i.isLt ∈ a := List.getElem_mem _
    simpa only [a, mem_indices] using ha
  have on_ : ∀ j, u (g (Fin.natAdd m j)) = true := by
    intro j
    rw [hk]
    have ht : b[j.val]'(by rw [hb]; exact j.isLt) ∈ b := List.getElem_mem _
    simpa only [b, mem_indices] using ht
  refine ⟨m, f, g, ?_, ?_, off, on_⟩
  · intro i
    unfold f
    by_cases hi : i ∈ a
    · rw [dif_pos hi, hg]
      exact List.getElem_idxOf _
    · rw [dif_neg hi, hk]
      exact List.getElem_idxOf _
  · intro k
    cases k using Fin.addCases with
    | left i =>
      have hi : g (Fin.castAdd 4 i) ∈ a := by rw [hg]; exact List.getElem_mem _
      unfold f
      rw [dif_pos hi]
      congr 1
      apply Fin.ext
      change a.idxOf (g (Fin.castAdd 4 i)) = i.val
      rw [hg]
      exact List.Nodup.idxOf_getElem (nodup_indices _) _ _
    | right j =>
      have hj : g (Fin.natAdd m j) ∉ a := by simp [a, on_ j]
      unfold f
      rw [dif_neg hj]
      congr 1
      apply Fin.ext
      change b.idxOf (g (Fin.natAdd m j)) = j.val
      rw [hk]
      exact List.Nodup.idxOf_getElem (nodup_indices _) _ _

/-- A word of weight four whose coordinates agree on the code splits off
a direct summand, with no change of basis except a permutation of positions. -/
theorem RepetitionBlock.split {u : Word n} (hu : RepetitionBlock C u) (h : Linear C) :
    ∃ (m : Nat) (D : Code m), Equivalent C (withRep4 D) := by
  obtain ⟨m, f, g, gf, fg, off, on_⟩ := order_block hu.2.1
  let P (x : Word n) : Word (m + 4) := fun j => x (g j)
  have pinj (x y : Word n) (he : P x = P y) : x = y := by
    funext i
    simpa [P, gf] using congrFun he (f i)
  have pu : P u = join (zero m) (one 4) := by
    have h0 : base (P u) = zero m := funext off
    have h1 : last (P u) = one 4 := funext on_
    rw [← join_eta (P u), h0, h1]
  have tail (x : Word n) (hx : C x) : Rep4 (last (P x)) := by
    have hc (j : Fin 4) : last (P x) j = last (P x) 0 :=
      hu.2.2 _ _ (on_ j) (on_ 0) x hx
    cases he : last (P x) 0
    · exact Or.inl (funext fun j => (hc j).trans he)
    · exact Or.inr (funext fun j => (hc j).trans he)
  let A (x : Word (m + 4)) := ∃ y, C y ∧ P y = x
  let D (v : Word m) := A (join v (zero 4))
  have toggle (v : Word m) (y : Word 4) (hx : A (join v y)) :
      A (join v (y ⊞ one 4)) := by
    obtain ⟨x, hx, hp⟩ := hx
    refine ⟨x ⊞ u, h.add_mem hx hu.1, ?_⟩
    change P x ⊞ P u = _
    rw [hp, pu, join_add, plus_zero]
  have reduce (v : Word m) {y : Word 4} (hy : Rep4 y) : A (join v y) ↔ D v := by
    rcases hy with rfl | rfl
    · exact Iff.rfl
    · constructor
      · intro hv
        have ht := toggle v _ hv
        rw [plus_self] at ht
        exact ht
      · intro hv
        have ht := toggle v _ hv
        rw [zero_plus] at ht
        exact ht
  refine ⟨m, D, f, g, gf, fg, ?_⟩
  intro x
  change C x ↔ D (base (P x)) ∧ Rep4 (last (P x))
  constructor
  · intro hx
    refine ⟨(reduce _ (tail x hx)).mp ?_, tail x hx⟩
    exact ⟨x, hx, (join_eta (P x)).symm⟩
  · rintro ⟨hv, hy⟩
    obtain ⟨z, hz, he⟩ := (reduce _ hy).mpr hv
    rw [join_eta] at he
    exact (pinj z x he) ▸ hz

end
end FJ.BinaryShadows
