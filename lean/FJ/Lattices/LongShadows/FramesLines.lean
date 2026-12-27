import FJ.Lattices.LongShadows.FramesBasic

/-!
# The seven points in one block

Only this finite incidence calculation uses a specific ordering of the
seven points. A line is the kernel of a nonzero binary functional, with
the origin omitted. The classification checks the three parity tests on
all binary words of length seven.
-/

namespace FJ.Lattices.LongShadows.IntLattice.Frames

def outside (h g : Fin 7) : Bool :=
  let t := (h.val + 1) &&& (g.val + 1)
  t == 1 || t == 2 || t == 4 || t == 7

def line (h g : Fin 7) : Bool := !outside h g

def wt (s : Fin 7 → Bool) : Int :=
  sumFinInt fun g => if s g then 1 else 0

def meet (s t : Fin 7 → Bool) : Int :=
  wt fun g => s g && t g

theorem hamming_line : ∀ h, Hamming (line h) := by
  unfold Hamming
  decide +kernel

theorem hamming_outside : ∀ h, Hamming (outside h) := by
  unfold Hamming
  decide +kernel

theorem wt_line : ∀ h, wt (line h) = 3 := by decide +kernel

theorem wt_outside : ∀ h, wt (outside h) = 4 := by decide +kernel

theorem meet_line : ∀ p q, meet (line p) (line q) = if p = q then 3 else 1 := by
  decide +kernel

theorem meet_outside : ∀ p q, meet (outside p) (line q) = if p = q then 0 else 2 := by
  decide +kernel

theorem meet_line_outside : ∀ p q, meet (line p) (outside q) = if p = q then 0 else 2 := by
  decide +kernel

theorem line_point : ∀ p, ∃ g, line p g = true := by decide

theorem outside_point : ∀ p, ∃ g, line p g = false := by decide

theorem line_through : ∀ g h, ∃ p, line p g = true ∧ line p h = true := by
  decide +kernel

theorem common_point : ∀ p q, ∃ g, line p g = true ∧ line q g = true := by
  decide +kernel

theorem crossing : ∀ p g, ∃ q, q ≠ p ∧ line q g = true := by decide +kernel

theorem line_of_xor : ∀ i j k : Fin 7, (i.val + 1) ^^^ (j.val + 1) = k.val + 1 →
    i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    ∃ p, ∀ g, line p g = true ↔ g = i ∨ g = j ∨ g = k := by
  decide +kernel

private theorem allBools_complete {m : Nat} (s : Fin m → Bool) : s ∈ allBools m := by
  induction m with
  | zero =>
    simp only [allBools, List.mem_singleton]
    exact funext fun i => Fin.elim0 i
  | succ m ih =>
    let t := fun i : Fin m => s i.succ
    have e : Fin.cases (s 0) t = s := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    rw [allBools, List.mem_append]
    cases h : s 0 with
    | false => exact .inl (List.mem_map.mpr ⟨t, ih t, h ▸ e⟩)
    | true => exact .inr (List.mem_map.mpr ⟨t, ih t, h ▸ e⟩)

private theorem list_classification : ∀ s ∈ allBools 7, Hamming s →
    (∀ g, s g = false) ∨ (∀ g, s g = true) ∨
    ∃ p, (∀ g, s g = line p g) ∨ (∀ g, s g = outside p g) := by
  unfold Hamming
  decide +kernel

theorem classify {s : Fin 7 → Bool} (hs : Hamming s) :
    s = (fun _ => false) ∨ s = (fun _ => true) ∨ ∃ p, s = line p ∨ s = outside p := by
  rcases list_classification s (allBools_complete s) hs with h | h | ⟨p,h|h⟩
  · exact .inl (funext h)
  · exact .inr (.inl (funext h))
  · exact .inr (.inr ⟨p,.inl (funext h)⟩)
  · exact .inr (.inr ⟨p,.inr (funext h)⟩)

theorem wt_range {s : Fin 7 → Bool} (hs : Hamming s) :
    (wt s = 0 ∧ s = fun _ => false) ∨ 3 ≤ wt s := by
  rcases classify hs with rfl | rfl | ⟨h,rfl|rfl⟩
  · exact .inl ⟨by decide, rfl⟩
  · exact .inr (by decide)
  · rw [wt_line]; omega
  · rw [wt_outside]; omega

theorem wt_three {s : Fin 7 → Bool} (hs : Hamming s) (h : wt s = 3) :
    ∃ p, s = line p := by
  rcases classify hs with rfl | rfl | ⟨p,rfl|rfl⟩
  · contradiction
  · contradiction
  · exact ⟨p, rfl⟩
  · rw [wt_outside] at h; contradiction

theorem wt_four {s : Fin 7 → Bool} (hs : Hamming s) (h : wt s = 4) :
    ∃ p, s = outside p := by
  rcases classify hs with rfl | rfl | ⟨p,rfl|rfl⟩
  · contradiction
  · contradiction
  · rw [wt_line] at h; contradiction
  · exact ⟨p, rfl⟩

theorem even_off_line {s : Fin 7 → Bool} (hs : Hamming s) {p : Fin 7}
    (h : meet s (line p) = 0) : wt s % 2 = 0 := by
  rcases classify hs with rfl | rfl | ⟨q,rfl|rfl⟩
  · decide
  · have hm : meet (fun _ => true) (line p) = 3 :=
      (by decide +kernel : ∀ r, meet (fun _ => true) (line r) = 3) p
    omega
  · rw [meet_line] at h; split at h <;> contradiction
  · rw [wt_outside]; rfl

end FJ.Lattices.LongShadows.IntLattice.Frames
