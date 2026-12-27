import FJ.Lattices.LongShadows.BlocksLists
import FJ.Lattices.LongShadows.BlocksSelector
import FJ.Lattices.LongShadows.FanoTriangles
import FJ.Lattices.LongShadows.FramesBasic

/-!
# From active labels to the Hamming frame

Once the active labels have been separated into sevens, their axes use
the entire norm of the reference vector. Every first-layer form must be
among them. For a part, the coordinates on these axes are bits and
already account for its entire norm as well.
-/

namespace FJ.Lattices.LongShadows.IntLattice.Blocks

open Classical

variable {n k : Nat} {L : IntLattice n} {a b w : IntVec n}
  {f : Fin k → Fin 7 → RatVec n}

def axesList (f : Fin k → Fin 7 → RatVec n) :=
  (List.finRange k).flatMap fun i => (List.finRange 7).map (f i)

theorem axesList_mem {v : RatVec n} : v ∈ axesList f ↔ ∃ i j, f i j = v := by
  simp [axesList]

theorem axesList_length (f : Fin k → Fin 7 → RatVec n) : (axesList f).length = 7 * k :=
  Fano.flat_length (fun _ => by rw [List.length_map, List.length_finRange])

theorem axesList_nodup (hinj : ∀ i g j h, f i g = f j h → i = j ∧ g = h) :
    (axesList f).Nodup := by
  apply Fano.flat_nodup
  · intro i
    exact nodup_map_on (List.nodup_finRange _) (fun g _ h _ he => (hinj i g i h he).2)
  · intro i j hij v hv hv'
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hv
    obtain ⟨h, _, he⟩ := List.mem_map.mp hv'
    exact hij (hinj _ _ _ _ he.symm).1

theorem chosen_axesList (L : IntLattice n) (p : IntVec n) (f : Fin k → Fin 7 → RatVec n) :
    chosen L (axesList f) p = Fano.mask f (fun i j => decide (L.dotQ (f i j) (ofInt p) = 1)) := by
  simp only [chosen, axesList, Fano.mask, List.filter_flatMap, List.filter_map, Function.comp_def]

private theorem total_row (u : Fin 7 → RatVec n) (s : Fin 7 → Bool) :
    total (((List.finRange 7).filter s).map u) = Frames.mask u s := by
  funext j
  rw [total, List.map_map, Frames.mask, sumFinRat]
  simp only [Function.comp_def]
  induction List.finRange 7 with
  | nil => rfl
  | cons g l ih =>
    cases hg : s g <;> simp [hg, ih, Rat.zero_add]

theorem total_mask (f : Fin k → Fin 7 → RatVec n) (s : Fin k → Fin 7 → Bool) :
    total (Fano.mask f s) = Frames.total (fun i => Frames.mask (f i) (s i)) := by
  funext j
  unfold Fano.mask Frames.total sumFinRat
  induction List.finRange k with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons, total_append, addRat, total_row, ih, List.map_cons, sumListRat_cons]

private theorem one_block
    (hrel : ∀ s, Rel (Fano.mask f s) ↔ ∀ i, Frames.Hamming (s i))
    (i : Fin k) (s : Fin 7 → Bool) (hs : Frames.Hamming s) :
    ∃ p, ofInt p = Frames.mask (f i) s := by
  let t := fun j : Fin k => if j = i then s else fun _ => false
  have ht : ∀ j, Frames.Hamming (t j) := by
    intro j
    by_cases hj : j = i
    · simpa [t, hj] using hs
    · rw [show t j = fun _ => false from if_neg hj]
      intro l
      simp [sumFinInt_zero (fun _ : Fin 7 => 0) (fun _ => rfl)]
  obtain ⟨p, hp⟩ := (hrel t).mpr ht
  refine ⟨p, ?_⟩
  rw [hp, total_mask]
  funext r
  apply Eq.trans _ (sumFinRat_single i (fun j => Frames.mask (f j) s r))
  apply sumFinRat_congr
  intro j
  by_cases hj : j = i
  · simp [t, hj]
  · simp [t, hj, Frames.mask, sumFinRat_zero (fun _ : Fin 7 => 0) (fun _ => rfl)]

/-- Once the selected axes use the whole norm, every projected form is active. -/
theorem Geometry.form_active (G : Geometry L a w) {s : List (RatVec n)}
    (hs : Axes L a w s) (hw : ofInt w = total s) {v : RatVec n} (hv : Form L a w v) :
    Active L a w v := by
  have h := G.coord_total hs hv
  rw [← hw, hv.dot_w] at h
  by_cases hm : v ∈ s
  · exact hs.active v hm
  · rw [if_neg hm] at h
    contradiction

/-- Turn the classification of the active labels into the coordinates
used to change the partition. -/
theorem Geometry.frame (G : Geometry L a w) (F : Families L a b w)
    (hw : L.normNat w = 7 * k)
    (hact : ∀ v, Active L a w v ↔ ∃ i g, f i g = v)
    (hinj : ∀ i g j h, f i g = f j h → i = j ∧ g = h)
    (hrel : ∀ s, Rel (Fano.mask f s) ↔ ∀ i, Frames.Hamming (s i)) :
    Nonempty (L.HammingFrame a b w k) := by
  have haxis : ∀ i g, Active L a w (f i g) := fun i g => (hact _).mpr ⟨i, g, rfl⟩
  have H : Axes L a w (axesList f) :=
    ⟨axesList_nodup hinj, fun v h => (hact _).mpr (axesList_mem.mp h)⟩
  have hsum := G.full H ((axesList_length f).trans hw.symm)
  have hcover : ∀ v, Form L a w v → ∃ i g, v = f i g := by
    intro v hv
    obtain ⟨i, g, rfl⟩ := (hact v).mp (G.form_active H hsum hv)
    exact ⟨i, g, rfl⟩
  refine ⟨{
    v := f
    orth := ?_
    double := fun i g => G.double _ (haxis i g)
    layerA := ⟨fun i g => (haxis i g).form, fun p hp => hcover _ ⟨p, hp, rfl⟩⟩
    layerB := ⟨fun i g => F.transfer (haxis i g).form,
      fun p hp => hcover _ (F.swap.transfer ⟨p, hp, rfl⟩)⟩
    part := ?_
    integral := one_block hrel
  }⟩
  · intro i g j h
    rw [G.orth _ _ (haxis i g).form (haxis j h)]
    have he : f i g = f j h ↔ i = j ∧ g = h := ⟨hinj i g j h, by rintro ⟨rfl, rfl⟩; rfl⟩
    simp only [he]
  · intro p hp
    have hlen : L.normNat p = (chosen L (axesList f) p).length := by
      apply Rat.natCast_inj.mp
      rw [← G.total_dot_part H hp, ← hsum, L.dotQ_ofInt, show L.dotI w p = L.normI p from hp,
        ← L.normNat_cast, Rat.intCast_natCast]
    have he := G.eq_chosen H hlen
    rw [chosen_axesList] at he
    exact ⟨_, (hrel _).mp ⟨p, he⟩, he.trans (total_mask _ _)⟩

end FJ.Lattices.LongShadows.IntLattice.Blocks
