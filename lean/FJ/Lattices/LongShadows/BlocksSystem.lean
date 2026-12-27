import FJ.Lattices.LongShadows.BlocksFlip
import FJ.Lattices.LongShadows.BlocksFrame
import FJ.Lattices.LongShadows.BlocksTriangles
import FJ.Lattices.LongShadows.Fano

/-!
# Recovery from the projected moments

The indexed triangle and quadratic-moment statements apply to every
leading list. Passing to lists of vectors makes the flip and selector
arguments available on unions of axes from different lists.
-/

namespace FJ.Lattices.LongShadows.IntLattice.Blocks

open Classical

variable {n k : Nat} {L : IntLattice n} {a b w : IntVec n}

/-- Assemble the incidence data from the projected moments, classify
the binary labels and recover the full first layer. -/
theorem recover (F : Families L a b w) (hd : L.sigma w = 3 * k) (hn : L.normNat w = 7 * k)
    (hproj : ∀ T : L.LeadingList a b w (L.sigma w),
      Nonempty (Circuits.Triangles T.H k) ∧ Quadratics T) :
    Nonempty (L.HammingFrame a b w k) := by
  have G := F.geometry fun T i => (Classical.choice (hproj T).1).two i
  let S : Fano.System (RatVec n) k := {
    active := Active L a w
    lead := Lead L a w
    rel := Rel
    exists_lead := F.exists_lead
    active_iff := fun _ => Iff.rfl
    lead_spec := fun hs => ⟨F.nodup hs, hs.length_eq.trans hd⟩
    bound := fun _ hs ha => Nat.le_trans (G.bound ⟨hs, ha⟩) (Nat.le_of_eq hn)
    lead_perm := fun h hs => hs.perm h
    rel_perm := fun h hs => hs.perm h
    rel_nil := rel_nil
    rel_cancel := fun hs => hs.cancel
    rel_double := fun _ hv => G.rel_double hv
    triangles := by
      intro s hs
      obtain ⟨T, rfl⟩ := F.representatives hs
      exact listed_triangles (Classical.choice (hproj T).1)
    replace := by
      intro s hs
      obtain ⟨T, rfl⟩ := F.representatives hs
      exact listed_replace (Classical.choice (hproj T).1) (hproj T).2
    flip := fun _ hs ha hr _ ht => G.flip ⟨hs, ha⟩ hr ht (F.nodup ht)
    selector := fun _ hs ha hl he => G.selector ⟨hs, ha⟩ (by omega) he
  }
  obtain ⟨f, hact, hinj, hrel⟩ := S.classify
  exact G.frame F hn hact hinj hrel

end FJ.Lattices.LongShadows.IntLattice.Blocks
