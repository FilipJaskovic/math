import FJ.Lattices.LongShadows.PackingProject
import FJ.Lattices.LongShadows.PackingLift
import FJ.Lattices.LongShadows.ProjectionAPI
import FJ.Lattices.LongShadows.DescentInterpolation

/-!
# Lemma 9.1 and the cost of projecting whole triangles

A mask surviving the positive sign product is itself a functional supported
on the negative positions. It is enough to know a list containing all its
possible positive weights. Only the stronger inequality uses closedness.
-/

namespace FJ.Lattices.LongShadows.IntLattice.LeadingList

open Classical FJ.BinaryShadows Circuits

variable {m n k : Nat} {L : IntLattice n} {a b w : IntVec n}
  {T : L.LeadingList a b w m} {P : List (Fin m)} {c : Word m} {ws : List Nat}

namespace Bulk

def Weights (H : IntVec m → Prop) (P : List (Fin m)) (c : Word m) (ws : List Nat) : Prop :=
  ∀ x, Functional H P x → (∀ i, x i = true → c i = true) →
    weight x = 0 ∨ weight x ∈ ws

variable (D : Bulk T P)

theorem deficit_W (hc : Functional T.H P c) :
    D.M.twistedDeficit (D.twist hc) D.W + weight c ≤ 2 * L.loss w := by
  simpa using D.face_W.deficit hc (mask_bound_w T P c)

theorem bounds_BW (hB : L.loss b = L.loss w) (hc : Functional T.H P c)
    (hs : Weights T.H P c ws) :
    2 * L.loss w ≤ D.M.twistedDeficit (D.twist hc) (addInt D.B D.W) ∧
    D.M.twistedDeficit (D.twist hc) (addInt D.B D.W) + weight c ≤
      2 * L.loss w + 2 * ws.length := by
  have hb : MaskBound T P (addInt b w) c ws := fun p hp =>
    hs _ (mask_functional (D.face_BW.allowed p hp))
  have hl := (D.M.thm_interpolate D.S.hb.1 D.S.hb.2.1 (D.twist hc)).2.2
  rw [D.loss_b, hB, D.loss_w] at hl
  have hu := D.face_BW.deficit hc hb
  rw [T.hb.2.2, hB] at hu
  omega

theorem closed_budget (hC : TwoPartBound) (hB : L.loss b = L.loss w)
    (hr : L.loss w = 2 * k) (hm : m = 3 * k) (hc : Functional T.H P c)
    (hp : Closed T.H P) :
    7 * L.loss w + L.loss w ≤
      2 * P.length + 3 * D.M.twistedDeficit (D.twist hc) D.W +
        D.M.twistedDeficit (D.twist hc) (addInt D.B D.W) := by
  have hh := hC D.M D.A D.B D.W (D.twist hc) D.S.hw (D.no_unit hp)
    D.S.ha D.S.hb D.S.hab D.S.hshort
  rw [D.loss_b, hB] at hh
  have := D.norm
  have := T.length_eq
  have := (L.sigma_parity T.hw).2
  omega

/-- If the weight bound exhausts the two-face lower bound, interpolation
in both orders identifies the two individual twisted deficits. -/
theorem equal_deficits (hB : L.loss b = L.loss w) (hc : Functional T.H P c)
    (hs : Weights T.H P c ws) (ht : 2 * ws.length ≤ weight c) :
    D.M.twistedDeficit (D.twist hc) D.B = D.M.twistedDeficit (D.twist hc) D.W ∧
      D.M.twistedDeficit (D.twist hc) (addInt D.B D.W) = 2 * L.loss w := by
  have h := D.bounds_BW hB hc hs
  have hb := D.M.thm_interpolate D.S.hb.1 D.S.hb.2.1 (D.twist hc)
  have he : addInt D.W D.B = addInt D.B D.W := by
    funext j
    exact Int.add_comm _ _
  have hw := D.M.thm_interpolate (a := D.W) (b := D.B) (by rw [he]; exact D.S.hb.1)
    ((D.M.dotI_comm _ _).trans D.S.hb.2.1) (D.twist hc)
  rw [D.loss_b, hB, D.loss_w] at hb
  rw [he, D.loss_b, hB, D.loss_w] at hw
  omega

theorem b_order_ge (hB : L.loss b = L.loss w) (hn : L.normNat b = 2 * L.loss w)
    (hc : Functional T.H P c) (hs : Weights T.H P c ws) (ht : 2 * ws.length ≤ weight c) :
    weight c ≤ D.M.twistedOrder (D.twist hc) D.B := by
  have h := D.deficit_W hc
  rw [← (D.equal_deficits hB hc hs ht).1, twistedDeficit, D.norm_B, hn] at h
  omega

/-- Projecting a closed union of triangles with two negatives in each
gives the exact order already on the external class. -/
theorem b_order (hC : TwoPartBound) (hB : L.loss b = L.loss w)
    (hr : L.loss w = 2 * k) (hm : m = 3 * k) (hn : L.normNat b = 2 * L.loss w)
    (hc : Functional T.H P c) (hs : Weights T.H P c ws) (ht : 2 * ws.length ≤ weight c)
    (hp : Closed T.H P) (hsz : 2 * P.length = 3 * weight c) :
    D.M.twistedOrder (D.twist hc) D.B = weight c := by
  have hh := D.closed_budget hC hB hr hm hc hp
  obtain ⟨he, he'⟩ := D.equal_deficits hB hc hs ht
  rw [← he, he', twistedDeficit, D.norm_B, hn] at hh
  have := D.M.twistedOrder_le_norm D.S.hb.left_shortest (D.twist hc)
  have := D.norm_B
  have := D.b_order_ge hB hn hc hs ht
  omega

end Bulk

/-- Lemma 9.1. The first selector inequality holds for arbitrary doubled
positions. The second requires a closed set of positions. -/
theorem selector (T : L.LeadingList a b w m) (hC : TwoPartBound) (hB : L.loss b = L.loss w)
    (hr : L.loss w = 2 * k) (hm : m = 3 * k)
    (ho : ∀ i j, L.dotQ (T.f i) (T.f j) = if i = j then 1 else 0) : Selector T.H := by
  intro P c ws hp h2 hc hs
  obtain ⟨D⟩ := Bulk.project ho hp h2
  have h := D.bounds_BW hB hc hs
  refine ⟨by omega, fun hclosed => ?_⟩
  have := D.deficit_W hc
  have := D.closed_budget hC hB hr hm hc hclosed
  omega

end FJ.Lattices.LongShadows.IntLattice.LeadingList
