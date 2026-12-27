import FJ.Combinatorics.HadamardOrders.DenseClock
import FJ.Combinatorics.HadamardOrders.SymmetricBlocks
import FJ.Combinatorics.HadamardOrders.Rules

/-! Compatibility of the two diagonal inputs and the two bands
at all packet lengths. The output has 256 times the packet width
many internal coordinates at each site. -/
namespace Skew.Band
open Index Poly Evaluation Numbering
open scoped Classical
private local instance (n : Nat) : Index (Bits n) := bitsIndex n
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000

variable {α β : Type} [Index α] [DecidableEq α] [Index β] [DecidableEq β]
  {t q : Int} {r b L : Nat} {U : Mat α} {A : Mat (Bool × α)}
  {V : Fin r → Mat (Bool × β)} {T : Mat β}

def forward (U : Mat α) (T : Mat β) (V : Fin r → Mat (Bool × β)) :=
  ribbon U (fun i => after T (V i))

def backward (U : Mat α) (T : Mat β) (V : Fin r → Mat (Bool × β)) :=
  ribbon U (fun i => before T (V (rev i)))

theorem link_ribbon (h : Mirror U A t) (T : Mat β) (V : Fin r → Mat (Bool × β)) :
    (lift A ⊗ (T ⊗ F)) * forward U T V =
    backward U T V * (second U A r ⊗ (T ⊗ F)) := by
  rw [forward,backward,ribbon,ribbon,← mul_total,← total_mul]
  conv => rhs; rw [← sum_flip rev rev_rev]
  apply total_congr
  intro i
  rw [tensor_mul,tensor_mul,h.link,swap_expand,rev_rev]

theorem link_pair (h : Mirror U A t) (p : Plain V) (w : Norm T q) (e : Tᵀ = T)
    (t0 : t ≠ 0) (q0 : q ≠ 0) :
    Pair (lift A ⊗ (T ⊗ F)) (second U A r ⊗ (T ⊗ F))
      (forward U T V) (backward U T V) (t*4*(q*8)) (8*(2*r*q*4)) := by
  have x : t*4 ≠ 0 := Int.mul_ne_zero t0 (by decide)
  have y : q*8 ≠ 0 := Int.mul_ne_zero q0 (by decide)
  exact complete_pair (Int.mul_ne_zero x y)
    (by rw [tr_tensor,tr_tensor,e,F_symm,symmetric_lift,h.symm])
    (by rw [tr_tensor,tr_tensor,e,F_symm,h.second_symm])
    (tensor_norm (lift_norm h.gram) (tensor_norm w F_norm))
    (tensor_norm (h.second_norm r) (tensor_norm w F_norm))
    (ribbon_norm h.rot (after_normal p w))
    (link_ribbon h T V)

abbrev PanelIndex (β : Type) := Eight × Eight × β × Eight

def siteOrder (x : (Bool × α) × PanelIndex β) : Bool × Eight × Core α (β × Eight) :=
  (x.1.1,x.2.1,(x.1.2,x.2.2.1),x.2.2.2)

theorem site_unique : Unique (siteOrder (α:=α) (β:=β)) := by
  refine Unique.inv _ (fun x => ((x.1,x.2.2.1.1),x.2.1,x.2.2.1.2,x.2.2.2)) ?_ ?_ <;>
    intro i <;> rfl

def area (r : Nat) (i j : Bool × Fin L) : Bool :=
  if i.1 = j.1 then true else if i.1 then decide (delta j.2 i.2 < r)
  else decide (delta i.2 j.2 < r)

structure Label {σ κ : Type} [Index σ] [DecidableEq σ] [Index κ] [DecidableEq κ]
    (M : Mat (σ × κ)) (m : σ → σ → Bool) (a : Int) : Prop where
  symm : Mᵀ = M
  gram : Norm M a
  signs : OnMask M (fun i j => m i.1 j.1)

theorem make_label {S : Mat (Fin L)} {D : Mat (Bool × Fin L)}
    (l : 0 < L) (a : r ≤ L) (s : Step S) (d : Full D)
    (h : Mirror S D (2*L)) (p : Plain V) (w : Norm T q)
    (e : Tᵀ = T) (f : Full T) (q0 : q ≠ 0) :
    ∃ M : Mat ((Bool × Fin L) × PanelIndex β),
      Label M (area r) (512*q*((L:Int)+r)) := by
  have pair := link_pair h p w e (by omega) q0
  have sf := signs_tensor f (show Full F from F_signs)
  have a0 := signs_tensor (lifted_sign d) sf
  have a1 := signs_tensor (picked_sign (s.rotated d (r-1))) sf
  have b0 := band_mask s a (fun i => after T (V i))
    (fun i => lifted_sign (dense_right (p.2 i).1 f))
  have b1 := band_mask s a (fun i => before T (V (rev i)))
    (fun i => picked_sign (dense_left (p.2 (rev i)).2 f))
  obtain ⟨sym,g,z⟩ := diagonal_label pair a0 a1 b0 b1
  have wt : (8 : Int)*(2*L*4*(q*8)) + 8*(8*(2*r*q*4)) = 512*q*((L:Int)+r) := by
    rw [Int.mul_add]
    simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    rfl
  rw [wt] at g
  refine ⟨change siteOrder _,replace_tr siteOrder _ |>.trans (congrArg (change siteOrder) sym),
          norm site_unique (norm_of_rows g),?_⟩
  exact fun i j => z (siteOrder i) (siteOrder j)

theorem from_rules {S : Mat (Fin L)} {D : Mat (Bool × Fin L)} {p : Bool}
    (l : 0 < L) (a : r ≤ L) (s : Step S) (d : Full D)
    (h : Mirror S D (2*L)) (z : Derives p (b+1) r) :
    ∃ M : Mat ((Bool × Fin L) × PanelIndex (Bits b)),
      Label M (area r) (512*2^b*((L:Int)+r)) := by
  obtain ⟨P,g⟩ := z.packet
  obtain ⟨T,e,k,f⟩ := Sym.walsh_exists b
  exact make_label l a s d h g.plain (norm_of_rows (by rw [e]; exact k)) e f
    (by exact Int.ne_of_gt (Int.pow_pos (by decide)))

end Skew.Band
