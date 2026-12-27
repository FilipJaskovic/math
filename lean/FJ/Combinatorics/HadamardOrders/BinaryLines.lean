import FJ.Combinatorics.HadamardOrders.Characters
import FJ.Combinatorics.HadamardOrders.Conjugation
/-! The two-orbit Paley conference matrix, with signed rotation and
conjugation derived from the projective representatives. -/
namespace Skew.Singer
open Lean.Grind Index Ext Band
set_option linter.unusedSectionVars false

namespace Chart
variable {F α : Type} [CommRing F] [Domain F] [Index F] {c : F} [NonSquare c]
   (C : Chart c α) [Index α] [DecidableEq α]

def signs (χ : F → Int) : Mat α := ⟨fun i j => χ (C.minor i j)⟩

theorem quadratic {χ : F → Int} (q : Binary C.unit χ) : Quadratic (C.signs χ) := by
  constructor
  · intro i j
    refine ⟨fun d => q.sign _ (C.apart d),fun h => ?_⟩
    have d := Classical.byContradiction h
    change χ (C.minor i j) = 0
    rw [(C.vanishes i j).mpr d,q.zero]
  · intro i j
    change χ (C.minor j i) = -χ (C.minor i j)
    rw [C.reverse,q.minus]
  · intro i j d
    obtain ⟨f,u,_,_,s⟩ := C.ratio d C.unit_order.nonzero
    refine ⟨f,u,fun x => ?_⟩
    obtain ⟨t,h,l,r⟩ := s x
    have a : χ C.unit = -1 := by
      have := q.power 1
      rw [Semiring.pow_one] at this; exact this
    change χ (C.minor i x) * χ (C.minor j x) +
      χ (C.minor i (f x)) * χ (C.minor j (f x)) = 0
    rw [l,r,q.prod,q.prod C.unit,q.prod t,a]
    rcases q.sign _ h with e|e <;> rw [e] <;> grind

end Chart

def position {L : Nat} (x : Point L) := 2*x.2.val + (if x.1 then 1 else 0)

def twoOrbits {F : Type} [CommRing F] [Index F] {c : F} {L : Nat}
    (γ : Ext c) (h : Order γ (size (Ext c)-1)) (l : size F+1 = 2*L) :
    Chart c (Point L) where
  gen := γ
  order := h
  pos := position
  lt := by
    rintro ⟨w,i⟩; cases w <;> simp [position] <;> omega
  inj := by
    rintro ⟨w,i⟩ ⟨v,j⟩; cases w <;> cases v <;> simp [position, Fin.ext_iff] <;> omega
  onto := by
    intro m hm
    refine ⟨(decide (m % 2 = 1),⟨m/2, by omega⟩),?_⟩
    simp [position]; split <;> omega

namespace Chart
variable {F : Type} [CommRing F] [Domain F] [Index F] {c : F} [NonSquare c]
   {L : Nat} (C : Chart c (Point L)) (p : ∀ i, C.pos i = position i)
   (l : size F+1 = 2*L)

def turn (x : Point L) : Nat := if x.2.val+1 = L then 1 else 0

include p l in
theorem turn_line (x : Point L) :
    C.gen ^ (2 : Nat) * C.line x =
      Ext.base (C.unit ^ turn x) * C.line (Band.advance x) := by
  unfold unit line
  rw [base_pow,← scalar_step,← pow_times,← Semiring.pow_add,← Semiring.pow_add]
  apply congrArg (C.gen ^ ·)
  simp only [p,position,Band.advance,Quartic.next,turn]
  by_cases e : x.2.val+1 = L <;> simp [e] <;> omega

include p l in
theorem reflected (x : Point L) :
    conj (C.line x) = Ext.base (C.unit ^ (C.pos x-1)) * C.line (invert x) := by
  have b := C.lt x
  have v : C.pos (invert x) = if C.pos x = 0 then 0 else size F+1-C.pos x := by
    rcases x with ⟨w,i⟩
    cases w <;> simp [p,position,invert] <;> (repeat' first | split | omega)
  unfold unit line
  rw [← frobenius,← pow_times,base_pow,← scalar_step,← pow_times,← Semiring.pow_add,v]
  apply congrArg (C.gen ^ ·)
  cases e : C.pos x with
  | zero => simp
  | succ n =>
    rw [if_neg (by omega),Nat.add_sub_cancel]
    have hn : n ≤ size F := by omega
    rw [show size F+1-(n+1)=size F-n by omega]
    have t : size F = n + (size F-n) := (Nat.add_sub_of_le hn).symm
    rw [Nat.add_mul,Nat.one_mul,Nat.succ_mul,Nat.mul_comm n (size F)]
    omega

include p in
theorem twist_parity (x : Point L) : parity (C.pos x-1) = twist x := by
  rcases x with ⟨w,i⟩
  cases w <;> simp [parity,p,twist,position] <;> (repeat' first | split | omega)

include p l in
theorem projective {χ : F → Int} (q : Binary C.unit χ) : Projective (C.signs χ) := by
  refine ⟨C.quadratic q,?_,?_⟩
  · intro i j
    have h := det_mul (C.gen ^ (2 : Nat)) (C.line i) (C.line j)
    have r : norm (C.gen ^ (2 : Nat)) = C.unit ^ (2 : Nat) := by
      rw [Semiring.pow_succ,Semiring.pow_one,norm_mul,Semiring.pow_succ,Semiring.pow_one]; rfl
    rw [C.turn_line p l,C.turn_line p l,det_left,det_right,r] at h
    have w : ∀ x : Point L, parity (turn x) = wrapAt x := by
      intro x; unfold turn wrapAt wrap; split <;> rfl
    have e := congrArg χ h
    rw [q.prod,q.prod (C.unit ^ turn j),q.prod (C.unit ^ (2 : Nat)),q.power,q.power,
        q.power,w,w,show parity 2 = 1 from rfl,Int.one_mul,← Int.mul_assoc] at e
    exact e
  · intro i j
    have h := det_conj (C.line i) (C.line j)
    rw [C.reflected p l,C.reflected p l,det_left,det_right] at h
    have e := congrArg χ h
    rw [q.prod,q.prod (C.unit ^ (C.pos j-1)),q.power,q.power,q.minus,
        C.twist_parity p,C.twist_parity p,← Int.mul_assoc] at e
    exact e

end Chart

theorem binary_lines {p L : Nat} (a : Prime p) (e : p % 4 = 3) (l : p+1 = 2*L) :
    ∃ C : Mat (Point L), Projective C := by
  letI : NeZero p := a.neZero
  letI : Domain (Fin p) := a.domain
  obtain ⟨c,u⟩ := nonSquare_exists (F:=Fin p) (p/2) (by rw [size_fin]; omega)
  letI : NonSquare c := u
  obtain ⟨γ,h⟩ := primitive (Ext c)
  have f : size (Fin p)+1 = 2*L := by rwa [size_fin]
  let C := twoOrbits γ h f
  obtain ⟨χ,q⟩ := binary_character C.unit_order (by rwa [size_fin])
  exact ⟨_,C.projective (fun _ => rfl) f q⟩

end Skew.Singer
