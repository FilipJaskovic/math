import FJ.Combinatorics.HadamardOrders.Characters
import FJ.Combinatorics.HadamardOrders.NamedPieces
/-! The two conference phases from the same clock, including the
boundary terms in the lifted rotation. -/
namespace Skew.Singer
open Lean.Grind Index Ext Quartic
set_option linter.unusedSectionVars false

def degree (s : Bool) : Nat := if s then 1 else 2
def flip (s : Bool) : Nat := if s then 2 else 1

theorem flip_value (s : Bool) : Fin.ofNat 4 (degree s * flip s) = 2 := by cases s <;> rfl
theorem neg_value (s : Bool) :
    Fin.ofNat 4 (2 * degree s) = if s then 2 else 0 := by cases s <;> rfl
theorem unit_value (s : Bool) : Fin.ofNat 4 (degree s * 1) = jump s := by cases s <;> rfl

def oneOrbit {F : Type} [CommRing F] [Index F] {c : F} {L : Nat}
    (γ : Ext c) (h : Order γ (size (Ext c)-1)) (l : size F+1 = L) :
    Chart c (Fin L) where
  gen := γ
  order := h
  pos := Fin.val
  lt := fun i => by rw [l]; exact i.isLt
  inj := fun _ _ e => Fin.ext e
  onto := fun m hm => ⟨⟨m,by omega⟩,rfl⟩

namespace Chart
variable {F α : Type} [CommRing F] [Domain F] [Index F] {c : F} [NonSquare c]
  (C : Chart c α) [Index α] [DecidableEq α]

def phases (χ : F → Phase) (i j : α) := χ (C.minor i j)

theorem ratios {s : Bool} {χ : F → Phase} (p : PhaseLaw C.unit (degree s) χ) :
    Ratios s (C.phases χ) := by
  constructor
  · intro i j h
    unfold phases
    rw [C.reverse,p.neg (C.apart h),neg_value]
  · intro i j d
    obtain ⟨f,u,a,b,t⟩ := C.ratio d (pow_ne C.unit_order.nonzero (flip s))
    refine ⟨f,u,a,b,fun z zi zj => ?_⟩
    obtain ⟨k,kn,l,r⟩ := t z
    have y := pow_ne C.unit_order.nonzero (flip s)
    have i0 := C.apart (Ne.symm zi)
    have j0 := C.apart (Ne.symm zj)
    unfold phases
    rw [l,r,p.prod (Domain.prod y kn) i0,p.prod y kn,p.prod kn j0,p.power,flip_value]
    grind

variable {L : Nat} (U : Chart c (Fin L)) (p : ∀ i, U.pos i = i.val)
  (l : size F+1 = L)

def overflow (i : Fin L) := if i.val+1=L then 1 else 0

include p l in
theorem next_line (i : Fin L) :
    U.gen * U.line i =
      Ext.base (U.unit ^ overflow i) * U.line (Quartic.next i) := by
  unfold unit line
  rw [base_pow,← scalar_step,← pow_times,← Semiring.pow_add,CommSemiring.mul_comm U.gen,← Semiring.pow_succ]
  apply congrArg (U.gen ^ ·)
  simp only [p,Quartic.next,overflow]
  by_cases e : i.val+1=L <;> simp [e] <;> omega

theorem phase_wrap (s : Bool) (i : Fin L) :
    wrapPhase s (decide (i.val+1=L)) =
      0 - Fin.ofNat 4 (degree s * overflow i) := by
  by_cases e : i.val+1=L <;> cases s <;> simp [wrapPhase,e,overflow] <;> rfl

include p l in
theorem rotate {s : Bool} {χ : F → Phase} (q : PhaseLaw U.unit (degree s) χ) :
    Rotation s (U.phases χ) Quartic.next (fun x => decide (x.val+1=L)) := by
  constructor
  · intro i
    obtain ⟨j,h⟩ := Band.next_unique i
    exact ⟨j,(h j).mpr rfl⟩
  · intro i j; exact (Band.next_unique.eq i j).mp
  · intro i j d
    have h := det_mul U.gen (U.line i) (U.line j)
    rw [U.next_line p l,U.next_line p l,det_left,det_right] at h
    have nh : Quartic.next i ≠ Quartic.next j :=
      fun e => d ((Band.next_unique.eq _ _).mp e)
    have ni := pow_ne U.unit_order.nonzero (overflow i)
    have nj := pow_ne U.unit_order.nonzero (overflow j)
    have nv := U.apart nh
    have eq : χ (U.unit ^ overflow i * (U.unit ^ overflow j * U.minor (Quartic.next i)
        (Quartic.next j))) = χ (U.unit * U.minor i j) := congrArg χ h
    rw [q.prod ni (Domain.prod nj nv),q.prod nj nv,
        q.prod U.unit_order.nonzero (U.apart d),q.power,q.power] at eq
    have v : χ U.unit = jump s := by
      have k := q.power 1
      rwa [Semiring.pow_one,unit_value] at k
    unfold phases advance
    rw [phase_wrap,phase_wrap]
    rw [v] at eq
    grind

end Chart

theorem quartic_lines {p L : Nat} (a : Prime p) (e : p % 8 = 5) (l : p+1 = L) :
    CharacterData L := by
  letI : NeZero p := a.neZero
  letI : Domain (Fin p) := a.domain
  obtain ⟨c,u⟩ := nonSquare_exists (F:=Fin p) (p/2) (by rw [size_fin]; omega)
  letI : NonSquare c := u
  obtain ⟨γ,h⟩ := primitive (Ext c)
  have f : size (Fin p)+1 = L := by rwa [size_fin]
  let C := oneOrbit γ h f
  obtain ⟨χ,q⟩ := phase_character C.unit_order (by rwa [size_fin]) (degree false)
  obtain ⟨ψ,r⟩ := phase_character C.unit_order (by rwa [size_fin]) (degree true)
  exact ⟨_,_,C.ratios q,C.ratios r,C.rotate (fun _ => rfl) f q,C.rotate (fun _ => rfl) f r⟩

end Skew.Singer
