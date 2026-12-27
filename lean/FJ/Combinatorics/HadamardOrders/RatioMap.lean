import FJ.Combinatorics.HadamardOrders.Lines
import FJ.Combinatorics.HadamardOrders.Numbering
/-! Multiplying one coordinate of the projective line scales the ratio
of two prescribed minors. -/
namespace Skew.Singer
open Lean.Grind Index Ext Numbering
set_option linter.unusedSectionVars false

theorem finite_perm {α : Type} [Index α] [DecidableEq α] (f : α → α)
    (inj : ∀ i j, f i = f j → i = j) : Unique f := by
  intro y
  have t := contains_all (elems.map f)
    (distinct_image nodup (fun i _ j _ => inj i j))
    (by rw [List.length_map]; exact Nat.le_refl _) y
  obtain ⟨x,_,e⟩ := List.mem_map.mp t
  exact ⟨x,fun z => ⟨fun h => inj z x (h.trans e.symm),fun h => h ▸ e⟩⟩

namespace Ext
variable {F : Type} [CommRing F] {c : F}

def dilate (a : F) (u v z : Ext c) :=
  base (a*det u z) * v + base (det z v) * u

theorem dilate_left (a : F) (u v z : Ext c) :
    det u (dilate a u v z) = a * det u v * det u z := by
  rw [dilate,det_add,det_right,det_right,det_self]; grind

theorem dilate_right (a : F) (u v z : Ext c) :
    det v (dilate a u v z) = det u v * det v z := by
  rw [dilate,det_add,det_right,det_right,det_self,det_swap u v,det_swap v z]; grind

theorem dilate_det (a : F) (u v z w : Ext c) :
    det (dilate a u v z) (dilate a u v w) = a*det u v*det u v*det z w := by
  have l := dilate_left a u v z
  have r := dilate_right a u v z
  rw [det_swap,dilate,det_swap,det_add,det_right,det_right,
     det_swap v,det_swap u,r,l]
  unfold det; grind

end Ext

namespace Chart
variable {F α : Type} [CommRing F] [Domain F] [Index F] {c : F} [NonSquare c]
   (C : Chart c α) [Index α] [DecidableEq α]

theorem ratio {i j : α} (d : i ≠ j) {a : F} (h : a ≠ 0) :
    ∃ f : α → α, Unique f ∧ f i = i ∧ f j = j ∧
      ∀ z, ∃ t : F, t ≠ 0 ∧ C.minor i (f z) = a*t*C.minor i z ∧
                            C.minor j (f z) = t*C.minor j z := by
  let T (z : α) := dilate a (C.line i) (C.line j) (C.line z)
  have D := C.apart d
  have dt : ∀ x y, det (T x) (T y) = a*C.minor i j*C.minor i j*C.minor x y :=
    fun x y => dilate_det a _ _ _ _
  have imp : ∀ x y, det (T x) (T y) = 0 → x = y := by
    intro x y e
    rw [dt] at e
    exact Classical.byContradiction fun ne =>
      Domain.prod (Domain.prod (Domain.prod h D) D) (C.apart ne) e
  have nz : ∀ x, T x ≠ 0 := by
    intro x e
    have r : ∀ y, x = y := fun y => imp x y (by
      rw [e]; simp only [det,zero_re,zero_im]; grind)
    exact d ((r i).symm.trans (r j))
  obtain ⟨f,s⟩ := Classical.axiomOfChoice (fun x => C.scale_line (nz x))
  have g : Unique f := by
    apply finite_perm
    intro x y e
    obtain ⟨b,_,u⟩ := s x
    obtain ⟨k,_,v⟩ := s y
    apply imp
    rw [u,v,e,det_left,det_right,det_self]; grind
  have test : ∀ z, ∃ t : F, t ≠ 0 ∧ C.minor i (f z) = a*t*C.minor i z ∧
                            C.minor j (f z) = t*C.minor j z := by
    intro z
    obtain ⟨b,p,e⟩ := s z
    obtain ⟨u,v⟩ := inv_exists p
    have un : u ≠ 0 := fun eq => Domain.nz (F:=F) (by rw [← v,eq,Semiring.mul_zero])
    have l : b * C.minor i (f z) = a*C.minor i j*C.minor i z := by
      unfold minor; rw [← det_right,← e]; exact dilate_left a _ _ _
    have r : b * C.minor j (f z) = C.minor i j*C.minor j z := by
      unfold minor; rw [← det_right,← e]; exact dilate_right a _ _ _
    refine ⟨u*C.minor i j,Domain.prod un D,?_,?_⟩
    · apply cancel p; rw [l]; grind
    · apply cancel p; rw [r]; grind
  refine ⟨f,g,?_,?_,test⟩
  · obtain ⟨_,_,u,_⟩ := test i
    exact ((C.vanishes i (f i)).mp (by rw [u,(C.vanishes i i).mpr rfl]; grind)).symm
  · obtain ⟨_,_,_,v⟩ := test j
    exact ((C.vanishes j (f j)).mp (by rw [v,(C.vanishes j j).mpr rfl]; grind)).symm

end Chart
end Skew.Singer
