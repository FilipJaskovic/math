import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.ActivatedGraphs

/-! Explicitly close a list of clauses under the support group.
On token alphabets carrying actions, a single union over the group
gives the same relation as closure under translations in either direction.
All of this construction is independent of any generic. -/

namespace LocalClasses
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open DiagramSelection DiagramForcing
noncomputable section

variable {D I W Z : Type 1} [Order D]

variable {G P : Type 1} [Group G] [Action G D] [Action G P]
namespace Clauses

structure Moves (s : G → W → W) : Prop where
  first : ∀ w, s 1 w = w
  act : ∀ g h w, s (g*h) w = s g (s h w)

theorem authentic (G W : Type 1) [Group G] [Action G W] : Moves (fun g : G => fun w : W => g • w) :=
  ⟨Action.ident,Action.compose⟩

variable {s : G → W → W} {t : G → Z → Z}
/-- One union of translates in the ground, with no reference to
sections, forcing values of assignments, or new functions. -/
def orbit (s : G → W → W) (t : G → Z → Z) (R : Clauses P D W Z) : Clauses P D W Z :=
  fun p r w z => ∃ g p' r' w' z', R p' r' w' z' ∧
    g • p' = p ∧ g • r' = r ∧ s g w' = w ∧ t g z' = z

variable (a : Moves s) (b : Moves t) {R : Clauses P D W Z} {p : P} {r : D} {w : W} {z : Z}

section
include a b
omit [Order D]

theorem orbit_move (g : G) (v : orbit s t R p r w z) :
    orbit s t R (g • p) (g • r) (s g w) (t g z) := by
  obtain ⟨h,p,r,w,z,k,rfl,rfl,rfl,rfl⟩ := v
  exact ⟨g*h,p,r,w,z,k,Action.compose _ _ _,Action.compose _ _ _,a.act ..,b.act ..⟩

theorem orbit_fixed (g : G) :
    orbit s t R (g • p) (g • r) (s g w) (t g z) ↔ orbit s t R p r w z := by
  refine ⟨fun u => ?_,orbit_move a b g⟩
  have y := orbit_move a b (Inv.inv g) u
  rw [cancelAct,cancelAct,← a.act,← b.act,Group.left_inv,a.first,b.first] at y
  exact y

theorem orbit_eq (R : Clauses P D W Z) :
    orbit s t R = Translates s t R := by
  funext p r w z
  apply propext
  constructor
  · rintro ⟨g,p,r,w,z,k,rfl,rfl,rfl,rfl⟩
    exact .forward g (.base k)
  intro h
  induction h with
  | base k => exact ⟨1,_,_,_,_,k,Action.ident _,Action.ident _,a.first _,b.first _⟩
  | forward g _ h => exact orbit_move a b g h
  | back g _ h => exact (orbit_fixed a b g).mp h

end

omit [Order D] in
theorem orbit_limit (R : Clauses P D W Z) (admitted : D → W → Prop)
    (stable : ∀ g r w, admitted r w → admitted (g • r) (s g w))
    (old : ∀ p r w z, R p r w z → admitted r w)
    (h : orbit s t R p r w z) : admitted r w := by
  obtain ⟨g,p',r',w',z',k,_,rfl,rfl,_⟩ := h
  exact stable _ _ _ (old _ _ _ _ k)

end Clauses
end
end LocalClasses
#print axioms LocalClasses.Clauses.orbit_eq
