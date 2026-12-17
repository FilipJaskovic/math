import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.ClauseOrbit

/-! The ground graphs use supported old tables and genuine actions on
labels and packets. This section does not quantify over generic arrays. -/
namespace DiagramForcing
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open DiagramSelection LocalClasses
noncomputable section

variable {D I G κ : Type 1} [Order D] [Group G] [Action G I] [Action G D] [OrderedAction G D]
variable {J : Ground D I G} {q : D} {g : G} {F F' : I → κ → Bool}

namespace Ground
variable {H Ω M V A : Type 1} {full : D → Prop} [Group H] [Action H Ω] [Action H I]
  [Action H (Above q)] [OrderedAction H (Above q)]
variable {p : D}

open Language Clauses

namespace Fixing

variable (L : Fixing J q H)
  (faith : ∀ g h : G, (∀ i : I, g • i = h • i) → g = h)

omit [OrderedAction H (Above q)] in
def rotate (a : H) (w : Table J κ) := send (L.perm a) w

omit [OrderedAction H (Above q)] in
theorem rotation : (∀ g h : G, (∀ i : I, g • i = h • i) → g = h) →
    Moves (L.rotate (κ:=κ)) := by
  intro ext
  constructor
  · intro w
    have e : L.perm 1 = 1 := ext _ _ fun i => by
      rw [← L.index,Action.ident,Action.ident]
    unfold rotate
    rw [e,sendIdent]
  · intro a b w
    have e : L.perm (a*b) = L.perm a * L.perm b := ext _ _ fun i => by
      rw [← L.index,Action.compose,Action.compose,← L.index,← L.index]
    unfold rotate
    rw [e,sendMul]

variable {P : Type 1} [Action H P]

def admit (N : Stock J κ) (r : Above q) (w : Table J κ) :=
  N.allows w ∧ Supports r.val w

omit [OrderedAction H (Above q)] in
theorem admit_move (N : Stock J κ) (m : N.Stable)
    (a : H) (r : Above q) (w : Table J κ) (d : admit N r w) :
    admit N (a • r) (L.rotate a w) := by
  refine ⟨m _ d.1,?_⟩
  rw [L.acts]
  exact d.2.move _

def gate (N : Stock J κ) (E : Clauses P (Above q) (Table J κ) I) :
    Clauses P (Above q) (Table J κ) I :=
  fun b r w i => E b r w i ∧ admit N r w

def translateRows (N : Stock J κ) (E : Clauses P (Above q) (Table J κ) I) :=
  orbit L.rotate (fun h i => h • i) (gate N E)

omit [OrderedAction H (Above q)] in
theorem oldTable (N : Stock J κ) (m : N.Stable) (E : Clauses P (Above q) (Table J κ) I)
    {b r w i} (k : L.translateRows N E b r w i) : admit N r w :=
  orbit_limit _ (admit N) (L.admit_move N m) (fun _ _ _ _ h => h.2) k

def translateLabels (H : Type 1) [Group H] {W I D : Type 1} [Action H W] [Action H D]
    [Action H P] [Action H I] (E : Clauses P D W I) :=
  orbit (fun (h : H) w => h • w) (fun h i => h • i) E


def orbitLists (N : Stock J κ) (s : Arrays.Grounds P (Above q) (Table J κ) I) :
    Arrays.Grounds P (Above q) (Table J κ) I where
  lowOut := L.translateRows N s.lowOut
  lowIn := translateLabels H s.lowIn
  highOut := L.translateRows N s.highOut
  highIn := translateLabels H s.highIn

include faith in
omit [OrderedAction H (Above q)] in
theorem rows_fixed (N : Stock J κ) (E : Clauses P (Above q) (Table J κ) I)
    (a : H) (b : P) (r : Above q) (w : Table J κ) (i : I) :
    L.translateRows N E (a • b) (a • r) (L.rotate a w) (a • i) ↔
      L.translateRows N E b r w i :=
  orbit_fixed (L.rotation faith) (authentic H I) a

omit [OrderedAction H (Above q)] in
theorem labels_fixed {W : Type 1} [Action H W] (E : Clauses P (Above q) W I)
    (a : H) (b : P) (r : Above q) (w : W) (i : I) :
    translateLabels H E (a • b) (a • r) (a • w) (a • i) ↔ translateLabels H E b r w i :=
  orbit_fixed (authentic H W) (authentic H I) a

end Fixing
end Ground
end
end DiagramForcing
open DiagramForcing.Ground.Fixing
#print axioms oldTable
#print axioms rows_fixed
#print axioms labels_fixed
