import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Previous

/-!
Input for one probe in the previous diagram system. The increasing
sequence starts at a vertical position. Its activation path may start
above 1, so both variants of the horizontal path begin with an extra 1.
-/
namespace DiagramStage
open LiftedProbe DiagramAlignments HorizontalProbe HorizontalWords LiftedIntervals
open Monoid
open Order (trans)
attribute [local instance] mode
noncomputable section

variable {P T : Type 1} [Monoid T] [Joins T] [Order P] [Mul P] [System P T] {A : Path T}
open DiagramStage.System (endpt root)
open Marker

/-- If horizontal is true, one row has reached the root of alpha.
For the other version the initial generator itself is active. -/
structure Request (P T : Type 1) [Monoid T] [Order P] [Mul P] [System P T] where
  alpha : P
  beta : P
  ret : P
  fullA : root alpha = endpt alpha
  fullB : root beta = endpt beta
  fullE : root ret = endpt ret
  b : endpt beta ≠ 1
  e : endpt ret ≠ 1
  row : Nat → P
  first : endpt (row 0) = 1
  under : ∀ i, row i ≤ alpha
  mono : ∀ {i j}, i ≤ j → row i ≤ row j
  horizontal : Bool
  reached : horizontal = true → ∃ i, root (row i) = root alpha

namespace Request
variable (D : Request P T)
section
omit [Joins T]

def pathVal (i : Nat) :=
  if D.horizontal then endpt (D.row i) else root (D.row i)

theorem increases {i j} (k : i ≤ j) : D.pathVal i ≤ D.pathVal j := by
  unfold pathVal
  split
  · exact System.hor (D.mono k)
  exact System.active (D.mono k)

theorem underTop (i : Nat) : D.pathVal i ≤ endpt D.alpha := by
  unfold pathVal
  split
  · exact System.hor (D.under i)
  exact trans (System.active (D.under i)) (leOfEq D.fullA)

theorem endPath (i : Nat) : endpt (D.row i) ≤ D.pathVal i := by
  unfold pathVal
  split
  · exact Order.rfl
  exact System.bound _

def path : Path T where
  cut := fun n => Nat.casesOn n 1 D.pathVal
  h := endpt D.alpha
  b := endpt D.beta
  e := endpt D.ret
  properB := D.b
  properE := D.e
  first := rfl
  up := by
    intro i j k
    cases i with
    | zero => exact HorizontalProbe.initial _
    | succ i =>
      cases j with
      | zero => contradiction
      | succ j => exact D.increases (Nat.le_of_succ_le_succ k)
  bound := by
    intro i
    cases i with
    | zero => exact HorizontalProbe.initial _
    | succ i => exact D.underTop i

theorem atIndex (i : Nat) : D.path.ofOld (D.pathVal i) ≤ D.path.m :=
  (D.path.stages _).mpr ⟨i+1,Order.rfl⟩

theorem fit : System.fits D.alpha D.ret := by
  unfold System.fits Composable
  rw [D.fullA]
  exact append _ _

def stop := D.alpha * D.ret

theorem stopEnd : endpt D.stop = endpt D.alpha * endpt D.ret := System.mulEnd D.fit
theorem stopRoot : root D.stop = endpt D.stop :=
  (System.mulRoot D.fit).trans (by rw [D.fullE,D.stopEnd])

theorem gap : ¬root D.stop ≤ endpt D.alpha := by
  rw [D.stopRoot,D.stopEnd]
  exact fun h => D.e (smaller h)

def base (p : P) : Prev P D.path := ⟨p⟩

end

theorem profile {d : D.path.Carrier} (h : Step.prior d) (l : d ≤ D.path.m) :
    ∃ i, d ≤ D.path.ofOld (D.pathVal i) := by
  obtain ⟨x,rfl⟩ := h
  obtain ⟨i,m⟩ := (D.path.stages x).mp l
  cases i with
  | zero => exact ⟨0,(compare D.path).mpr (trans m (HorizontalProbe.initial _))⟩
  | succ i => exact ⟨i,(compare D.path).mpr m⟩

theorem baseEnd (p : P) : Data.hor (D.base p) = D.path.ofOld (endpt p) := rfl
theorem baseRoot (p : P) : Data.act (D.base p) = D.path.ofOld (root p) := rfl

local instance plan : Plan (Prev P D.path) D.path.Carrier where
  beta := D.base D.beta
  betaEnd := rfl
  betaRoot := congrArg D.path.ofOld D.fullB
  target := D.base D.stop
  full := congrArg D.path.ofOld D.stopRoot
  mark := D.path.m
  fresh := ⟨_,rfl⟩
  stop := D.path.stop.trans (congrArg D.path.ofOld D.stopEnd.symm)
  row i := D.base (D.row i)
  mono k := D.mono k
  under i := (show D.row i ≤ D.stop from Order.trans (D.under i) (System.extend D.fit))
  visible i := trans ((compare D.path).mpr (D.endPath i)) (D.atIndex i)
  enabled := D.horizontal = false
  ready := by
    intro v i
    have k := D.atIndex i
    simp only [pathVal,v,Bool.false_eq_true,if_false] at k
    exact k

theorem datum : Datum (D.base D.alpha) where
  below i := D.under i
  full := congrArg D.path.ofOld D.fullA
  top := System.extend D.fit
  later := fun l => D.gap ((compare D.path).mp l)


abbrev New := Position (Prev P D.path) D.path.Carrier

def includeOld (p : P) : D.New := Position.old (D.base p)

theorem inclusion {p q : P} : D.includeOld p ≤ D.includeOld q ↔ p ≤ q :=
  Position.oldOrder

theorem mapped {p q : P} (k : System.fits p q) :
    D.includeOld (p*q) = D.includeOld p * D.includeOld q :=
  Position.oldMul (Prev.fits.mpr k)

@[instance_reducible] def stage : System D.New D.path.Carrier :=
  Position.system (Prev P D.path)

theorem openData (l : D.horizontal = false) : Start (Prev P D.path) :=
  ⟨congrArg D.path.ofOld D.first,l⟩

theorem openRecord (l : D.horizontal = false) :
    Recorded (D.includeOld D.alpha) (D.openData l).free (D.includeOld D.stop)
      (fun i => D.includeOld (D.row i)) := by
  apply openResult D.datum
  intro d h t
  obtain ⟨i,k⟩ := D.profile h t
  simp only [pathVal,l,Bool.false_eq_true,if_false] at k
  exact ⟨i,k⟩

theorem closedRecord (l : D.horizontal = true) :
    HorizontalRecord (D.includeOld D.alpha) (closed (Prev P D.path)) (D.includeOld D.stop)
      (fun i => D.includeOld (D.row i)) := by
  apply closedResult D.datum
  · obtain ⟨i,k⟩ := D.reached l
    exact ⟨i,congrArg D.path.ofOld k⟩
  intro d h t
  obtain ⟨i,k⟩ := D.profile h t
  simp only [pathVal,l,if_true] at k
  exact ⟨i,k⟩

/-- Construct the new system and witness in a single step. -/
theorem realize :
    ∃ m : D.New, m.endpt = D.path.m ∧
      (D.horizontal = false → m.root = D.path.m) ∧
      (D.horizontal = true → m.root = D.path.ofOld (endpt D.stop)) ∧
      Fits m (D.includeOld D.beta) ∧ m * D.includeOld D.beta = D.includeOld D.stop ∧
      Recorded (D.includeOld D.alpha) m (D.includeOld D.stop)
        (fun i => D.includeOld (D.row i)) ∧
      (D.horizontal = true → HorizontalRecord (D.includeOld D.alpha) m
        (D.includeOld D.stop) (fun i => D.includeOld (D.row i))) := by
  cases h : D.horizontal with
  | false =>
    let z := D.openData h
    exact ⟨z.free,rfl,fun _ => rfl,by intro; contradiction,
      z.fitsFree,z.freeProduct,D.openRecord h,by intro; contradiction⟩
  | true =>
    let Q := Prev P D.path
    have k := D.closedRecord h
    exact ⟨closed Q,rfl,by intro; contradiction,fun _ => congrArg D.path.ofOld D.stopRoot,
      Marker.fits Q,Marker.product Q,k.toRecorded,fun _ => k⟩

end Request
end
end DiagramStage
#print axioms DiagramStage.Request.stage
#print axioms DiagramStage.Request.realize
