import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.DiagramExistence
import FJ.SetTheory.PartitionPrinciple.Forcing.IndexSupply
import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.RecordSize
import FJ.SetTheory.PartitionPrinciple.Forcing.ConcretePaths
import FJ.SetTheory.PartitionPrinciple.Forcing.TileWindows
import FJ.SetTheory.PartitionPrinciple.Forcing.LocalInjections

/-!
A single choice of the two cardinal parameters fixes a two-sort
placement order with the required extensions, group and code sizes.
-/

namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable {M N κ : Type 1} [Index M] [Capacity M]


structure Setup (M N : Type 1) [Index M] (spec : Stage M → Prop := TwoSort) where
  D : Complete M spec
  o : Calendar M
  big : Larger M N

def setup (o : Calendar M) (h : Larger M N) : Setup M N := ⟨system o,o,h⟩

namespace Setup

abbrev labels (N : Type 1) := Bool × N
abbrev sort (N : Type 1) (x : labels N) := x.1
abbrev permutations (N : Type 1) := Perm (sort N)
section
variable {spec : Stage M → Prop} (S : Setup M N spec)
abbrev conditions := Tile S.D.A.P S.D.A.T (labels N) (sort N)
abbrev slots := S.D.A.T ⊕ S.D.A.P
abbrev rows (κ : Type 1) := S.D.A.P × S.slots × Bits S.slots κ

theorem slotSize : Size M S.slots := S.D.A.lowBound.sum S.D.A.highBound

theorem rowSize (w : Size M κ) : Size M (S.rows κ) :=
  S.D.A.highBound.records S.slotSize w

theorem fill : Fillable S.D.A.P S.D.A.T (sort N) :=
  reserve.fills S.big.reserve S.slotSize

theorem room : Tile.Room S.D.A.P S.D.A.T (permutations N) (sort N) :=
  reserve.room S.big.reserve S.slotSize

omit [Capacity M] in
theorem unit : source S.D.A.E = 1 := by
  apply Monoid.cancel (x := endpt S.D.A.E)
  rw [System.sourceEq,Monoid.mulOne,S.D.A.full]

def spare : Holes S.D.A.E M := S.D.spare

theorem extend (d : S.conditions) {U : labels N → Prop} (s : Size M (Subtype U)) :
    ∃ t, d ≤ t ∧ t.Full ∧ ∀ i, U i → t.contains i := by
  classical
  apply Tile.cover S.fill S.unit S.D.spare _ d
  obtain ⟨f,k⟩ := s
  refine ⟨fun x => if h : ∃ i, f i = x then some (Classical.choose h).val else none,?_⟩
  intro i h
  have e : ∃ y, f y = f ⟨i,h⟩ := ⟨_,rfl⟩
  exact ⟨f ⟨i,h⟩,by simp only [dif_pos e,k (Classical.choose_spec e)]⟩

abbrev group (q : S.conditions) := Club (permutations N) q

end

variable (S : Setup M N)

def ground : Ground S.conditions (labels N) (permutations N) :=
  Tile.ground S.fill S.D.two S.D.three S.room

theorem wide [FitsRows M κ] : S.ground.Wide κ Tile.Full :=
  Tile.wide S.fill S.D.two S.D.three S.room S.unit S.spare

def positions (q : S.conditions) : Ground.Positions S.ground q (S.group q) M :=
  Tile.positionsAt S.fill S.D.two S.D.three S.room q
    (Classical.choose S.slotSize) (Classical.choose_spec S.slotSize)


variable {S} {p q : S.conditions}

def window (u : q.Full) : Ground.Window S.ground q (S.group q) :=
  Tile.lens S.fill S.D.two S.D.three S.room u

def parents (u : q.Full) : Ground.Parents (window u) :=
  Tile.parentTest S.fill S.D.two S.D.three S.room u

theorem spread (a : p.Full) (b : q.Full) (u : p.Along q S.D.A.E) :
    Ground.Spread (parents b) M :=
  Final.spread a b u S.D.A.proper S.D.gauge S.D.rich

variable (S)
omit [Capacity M] in
theorem rich {K : Type 1} (h : Size M K) : Final.Rich S.D.A.E K := by
  obtain ⟨f,h⟩ := h
  intro d e
  obtain ⟨z⟩ := S.D.rich d e
  exact ⟨⟨z.atPos ∘ f,fun t _ => z.active t _,fun t _ => z.horizontal t _,
    fun _ => z.accepts _,fun _ => z.aligns _,fun n _ => z.includes n _,
    fun w a b _ j => z.profile w a b _ j,fun t w a b _ j => z.exactEnd t w a b _ j,
    fun _ _ u => z.different _ _ (fun l => u (h l))⟩⟩

variable {S}
theorem prepared (a : p.Full) (b : q.Full) (u : p.Along q S.D.A.E) :
    Ground.Prepared S.ground p (M × M) (window b).flat (Final.Near p) ∧
    Ground.Prepared S.ground p (M × M) (fun v => ¬(window b).flat v) (Final.Far p) :=
  let h := S.rich ((Size.same M).prod (Size.same M))
  ⟨Final.prepare_near a b u S.D.A.proper S.D.gauge h,
   Final.prepare_far a b u S.D.A.proper S.D.gauge h⟩

/-- Choose the orbit data before introducing any binary array. -/
def routes (q : S.conditions) (pv : Test.Pick (Vertex (Above q))) :
    Routes.Fixed (S.group q) (Above q) (labels N) :=
  Classical.choice (codedRoutes S.D.history S.D.gauge pv)

end Setup
end
end DiagramStage.Construction

#print axioms DiagramStage.Construction.Setup.wide
#print axioms DiagramStage.Construction.Setup.extend
#print axioms DiagramStage.Construction.Setup.prepared
#print axioms DiagramStage.Construction.Setup.spread
#print axioms DiagramStage.Construction.Setup.routes
