import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedWindow

/-! Transfer all the disjoint copies for a vertex by using one
stored permutation for each image diagram. -/

namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable {M N κ : Type 1} [Index M]

open CountableGround.Closure
namespace Setup
variable {S : Setup M N}
namespace Suborder

namespace Frame
variable {R : Frame S}

variable {q : R.D} {r s : Above q} {v w : Vertex (Above q)}

open Ground
variable [Capacity M] {p : R.D}

variable {t : R.D} {i : R.I} {K : Type 1}

def near (p t : R.D) (i : R.I) := Final.Near p.val t.val (R.forget i)
def far (p t : R.D) (i : R.I) := Final.Far p.val t.val (R.forget i)

theorem batch (x : Ground.Batch S.ground (extend v) p.val t.val (R.forget i) K) :
    Nonempty (Ground.Batch R.ground v p t i K) := by
  let d : R.D := ⟨x.face,down t x.le⟩
  obtain ⟨c,b,k⟩ := copies (p:=p) (q:=v.root.val) (t:=d) x.copies x.whole
  refine ⟨⟨d,x.le,c,x.new,x.fresh,b,fun a => profile.mpr ?_⟩⟩
  rw [carriesI,k a _ x.new]
  exact x.profile _

theorem prepared (a : Full p) (b : Full q) (u : Along p q) :
    Prepared R.ground p (M × M) (window b).flat (near p) ∧
    Prepared R.ground p (M × M) (fun v => ¬(window b).flat v) (far p) := by
  have e := Setup.prepared (p:=p.val) (q:=q.val) a b u
  constructor
  · intro v h t i l
    obtain ⟨z⟩ := e.1 (extend v) ((flat b).mp h) t.val (R.forget i) l
    exact batch z
  intro v h t i l
  obtain ⟨z⟩ := e.2 (extend v) (fun m => h ((flat b).mpr m)) t.val (R.forget i) l
  exact batch z

abbrev payload (p q : R.D) (κ : Type 1) :=
  Data R.ground p q (H q) κ M S.slots S.D.A.P Full

def data (a : Full p) (b : Full q) (u : Along p q) (w : Size M κ) : payload p q κ where
  over := Tile.Along.below u
  pos := positions q
  chart := R.chart
  natural := R.natural
  wide := letI := w.fitsRows; R.wide
  pack := Classical.choose (S.rowSize w)
  inj := Classical.choose_spec (S.rowSize w)
  paths := paths q
  encoder := S.o.coder
  window := window b
  parents := parents b
  spread := spread a b u
  near := near p
  far := far p
  lower := (prepared a b u).1.choices
  upper := (prepared a b u).2.choices
  above₁ := fun _ _ h => h.2.1
  above₂ := fun _ _ h => h.2.1
  retained := fun r t i h f m n =>
    (Setup.freeze (p:=p.val) (q:=q.val) a b u w (fun _ h => ⟨_,Classical.choose_spec h⟩)).retained
      (up r) t.val (R.forget i) h f m n
  classify := fun t i h f m n y =>
    (Setup.freeze (p:=p.val) (q:=q.val) a b u w (fun _ h => ⟨_,Classical.choose_spec h⟩)).classify
      t.val (R.forget i) h f m n y
end Frame
end Suborder
end Setup
end
end DiagramStage.Construction

#print axioms DiagramStage.Construction.Setup.Suborder.Frame.data
