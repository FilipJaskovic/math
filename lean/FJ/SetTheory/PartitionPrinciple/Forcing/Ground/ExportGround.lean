import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.GroundConstruction
import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.GroundData

/-! The constructed order supplies the fixed data, the dense choice
between cases and the independent-copy bound at one support. -/

namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable {M N κ : Type 1} [Index M] [Capacity M]

namespace Setup
open Ground
variable {S : Setup M N} {p q : S.conditions}

abbrev payload (S : Setup M N) (p q : S.conditions) (κ : Type 1) :=
  Data S.ground p q (S.group q) κ M S.slots S.D.A.P Tile.Full

def freeze (a : p.Full) (b : q.Full) (u : p.Along q S.D.A.E)
    (w : Size M κ) (pv : Test.Pick (Vertex (Above q))) : S.payload p q κ where
  over := u.below
  pos := S.positions q
  chart := Tile.chart S.fill S.D.two S.D.three S.room
  natural := Tile.chartNatural
  wide := letI := w.fitsRows; S.wide
  pack := Classical.choose (S.rowSize w)
  inj := Classical.choose_spec (S.rowSize w)
  paths := routes q pv
  encoder := S.o.coder
  window := window b
  parents := parents b
  spread := spread a b u
  near := Final.Near p
  far := Final.Far p
  lower := (prepared a b u).1.choices
  upper := (prepared a b u).2.choices
  above₁ := fun _ _ h => h.2.1
  above₂ := fun _ _ h => h.2.1
  retained := by
    intro r t i h f m n
    rcases Tile.casesAt (s:=r.val) m with k|⟨j,l⟩
    · exact (n ((Tile.cut_ok b r).parents k m)).elim
    exact ⟨f,Order.trans u.below (Order.trans r.over h),j,l.later h,fun v =>
      n (((Tile.cut_ok b r).children l).mpr (Tile.subset u.below _ v))⟩
  classify := by
    intro t i e f m n y
    obtain ⟨j,k⟩ := (Tile.casesAt (s:=t) m).resolve_left n
    by_cases z : p.contains j
    · exact .inl ⟨f,Order.trans u.below e,y,j,k,z⟩
    exact .inr ⟨f,Order.trans u.below e,j,k,z⟩

variable (S)

theorem exportData (w : Size M κ) (a : Marked S.ground κ) (f : a.dia.Full)
    (X : Table S.ground κ) (x : Supports (J:=S.ground) a.dia X) :
    ∃ b : Marked S.ground κ, a ≤ b ∧ b.dia = a.dia ∧
    ∃ q : S.conditions, q.Full ∧ a.dia.Along q S.D.A.E ∧
    Repeats S.ground M a.dia q Tile.Full ∧
    ∃ Z : S.payload a.dia q κ, Z.choice b.bits X ∧
      Z.near = Final.Near a.dia ∧ Z.far = Final.Far a.dia ∧
      (∀ i, Z.parents.parent i ↔ i.1 = true) ∧
      (∀ (r : Above q) i, S.ground.has r.val i ∧ ¬S.ground.has (Z.window.part r).val i ↔
        ∃ j, r.val.Edge i j ∧ ¬q.contains j) := by
  letI := w.fitsRows
  obtain ⟨b,x₀,x₁,e⟩ := Final.decide S.wide (a:=a) rfl x
  obtain ⟨q,v,k⟩ := Tile.next S.fill a.dia f S.unit S.D.spare
  let pv : Test.Pick (Vertex (Above q)) :=
    fun _ h => ⟨Classical.choose h,Classical.choose_spec h⟩
  refine ⟨b,x₀,x₁,q,k,v,Final.repeats f k v S.D.rich S.D.A.proper,
    freeze f k v w pv,e,rfl,rfl,fun _ => Iff.rfl,?_⟩
  intro r i
  constructor
  · rintro ⟨m,n⟩
    rcases Tile.casesAt (s:=r.val) m with z|⟨j,y⟩
    · exact (n ((Tile.cut_ok k r).parents z m)).elim
    exact ⟨j,y,fun h => n (((Tile.cut_ok k r).children y).mpr h)⟩
  rintro ⟨j,y,n⟩
  exact ⟨y.source,fun h => n (((Tile.cut_ok k r).children y).mp h)⟩

end Setup
end
end DiagramStage.Construction
#print axioms DiagramStage.Construction.Setup.freeze
#print axioms DiagramStage.Construction.Setup.exportData
