import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.Continuum

/-! The binary schedule is indexed by the row length. The number
of positions in one diagram can be larger. -/
namespace DiagramStage.Construction
open HorizontalSuffix (lt)
open DiagramSelection (Cuts)
noncomputable section

class ArraySize where
  K : Type 1
  index : Index K
  calendar : @Calendar K index
  large : DiagramForcing.Ample K K
  pairing : Pairing K
  short : ∀ a : K, ShortDomain K {x : K // @lt K index.toOrder x a}

attribute [instance_reducible] ArraySize.index
attribute [instance] ArraySize.index

/-- Additional counting hypotheses for the short diagram construction. -/
class ClosedRows (κ : Type 1) [Index κ] : Prop extends Capacity κ where
  codes : ∀ a : κ, Size κ ({x : κ // x ≤ a} → Bool)

instance : ClosedRows RowLength where
  toCapacity := RowLength.capacity
  codes a := ((Ordinals.small a).functions (Tiny.base Bool)).fits RowLength.high

instance [GroundCH] : ClosedRows GroundOmegaOne where
  toCapacity := Paper.oneCapacity
  codes := Paper.prefixCodes

namespace ArraySize

@[instance_reducible] def wide : ArraySize where
  K := RowLength
  index := RowLength.index
  calendar := Ordinals.rows
  large := Ordinals.large
  pairing := Pairing.ofCapacity _
  short a := ShortDomain.ofTiny RowLength.high ((Ordinals.small a).via
    (fun x => ⟨x.val,x.property.1⟩)
    (fun _ _ e => Subtype.ext (congrArg (fun t : {x : RowLength // x ≤ a} => t.val) e)))

@[instance_reducible] def first : ArraySize where
  K := GroundOmegaOne
  index := AboveSize.index GroundOmega
  calendar := Paper.rows
  large := omegaOneLarge
  pairing := AboveSize.pairing omegaPairing
  short a := ShortDomain.ofCount <| (omegaSmall.under (Paper.smallCut a)).via
    (fun x => ⟨x.val,x.property.1⟩)
    (fun _ _ e => Subtype.ext (congrArg (fun t : {x : GroundOmegaOne // x ≤ a} => t.val) e))

instance : ClosedRows (@K wide) := inferInstanceAs (ClosedRows RowLength)
instance [GroundCH] : ClosedRows (@K first) := inferInstanceAs (ClosedRows GroundOmegaOne)

variable [ArraySize]

instance cuts : Cuts K where
  toLE := index.toLE
  start := Index.first
  trans := @LiftedProbe.Order.trans K _
  bound := calendar.long

theorem total (i j : K) : lt i j ∨ i = j ∨ lt j i := by
  by_cases e : i = j
  · exact .inr (.inl e)
  exact (calendar.line i j).elim (fun h => .inl ⟨h,e⟩) (fun h => .inr (.inr ⟨h,Ne.symm e⟩))

end ArraySize

/-- Size of a diagram alphabet relative to the binary row. -/
class Columns (μ : Type 1) [ArraySize] : Prop extends Capacity μ where
  length : Size μ ArraySize.K

class PowerBound (μ : Type 1) [ArraySize] : Prop where
  power : Size (ArraySize.K → Prop) μ

/-- The direct enumeration of *all* local queries uses this extra bound. -/
class Narrow (μ : Type 1) [ArraySize] : Prop where
  closed : ClosedRows ArraySize.K
  small : Size ArraySize.K μ

instance [ArraySize] [Capacity ArraySize.K] : Columns ArraySize.K where
  toCapacity := inferInstance
  length := Size.same _

instance [ArraySize] : PowerBound ArraySize.K where
  power := ⟨fun a b => a = b,fun _ y h => (iff_of_eq (congrFun h y)).mpr rfl⟩

instance [ArraySize] [ClosedRows ArraySize.K] : Narrow ArraySize.K := ⟨inferInstance,Size.same _⟩

instance [ArraySize] {μ : Type 1} [Columns μ] : FitsRows μ ArraySize.K :=
  (Columns.length (μ:=μ)).fitsRows

end
end DiagramStage.Construction

#print axioms DiagramStage.Construction.ArraySize.first
