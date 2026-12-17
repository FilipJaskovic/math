import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.BinaryNames
import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.InfinitePairing

/-! The inverse of a proposed collapse has too few possible values. The
chain bound M need not be the size X of its domain. -/

namespace DiagramForcing.Bits
open DiagramStage.Construction
noncomputable section
variable {I κ M X Y : Type 1} [Capacity M] {R : X → Y → Bits I κ → Prop}

theorem Functional.misses (a : Functional R) (m : Size M κ)
    (s : ¬Size X Y) (t : ¬Size M Y) : ∃ y, ¬Values R y := by
  apply Classical.byContradiction
  intro bad
  have all (y) : Values R y := Classical.byContradiction (fun v => bad ⟨y,v⟩)
  by_cases e : Size M X
  · exact t ((a.bound m e).via (fun y => ⟨y,all y⟩) (fun _ _ h => congrArg Subtype.val h))
  have j := compareSize e
  have p := Pairing.infinite (j.under Size.nat)
  have u (x) := a.one m x
  let f (x : X) := Classical.choose (u x)
  have bound : Size X (Σ x, Subtype (Can R x)) := by
    apply (p.product (Size.same X) j).via (fun z => (z.1,f z.1 z.2))
    rintro ⟨x,v⟩ ⟨y,w⟩ b
    have z : x = y := (Prod.mk.inj b).1
    subst y
    exact congrArg (Sigma.mk x) (Classical.choose_spec (u x) (Prod.mk.inj b).2)
  apply s
  apply bound.image (fun z => z.2.val)
  intro y
  obtain ⟨x,v⟩ := all y
  exact ⟨⟨x,y,v⟩,rfl⟩

end
end DiagramForcing.Bits
