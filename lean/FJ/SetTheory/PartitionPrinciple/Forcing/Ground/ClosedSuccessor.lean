import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.PaperSystem

/-! An alternative size for the two-sorted construction. With c the size
of the ground continuum, (2^c)⁺ is closed under c-indexed lists. This
lets the binary alphabet stay at ω₁ in the absence of CH. -/
namespace DiagramStage.Construction
open DiagramForcing
noncomputable section

namespace Paper

abbrev Lists := Reals → Prop
abbrev Extra := AboveSize Lists

theorem realsInLists : Size Lists Reals :=
  ⟨fun a b => a = b,fun _ y h => (iff_of_eq (congrFun h y)).mpr rfl⟩

instance listCapacity : Capacity Lists where
  numbers := realsInLists.under Size.nat
  streams := by
    apply (Bits.pack (Pairing.ofCapacity Reals) (omegaOnePairs.under omegaInOne)
      (Size.same Lists)).via (fun f i => f i.down)
    exact fun _ _ h => funext fun i => congrFun h ⟨i⟩
  room n := (n (realSmall.functions (Tiny.base Prop))).elim
  pool n := (n (realSmall.functions (Tiny.base Prop))).elim

theorem oneInLists : Size Lists GroundOmegaOne := realsInLists.under omegaOnePairs
theorem oneInExtra : Size Extra GroundOmegaOne :=
  (compareSize (AboveSize.tooLarge _)).under oneInLists

theorem listBound {X Y : Type 1} (d : Size Reals X) (t : Size Extra Y) :
    Size Extra (X → Y) := by
  let p := Pairing.ofCapacity Lists
  have small (x : Extra) : Size Lists (X → Prior AboveSize.prior x) :=
    Bits.pack (Pairing.ofCapacity Reals) d (AboveSize.before x)
  have bound : Size Extra (Σ x : Extra, X → Prior AboveSize.prior x) := by
    apply (AboveSize.timesBound p).via (fun d => (d.1,Classical.choose (small d.1) d.2))
    rintro ⟨i,u⟩ ⟨j,v⟩ e
    have z : i = j := (Prod.mk.inj e).1
    subst j
    exact congrArg (Sigma.mk i) (Classical.choose_spec (small i) (Prod.mk.inj e).2)
  have total : Size Extra (X → Extra) := by
    apply bound.image (fun b i => (b.2 i).val)
    intro f
    obtain ⟨x,h⟩ := AboveSize.boundedBy p (realsInLists.under d) f
    exact ⟨⟨x,fun i => ⟨f i,h i⟩⟩,rfl⟩
  obtain ⟨u,j⟩ := t
  exact total.via (fun f x => u (f x)) (fun _ _ e => funext fun x => j (congrFun e x))

theorem shortBound {I : Type 1} (t : Size Extra I) :
    Size Extra (GroundOmegaOne → Bits.Short I GroundOmegaOne) :=
  listBound omegaOnePairs ((listBound (Size.same Reals)
    ((t.bits oneInExtra).option)).under (Bits.listBound omegaOnePairs))

end Paper

end
end DiagramStage.Construction
