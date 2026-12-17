import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Perform

/-! The union of any small directed family of stages is again
a stage, with compatible links from the family and no extra elements. -/
namespace DiagramStage
open LiftedProbe HorizontalProbe HorizontalWords
open Order (trans)
open DiagramStage.System (endpt root fits)
noncomputable section

namespace Construction
open Heights HorizontalSuffix
variable {M : Type 1} [Capacity M]
variable {I : Type 1} [Index I] {i j k : I} {S : I → Stage M}


structure Layers (S : I → Stage M) where
  go : ∀ {i j}, i ≤ j → Link (S i) (S j)
  fixed : ∀ i, go (Order.rfl (a:=i)) = Link.same (S i)
  compose : ∀ {i j k} (a : i ≤ j) (b : j ≤ k), (go a).next (go b) = go (trans a b)

namespace Layers
variable (U : Layers S)

def tower : Tower I where
  T i := (S i).T
  P i := (S i).P
  next h := (U.go h).use
  sameLow := by intro i x; rw [U.fixed]; rfl
  sameHigh := by intro i x; rw [U.fixed]; rfl
  chainLow := by intro i j k a b x; rw [←U.compose a b]; rfl
  chainHigh := by intro i j k a b x; rw [←U.compose a b]; rfl

omit [Capacity M] in
theorem continuous : U.tower.Continuous := fun p => (U.go p).preserves

omit [Capacity M] in
theorem coherent : Coherent U.tower.bottom (fun i => (S i).weight) :=
  ⟨fun i => (S i).valid,fun p => (U.go p).lasts⟩

def mark := U.tower.put Index.first (S Index.first).E

omit [Capacity M] in
theorem markAt (i : I) : U.tower.put i (S i).E = U.mark := by
  have any {x y : I} (a : x ≤ y) :
      U.tower.put y (S y).E = U.tower.put x (S x).E := by
    rw [← (U.go a).mark]
    exact U.tower.highMap a _
  obtain ⟨j,h,k⟩ := Index.later i Index.first
  exact (any h).symm.trans (any k)

def finish (small : Size M I) : Stage M :=
  enlarge (S Index.first) (U.tower.inclusion Index.first)
    ⟨union U.tower.bottom small (fun i => (S i).lowBound),
     union U.tower.top small (fun i => (S i).highBound)⟩
    _ U.coherent.valid

variable (small : Size M I)

def incl (i : I) : Link (S i) (U.finish small) where
  use := U.tower.inclusion i
  lasts := U.coherent.stable i
  preserves := U.tower.carried i (fun p => (U.go p).preserves)
  mark := U.markAt i

theorem commutes (a : i ≤ j) :
    (U.go a).next (U.incl small j) = U.incl small i :=
  Link.ext (U.tower.factor a).symm

theorem covers (x : (U.finish small).T) :
    ∃ i, ∃ y, x = (U.incl small i).use.low.run y := U.tower.enter x

end Layers
end Construction
end
end DiagramStage
#print axioms DiagramStage.Construction.Layers.finish
