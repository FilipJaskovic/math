import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.InsideSymmetric

/-! For the three reductions in the symmetric model, spell out
exactly how to use the evaluated objects. Each lemma is applied
pointwise to a supplied presentation. -/

namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable {M N κ : Type 1} [Index M] [Capacity M]


open SymmetricTree Tree
namespace Setup
variable {S : Setup M N} {C : Type 1} [Action (permutations N) C]

open ProductName SymmetricTree.Name Assemble Reduction
namespace Inside
open Selection (children)
variable (A : Dictionary) {F : labels N → κ → Bool} {d : Cone S.conditions}


abbrev incl (F : labels N → κ → Bool) (b : children F) := b.val

def codomain (F : labels N → κ → Bool) (A : Dictionary) (b : children F) :=
  A.pure (L κ) b.val

omit [Capacity M] in
theorem cover {E Z : Type 1} {X s : Pure} {u : Z → Pure → Prop} (m : Presents Z X u)
    (k : PartialList A E X (isChild A F) s) :
    Nonempty (PartialCover E (children F) Z) := by
  apply converts (codomain F A) m _ k
  rintro z ⟨i,f,t⟩
  exact ⟨⟨reads F i,i,f,rfl⟩,t⟩

theorem candidates {K : Type 1} (tag : K → Pure) (u : S.Point κ) (q : S.conditions)
    (o : WellOrdered (Subtype (S.ground.has q)))
    {x : K → children F → Prop} (eq : x = Selection.incidence A tag u F d)
    (h : ∀ k, ∃ i b, (Selection.values F q).data i = b.val ∧
      Selection.incidence A tag u F d k b) :
    ∃ (U : Type 1) (_ : WellOrdered U) (a : U → κ → Prop),
      ∀ e, ∃ i y, a i = incl F y ∧ x e y := by
  subst x
  exact ⟨_,o,(Selection.values F q).data,h⟩

omit [Capacity M] in
theorem evidence {U : Type 1} (o : WellOrdered U) (X E : S.Point κ) {n : Pure}
    {x : children F → Prop} {r : children F → children F → Prop}
    (ex : ∀ i, x i ↔ Member (codomain F A i) (val (on F d) X))
    (er : ∀ i j, r i j ↔ Member (pair PUnit.unit (codomain F A i) (codomain F A j)) (val (on F d) E))
    (e : Atomic.certificate A X E U F d n) :
    ∃ (U : Type 1) (_ : WellOrdered U) (v : Values (κ → Prop) U),
      v.holds ∧ v.X = image x (incl F) ∧ v.E = row (incl F) r := by
  obtain ⟨v,_,k,a,b⟩ := e
  refine ⟨_,o,v,k,a.trans ?_,b.trans ?_⟩
  · funext z
    apply propext
    constructor
    · rintro ⟨y,t⟩
      exact ⟨⟨z,y⟩,(ex _).mpr t,rfl⟩
    rintro ⟨i,y,rfl⟩
    exact ⟨i.property,(ex _).mp y⟩
  funext z w
  apply propext
  constructor
  · rintro ⟨⟨i,j⟩,y⟩
    exact ⟨⟨_,i⟩,⟨_,j⟩,rfl,rfl,(er _ _).mpr y⟩
  rintro ⟨i,j,rfl,rfl,u⟩
  exact ⟨⟨i.property,j.property⟩,(er _ _).mp u⟩

end Inside
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Inside
#print axioms cover
#print axioms candidates
#print axioms evidence
