import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.SeedNames

/-! Store a whole ground list of invariant names in one name. Read
a relation by looking at the graph in the list at a specified index.
Values in the unrestricted codomain are arbitrary pure sets. -/
namespace SymmetricTree
open DiagramSelection
noncomputable section

open Tree Name

variable {C E : Type 1} (A : Dictionary) (v : E → Name C) (on : C → Prop)

def listName := Name.all (fun e => pair none (constant ((A E).code e)) (v e))

def graphAt (A : Dictionary) (s : Pure) (e : E) (y : Pure) :=
  Tree.Member (pair PUnit.unit ((A E).code e) y) s

def hit (A : Dictionary) (s : Pure) (e : E) (b y : Pure) :=
  ∃ z, graphAt A s e z ∧ Tree.Member (pair PUnit.unit b y) z

theorem entry (e : E) (y : Pure) : graphAt A (val on (listName A v)) e y ↔
    y ≈ₜ val on (v e) := by
  have a (j : E) : val on (pair none (constant ((A E).code j)) (v j)) ≈ₜ
      pair PUnit.unit ((A E).code j) (val on (v j)) :=
    val_pair.trans (pair_match (val_constant _) (Eqv.refl _))
  constructor
  · rintro ⟨⟨i,_⟩,h⟩
    have k := pair_inj (h.trans (a i))
    have l := (A E).sep k.1
    subst i
    exact k.2
  intro h
  exact ⟨⟨e,trivial⟩,(pair_match (Eqv.refl _) h).trans (a e).symm⟩

theorem entry_hit (e : E) (b y : Pure) : hit A (val on (listName A v)) e b y ↔
    Tree.Member (pair PUnit.unit b y) (val on (v e)) := by
  constructor
  · rintro ⟨z,l,h⟩
    exact Member.respects (Eqv.refl _) ((entry A v on e z).mp l) h
  exact fun h => ⟨_,(entry A v on e _).mpr (Eqv.refl _),h⟩

end
end SymmetricTree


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

open SymmetricTree.Name ProductName Seed
variable {ι : Type 1} {x : ι → Name (S.Forcing κ)} (A : Dictionary)
  {F : labels N → κ → Bool} {d : Cone S.conditions}

variable {E : Type 1} (v : E → Name C)

omit [Index M] in
theorem list_sym (hs : ∀ e, symmetric M (N:=N) (v e))
    (fixed : ∀ e (g : permutations N), move g (v e) ≈ₜ v e) :
    symmetric M (N:=N) (listName A v) := by
  constructor
  · apply trivialFix
    intro g
    refine Tree.same ?_
    intro e
    change move g (pair none (constant ((A E).code e)) (v e)) ≈ₜ
      pair none (constant ((A E).code e)) (v e)
    rw [move_pair]
    exact pair_match (move_constant _ _) (fixed _ _)
  exact fun e => pairSym (constantSym _) (hs e)

namespace Page
variable (e : Page x)

def register (A : Dictionary) (x : ι → Name (S.Forcing κ)) :=
  listName A (fun e : Page x => e.graph A)

theorem register_sym (hs : ∀ i, symmetric M (N:=N) (x i)) :
    symmetric M (N:=N) (register A x) :=
  list_sym A _ (fun e => e.graph_sym A (hs _)) (fun e g => e.fixed A g)

omit [Capacity M] in
theorem pairAt_value (g : permutations N) (seen : ∃ p, d.seen p) :
    val (on F d) (e.pairAt A g) ≈ₜ pair PUnit.unit
      (A.pure (L κ) (reads F (g • e.index))) (val (on F d) (move g (x e.member))) :=
  val_pair.trans (pair_match (index_val A _ seen) (Eqv.refl _))

omit [Capacity M] in
theorem lookup (b y : Pure) :
    SymmetricTree.hit A (val (on F d) (register A x)) e b y ↔
      ∃ g : permutations N, d.seen (g • e.place) ∧
        b ≈ₜ A.pure (L κ) (reads F (g • e.index)) ∧
        y ≈ₜ val (on F d) (move g (x e.member)) := by
  unfold register
  rw [entry_hit]
  constructor
  · rintro ⟨⟨g,h⟩,k⟩
    have l : d.seen (g • e.place) := h.2
    exact ⟨g,l,pair_inj (k.trans (e.pairAt_value A g ⟨_,l⟩))⟩
  rintro ⟨g,h,u,v⟩
  exact ⟨⟨g,fun _ _ _ z => z.elim,h⟩,
    (pair_match u v).trans (e.pairAt_value A g ⟨_,h⟩).symm⟩

end Page
end Setup
end
end DiagramStage.Construction
#print axioms DiagramStage.Construction.Setup.Page.register_sym
#print axioms DiagramStage.Construction.Setup.Page.lookup
