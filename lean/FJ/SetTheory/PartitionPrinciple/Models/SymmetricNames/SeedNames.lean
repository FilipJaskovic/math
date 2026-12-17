import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.NameSymmetry
import FJ.SetTheory.PartitionPrinciple.Forcing.SeedInterpretation

/-! A page consists of one name from the given list and one
supporting placement with a centre. It yields an invariant name
for a graph on the child labels, without choosing a representative
of an orbit of names. -/

namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable {M N κ : Type 1} [Index M]


open SymmetricTree Tree
namespace Setup
variable {S : Setup M N} {C : Type 1} [Action (permutations N) C]

open SymmetricTree.Name ProductName Seed

abbrev Forcing (S : Setup M N) (κ : Type 1) := Node S.conditions (labels N) κ

def indexName (S : Setup M N) (κ : Type 1) (A : Dictionary) (i : labels N) : Name (S.Forcing κ) :=
  A.name (L κ) (label i)

def pureDiagram (S : Setup M N) (κ : Type 1) (p : S.conditions) : S.Forcing κ :=
  ⟨emptyBits _ _,p⟩

theorem index_move (A : Dictionary) (i : labels N) (g : permutations N) :
    move g (S.indexName κ A i) ≈ₜ S.indexName κ A (g • i) := by
  have e := A.moves g (L κ) (label (D:=S.conditions) i)
  rw [label_shift] at e
  exact e

theorem index_sym [Capacity M] (A : Dictionary) (i : labels N) (h : ∃ p : S.conditions, p.contains i) :
    symmetric M (N:=N) (S.indexName κ A i) :=
  supportsTyped (S:=S) A (L κ) (label_HS (J:=S.ground) h)

theorem index_val (A : Dictionary) (i : labels N) {F : labels N → κ → Bool}
    {d : Cone S.conditions} (seen : ∃ p, d.seen p) :
    val (on F d) (S.indexName κ A i) ≈ₜ A.pure (L κ) (reads F i) := by
  have h := A.evaluate (on F d) (L κ) (label i)
  rwa [label_eval seen] at h

variable {ι : Type 1} (x : ι → Name (S.Forcing κ))

structure Page (x : ι → Name (S.Forcing κ)) where
  member : ι
  place : S.conditions
  index : labels N
  mark : centre place index
  supported : ∀ g, Pins place.contains g → move g (x member) ≈ₜ x member

namespace Page
variable {x} (e : Page x) (A : Dictionary)

def pairAt (g : permutations N) : Name (S.Forcing κ) :=
  pair none (S.indexName κ A (g • e.index)) (move g (x e.member))

def graph : Name (S.Forcing κ) :=
  node (permutations N) (fun g => some (S.pureDiagram κ (g • e.place))) (e.pairAt A)

theorem pairAt_move (g h : permutations N) :
    move g (e.pairAt A h) ≈ₜ e.pairAt A (g*h) := by
  unfold pairAt
  rw [move_pair,move_mul,Action.compose]
  exact pair_match (index_move A _ _) (Eqv.refl _)

theorem fixed (g : permutations N) :
    move g (e.graph A) ≈ₜ e.graph A := by
  have a (h : permutations N) :
      g • S.pureDiagram κ (h • e.place) = S.pureDiagram κ ((g*h) • e.place) := by
    rw [Action.compose]
    rfl
  apply matching.mpr
  constructor
  · exact fun h => ⟨g*h,congrArg some (a h),e.pairAt_move A g h⟩
  intro l
  let h := Inv.inv g*l
  have t : g*h = l := DiagramSelection.shift _ _
  have k := e.pairAt_move A g h
  have w := a h
  rw [t] at k w
  exact ⟨h,congrArg some w,k⟩

theorem child (g : permutations N) : (g • e.index).1 = false ∧
    (g • e.place).contains (g • e.index) := by
  obtain ⟨w,_,_,h⟩ := e.mark
  have k := (Tile.moved g e.place _ _).mpr h
  exact ⟨(g • e.place).typed k,_,k⟩

theorem graph_sym [Capacity M] (h : symmetric M (N:=N) (x e.member)) :
    symmetric M (N:=N) (e.graph A) :=
  ⟨trivialFix (e.fixed A),fun g =>
    pairSym (index_sym A _ ⟨_,(e.child g).2⟩) (translated g h)⟩

theorem same_output {p : S.conditions} {g h : permutations N}
    (l : g • e.place ≤ p) (u : h • e.place ≤ p) (k : g • e.index = h • e.index) :
    move g (x e.member) ≈ₜ move h (x e.member) := by
  have v := determine e.mark l u k
  apply move_by
  exact e.supported _ (fun i a => by rw [Action.compose,v i a,cancelAct])

end Page
end Setup
end
end DiagramStage.Construction

open DiagramStage.Construction.Setup.Page
#print axioms graph_sym
#print axioms same_output
