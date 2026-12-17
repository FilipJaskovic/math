import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.ReadMembership
import FJ.SetTheory.PartitionPrinciple.Forcing.SeedInterpretation
import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.ConcreteFibre

/-! Ground tests for a single wellordered pool meeting every member
of a family. The first test either makes one row empty forever or
gives a common support on which each row has dense hits. -/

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

open ProductName Ground
namespace Selection
variable {K : Type 1} (x : K → Table S.ground κ) {F : labels N → κ → Bool} {d : Cone S.conditions}


def supported : Prop :=
  ∃ U : labels N → Prop, Size M (Subtype U) ∧
    ∀ p : S.conditions, (∀ i, U i → p.contains i) → ∀ k, Supports p (x k)

def empty (a : Marked S.ground κ) :=
  ∃ k, ∀ b, a ≤ b → ∀ i, ¬(x k i).holds b

def reach (a : Marked S.ground κ) :=
  ∃ q : S.conditions, ∀ k, DenseHere a (Hit S.ground q (x k))

def prepare (a : Marked S.ground κ) := empty x a ∨ reach x a

theorem dense [FitsRows M κ] (s : supported x) (a : Marked S.ground κ) :
    DenseHere a (prepare x) := by
  intro t _
  obtain ⟨U,r,f⟩ := s
  obtain ⟨p,h,_,z,u⟩ := S.addBits t.dia t.bits r
  obtain ⟨q,v,w⟩ := Tile.next S.fill p.dia z S.unit S.D.spare
  have prev := Order.trans h v.below
  let m : Marked S.ground κ :=
    ⟨q,t.bits.bit,t.bits.clear,(fun g => S.ground.mono prev (t.covered g)),t.bits.thin⟩
  have g : t ≤ m := ⟨prev,fun a => a⟩
  by_cases l : ∀ k, DenseHere m (fun t => ∃ i, (x k i).holds t)
  · exact ⟨m,g,.inr ⟨q,fun k => S.hit z w v Order.rfl (f _ u k) (l k)⟩⟩
  apply Classical.byContradiction
  intro fail
  exact l fun k y e => Classical.byContradiction fun bad =>
    fail ⟨y,Order.trans g e,.inl ⟨k,fun t a i r => bad ⟨t,a,i,r⟩⟩⟩


def asks (P : Marked S.ground κ → Prop) :=
  P = prepare x ∨ ∃ q k, P = Hit S.ground q (x k)

def met (F : labels N → κ → Bool) (d : Cone S.conditions) :=
  ∀ P, asks x P → ∃ c, on F d c ∧ lift S.ground (SymmetricTree.Basis.testAt P) c

theorem offered [FitsRows M κ] (s : supported x) (seen : ∃ p, d.seen p) (h : met x F d)
    (live : ∀ k, ∃ i, SymmetricTree.Basis.reads (marked F d) (x k i)) :
    ∃ q : S.conditions, ∀ k, ∃ i, q.contains i ∧
      SymmetricTree.Basis.reads (marked F d) (x k i) := by
  obtain ⟨p,t⟩ := seen
  let a := Marked.bare S.ground κ p
  have ok : (marked F d).seen a := ⟨fun _ _ _ g => g.elim,t⟩
  obtain ⟨m,l,e|⟨q,u⟩⟩ := (test_read (h _ (.inl rfl))).hit ok (dense x s a)
  · obtain ⟨k,w⟩ := e
    obtain ⟨i,b,kb,hb⟩ := live k
    obtain ⟨c,_,g,f⟩ := (marked F d).common _ _ l kb
    exact (w c g i ((x k i).stronger f hb)).elim
  refine ⟨q,fun k => ?_⟩
  obtain ⟨b,v,i,m,z⟩ := (test_read (h _ (.inr ⟨q,k,rfl⟩))).hit l (u k)
  exact ⟨i,m,b,v,z⟩

end Selection
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Selection
#print axioms dense
#print axioms offered
