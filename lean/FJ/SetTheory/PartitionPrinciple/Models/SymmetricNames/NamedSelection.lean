import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.SelectionTests
import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.UntypedValues

/-! Arbitrary symmetric names for the incidence relation of a
wellordered family of subsets of the children. Use pairs (child,tag).
The common pool of candidates is given by the old label list. -/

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

open ProductName Ground SymmetricTree.Name
namespace Selection

variable {K : Type 1} (A : Dictionary) (tag : K → Pure)
  (u : S.Point κ) {F : labels N → κ → Bool} {d : Cone S.conditions}


def input (k : K) : Table S.ground κ :=
  fun i => Atomic.restrict (i.1 = false)
    (Uncovered.decisions u (Uncovered.numbered S κ A tag) k PEmpty.elim i)

theorem common_support (h : symmetric M (N:=N) u) : supported (input A tag u) := by
  obtain ⟨U,s,f⟩ := fixed_of h
  refine ⟨U,s,fun p r k g t => Ground.Membership.move ?_⟩
  intro i m
  exact and_congr (by rw [Atomic.sort_move g i])
    ((atoms S.ground κ).mem_move atoms_move
      (Uncovered.numbered_move A tag g k PEmpty.elim i)
      (f g (fun j w => t j (r _ w))))

abbrev children (F : labels N → κ → Bool) := Subtype (Atomic.child F)

def incidence (F : labels N → κ → Bool) (d : Cone S.conditions) (k : K) (b : children F) :=
  Member (pair PUnit.unit (A.pure (L κ) b.val) (tag k)) (val (on F d) u)

variable (r : (atoms S.ground κ).realized (marked F d) (on F d)) (t : ∃ p, d.seen p)
  (g : Uncovered.met u (Uncovered.numbered S κ A tag) F d)
include r t g

theorem actual (k : K) (i : labels N) :
    SymmetricTree.Basis.reads (marked F d) (input A tag u k i) ↔
    i.1 = false ∧ Member (pair PUnit.unit (Uncovered.point A F i) (tag k)) (val (on F d) u) :=
  (Atomic.restrict_read _ _ _).trans (and_congr Iff.rfl
    (Uncovered.read_numbered u A tag r t g k PEmpty.elim i))

theorem found [FitsRows M κ] (h : symmetric M (N:=N) u) (z : met (input A tag u) F d)
    (nonempty : ∀ k, ∃ b, incidence A tag u F d k b) :
    ∃ q : S.conditions, Ground.offered (reads F) (fun b : children F => b.val)
      S.ground q (incidence A tag u F d) := by
  have live : ∀ k, ∃ i, SymmetricTree.Basis.reads (marked F d) (input A tag u k i) := by
    intro k
    obtain ⟨⟨_,i,y,rfl⟩,p⟩ := nonempty k
    exact ⟨i,(actual A tag u r t g k i).mpr ⟨y,p⟩⟩
  obtain ⟨q,l⟩ := offered _ (common_support A tag u h) t z live
  refine ⟨q,fun k => ?_⟩
  obtain ⟨i,e,w⟩ := l k
  obtain ⟨a,b⟩ := (actual A tag u r t g k i).mp w
  exact ⟨⟨i,e⟩,⟨_,i,a,rfl⟩,rfl,b⟩


omit r t g in
def values (F : labels N → κ → Bool) (q : S.conditions) :
    (Many PUnit.{2} (Subtype (S.ground.has q)) κ).Val :=
  ⟨PUnit.unit,fun i => reads F i.val⟩

omit r g in
theorem candidatesName (q : S.conditions) :
    ∃ n : S.Point κ, symmetric M (N:=N) n ∧
      val (on F d) n ≈ₜ A.pure (Many PUnit.{2} (Subtype (S.ground.has q)) κ) (values F q) := by
  refine ⟨_,supportsTyped (S:=S) A _ (old_HS S.ground q),?_⟩
  have a := A.evaluate (on F d) (Many PUnit.{2} (Subtype (S.ground.has q)) κ) (ProductName.old S.ground q)
  have e : (Many PUnit.{2} (Subtype (S.ground.has q)) κ).eval (on F d) (ProductName.old S.ground q)
      = values F q := Packet.ext rfl (fun i => label_eval t i.val)
  rwa [e] at a

theorem locate [FitsRows M κ] (h : symmetric M (N:=N) u) (z : met (input A tag u) F d)
    (nonempty : ∀ k, ∃ b, incidence A tag u F d k b) :
    ∃ q : S.conditions, ∃ n : S.Point κ, symmetric M (N:=N) n ∧
      val (on F d) n ≈ₜ A.pure (Many PUnit.{2} (Subtype (S.ground.has q)) κ) (values F q) ∧
      ∀ k, ∃ i b, (values F q).data i = b.val ∧ incidence A tag u F d k b := by
  obtain ⟨q,f⟩ := found A tag u r t g h z nonempty
  obtain ⟨n,b,c⟩ := candidatesName A t q
  exact ⟨q,n,b,c,f⟩

end Selection
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Selection
#print axioms common_support
#print axioms locate
