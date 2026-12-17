import FJ.SetTheory.PartitionPrinciple.Models.Consequences.GroundTables
import FJ.SetTheory.PartitionPrinciple.Models.Consequences.NaturalIndices

/-! Countable sequences of old wellordered digits remain old. Each supported
name is decided all at once by fusion on its binary coordinates. -/
namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable [ArraySize] {μ N : Type 1} [DiagramStage.Index μ] [Columns μ]

open CountableGround.Closure
namespace Setup
variable {S : Setup μ N}
namespace Suborder

namespace Frame
variable {R : Frame S}

open CountableGround Event SymmetricTree Tree Name Event.Stage
open ProductName SymmetricTree.Stock
variable {e : State R.D R.I} {p q : R.D} {i j : R.I}

open Material Material.Cardinals
open Material.Language (pair pair_eq)
namespace Old
variable {A B L : Type 1}



variable {x : R.Point} {m : R.P}

def query (x : R.Point) (n : GroundOmega) (a : A) :=
  R.run.basis.mem (Tree.pair none (digit n) (digit a)) x

theorem queryFixed (k : fixes p x) (n : GroundOmega) (a : A) :
    Ground.Invariant p (query x n a) := by
  intro g t m v
  have j : move g (Tree.pair none (digit (C:=R.C) n) (digit a)) ≈ₜ
      Tree.pair none (digit n) (digit a) := by
    rw [move_pair]
    exact pair_match (move_constant _ _) (move_constant _ _)
  exact ((atoms R.ground ArraySize.K).mem_move atoms_move j (k g t)).mpr v

def missing (x : R.Point) (A : Type 1) (m : R.P) :=
  ∃ n, ∀ t, m ≤ t → ∀ a : A, ¬(query x n a).holds t

def records (x : R.Point) (A : Type 1) (m : R.P) :=
  ∃ a : GroundOmega → A, ∀ n, (query x n (a n)).holds m

theorem resolve (u : R.names.old x) (A : Type 1) :
    Event.dense (fun m : R.P => missing x A m ∨ records x A m) := by
  intro r
  obtain ⟨m,k,_,w⟩ := fullSupport u r
  let E (n : GroundOmega) (t : R.P) := ∃ a : A, (query x n a).holds t
  by_cases d : ∀ n, DenseHere m (E n)
  · have reach (n : GroundOmega) {t : R.P} (b : m ≤ t) (e : t.dia = m.dia) :
        ∃ s, t ≤ s ∧ s.dia = m.dia ∧ E n s := by
      obtain ⟨s,c,a,y⟩ := d n t b
      have z := (Marked.space R.ground ArraySize.K).decide
        (Ground.bareBelow (Order.trans b c).dia) (queryFixed w n a) y
      exact ⟨Marked.restrict s m,⟨by rw [e]; exact Order.rfl,
        fun f => ⟨e ▸ t.covered f,c.data f⟩⟩,rfl,a,z⟩
    obtain ⟨s,b,_,l⟩ := Stream.fusion E
      (fun _ _ _ c ⟨a,y⟩ => ⟨a,Value.stronger _ c y⟩) reach
    exact ⟨s,Order.trans k b,.inr (Classical.axiomOfChoice l)⟩
  obtain ⟨n,t⟩ := Classical.not_forall.mp d
  obtain ⟨s,b⟩ := Classical.not_forall.mp t
  obtain ⟨c,l⟩ := Classical.not_imp.mp b
  exact ⟨s,Order.trans k c,.inl ⟨n,fun y g a z => l ⟨y,g,a,z⟩⟩⟩

def Outcome (x : R.Point) (A : Type 1) (e : State R.D R.I) :=
  ∃ m, (R.run.filter e).seen m ∧ (missing x A m ∨
    ∃ f : GroundOmega → A, has e f ∧ ∀ n, (query x n (f n)).holds m)

theorem outcomes (R : Frame S) (A : Type 1) :
    Possible (fun e => ∀ x, Used R.names e x → Outcome x A e) := by
  apply liftName
  intro x u
  apply ((R.run.meet _ (resolve u A)).and
    (Possible.each fun m : R.P => Possible.given fun k : records x A m => Possible.choose k)).map
  rintro e ⟨⟨m,t,b,k|k⟩,v⟩
  · exact ⟨_,b,.inl k⟩
  exact ⟨_,b,.inr (v m t k)⟩

structure Streams (R : Frame S) (A : Type 1) (e : State R.D R.I) : Prop where
  nums : Stream.Ready R e
  letters : ListTest R.C A e
  entries : ∀ f : GroundOmega → A, has e f → ∀ n, has e (f n)
  answer : ∀ x, Used R.names e x → Outcome x A e

theorem streams (R : Frame S) (A : Type 1) : Possible (Streams R A) := by
  have k := Possible.each (D:=R.D) (I:=R.I) fun f : GroundOmega → A =>
    Possible.all omegaSmall fun n => Possible.haveAt (f n)
  apply ((Stream.ready R).and ((listTest R.C A).and (k.and (outcomes R A)))).map
  exact fun _ ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩

namespace Streams
variable (v : Streams R A e) (h : Good R e)
include v

theorem read (u : Used R.names e x) {a : A} (j : has e a) (n : GroundOmega) :
    SymmetricTree.Basis.reads (R.run.filter e) (query x n a) ↔
      edge (h.read.see x) (h.read.num n) (h.read.num a) := by
  have i := h.read.tag v.nums.nums.toDigits (v.nums.keep n)
  have k := h.read.tag v.letters.toDigits j
  refine (h.read.belongs (i.pair k h.read.shape) u).trans ?_
  rw [h.read.two i k]
  exact Iff.rfl

variable [Sets (R.V e)] [Base (R.V e)]
theorem represented {z : R.V e} (w : z ∈ functions (Stream.domain h) (carrier h A)) :
    ∃ f : GroundOmega → A, has e f ∧ ∀ n : GroundOmega,
      edge z (h.read.num n) (h.read.num (f n)) := by
  obtain ⟨x,u,rfl⟩ := h.read.total z
  obtain ⟨m,t,d|⟨f,l,j⟩⟩ := v.answer x u
  · obtain ⟨n,b⟩ := d
    have g := (mem_functions.mp w).2
    obtain ⟨y,r⟩ := g.apply ((v.nums.mem_domain h _).mpr ⟨n,rfl⟩)
    obtain ⟨a,c,rfl⟩ := (h.read.hasNumber v.letters _).mp (g.dst r)
    obtain ⟨s,z,k⟩ := (v.read h u c n).mpr r
    obtain ⟨q,_,y',o⟩ := (R.run.filter e).common _ _ t z
    exact (b q y' a (Value.stronger _ o k)).elim
  exact ⟨f,l,fun n => (v.read h u (v.entries f l n) n).mp ⟨m,t,j n⟩⟩

end Streams

end Old

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
