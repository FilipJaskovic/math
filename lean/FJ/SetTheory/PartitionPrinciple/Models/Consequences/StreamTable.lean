import FJ.SetTheory.PartitionPrinciple.Models.Consequences.GroundStreams

/-! A material map from the old index of each sequence to its graph.
The inverse on actual functions witnesses the upper bound without using
external choice on elements of the selected model. -/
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


def trace (R : Frame S) (f : GroundOmega → A) : R.Point :=
  Name.all (fun n => Tree.pair none (digit n) (digit (f n)))

theorem traceFixed (R : Frame S) (f : GroundOmega → A) (g : R.G) :
    move g (trace R f) ≈ₜ trace R f := by
  refine Tree.same (fun n : GroundOmega => ?_)
  change move g (Tree.pair none (digit n) (digit (f n))) ≈ₜ _
  rw [move_pair]
  exact pair_match (move_constant _ _) (move_constant _ _)

theorem traceOld (R : Frame S) (f : GroundOmega → A) : R.names.old (trace R f) :=
  ⟨⟨[],fun g _ => traceFixed R f g⟩,fun _ => HS_pair _ (HS_constant _ _) (HS_constant _ _)⟩

def lookup (R : Frame S) (A : Type 1) : R.Point :=
  Event.Stage.graph (fun _ : GroundOmega → A => True) (fun _ => none) (trace R) digit

theorem lookupOld (R : Frame S) (A : Type 1) : R.names.old (lookup R A) := by
  constructor
  · exact ⟨[],fun g _ => swapGraph (a:=id) (g:=g) (U:=fun _ : GroundOmega → A => True)
      (s:=fun _ => none) (x:=trace R) (y:=digit)
      (fun i s => ⟨s,rfl,traceFixed _ _ _,move_constant _ _⟩)
      (fun i s => ⟨i,s,rfl⟩)⟩
  exact fun i => HS_pair _ (traceOld _ _) (HS_constant _ _)

structure Indexed (R : Frame S) (A : Type 1) (e : State R.D R.I) : Prop
    extends Streams R A e where
  codes : ListTest R.C (GroundOmega → A) e
  kept : ∀ f : GroundOmega → A, has e f → has₁ e (trace R f)
  test : Available (fun _ : GroundOmega → A => True) (fun _ => none) (trace R) digit e

theorem indexed (R : Frame S) (A : Type 1) : Possible (Indexed R A) := by
  apply ((streams R A).and ((listTest R.C (GroundOmega → A)).and
    ((Possible.each fun f => Possible.haveAt₁ (trace R f)).and
      (Event.Stage.available (fun _ : GroundOmega → A => True) (fun _ => none)
        (trace R) digit)))).map
  exact fun _ ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩

namespace Indexed
variable (a : Indexed R A e) (h : Good R e) {f g : GroundOmega → A}
include a

theorem mem (k : has e f) (z : R.V e) :
    z ∈ h.read.see (trace R f) ↔
      ∃ n : GroundOmega, z = pair (h.read.num n) (h.read.num (f n)) := by
  refine (h.read.list ⟨traceOld R f,a.kept f k⟩ z).trans ?_
  apply exists_congr
  intro n
  rw [h.read.two (h.read.tag a.nums.nums.toDigits (a.nums.keep n))
    (h.read.tag a.letters.toDigits (a.entries f k n))]
  exact ⟨And.right,fun b => ⟨a.nums.keep n,b⟩⟩

theorem same (k : has e f) (l : has e g) (b : h.read.see (trace R f) = h.read.see (trace R g)) :
    f = g := by
  funext n
  have t := (a.mem h k _).mpr ⟨n,rfl⟩
  rw [b] at t
  obtain ⟨j,q⟩ := (a.mem h l _).mp t
  obtain rfl := h.read.num_inj a.nums.nums.toDigits (a.nums.keep n) (a.nums.keep j) (pair_eq q).1
  exact h.read.num_inj a.letters.toDigits (a.entries f k n) (a.entries g l n) (pair_eq q).2

variable [Sets (R.V e)] [Base (R.V e)]

theorem function (k : has e f) :
    h.read.see (trace R f) ∈ functions (Stream.domain h) (carrier h A) := by
  have d (n : GroundOmega) := (a.nums.mem_domain h _).mpr ⟨n,rfl⟩
  have m (n : GroundOmega) := (h.read.hasNumber a.letters _).mpr ⟨_,a.entries f k n,rfl⟩
  refine mem_functions.mpr ⟨?_,⟨?_,?_,?_⟩⟩
  · intro z u
    obtain ⟨n,rfl⟩ := (a.mem h k _).mp u
    exact Material.product.mpr ⟨d n,m n⟩
  · intro z
    constructor
    · intro u
      obtain ⟨n,rfl⟩ := (a.nums.mem_domain h _).mp u
      exact ⟨_,(a.mem h k _).mpr ⟨n,rfl⟩⟩
    rintro ⟨y,v⟩
    obtain ⟨n,b⟩ := (a.mem h k _).mp v
    exact (pair_eq b).1.symm ▸ d n
  · intro x y v
    obtain ⟨n,b⟩ := (a.mem h k _).mp v
    exact (pair_eq b).2.symm ▸ m n
  intro x y z v w
  obtain ⟨n,b⟩ := (a.mem h k _).mp v
  obtain ⟨j,c⟩ := (a.mem h k _).mp w
  have i := (pair_eq b).1.symm.trans (pair_eq c).1
  obtain rfl := h.read.num_inj a.nums.nums.toDigits (a.nums.keep n) (a.nums.keep j) i
  exact (pair_eq b).2.trans (pair_eq c).2.symm

theorem size : functions (Stream.domain h) (carrier h A) ≼ carrier h (GroundOmega → A) := by
  let t := h.read.see (lookup R A)
  have r (x y) : edge t x y ↔ ∃ f : GroundOmega → A, has e f ∧
      x = h.read.see (trace R f) ∧ y = h.read.num f := by
    refine (h.read.edges a.test (lookupOld R A) _ _).trans ?_
    exact exists_congr fun _ => ⟨fun ⟨u,_,_,v⟩ => ⟨u,v⟩,fun ⟨u,v⟩ => ⟨u,trivial,trivial,v⟩⟩
  refine Injection.cleaned (r:=t) ⟨⟨?_,?_,?_⟩,?_⟩
  · intro x
    constructor
    · intro v
      obtain ⟨f,k,g⟩ := a.represented h v
      refine ⟨_,(r ..).mpr ⟨f,k,fnExt v (a.function h k) ?_,rfl⟩⟩
      intro i u
      obtain ⟨n,rfl⟩ := (a.nums.mem_domain h i).mp u
      exact (value (mem_functions.mp v).2.unique (g n)).trans
        (value (mem_functions.mp (a.function h k)).2.unique
          ((a.mem h k _).mpr ⟨n,rfl⟩)).symm
    rintro ⟨_,p⟩
    obtain ⟨f,k,rfl,_⟩ := (r ..).mp p
    exact a.function h k
  · intro _ _ v
    obtain ⟨_,k,_,rfl⟩ := (r ..).mp v
    exact (h.read.hasNumber a.codes _).mpr ⟨_,k,rfl⟩
  · intro x y z v w
    obtain ⟨f,k,rfl,rfl⟩ := (r ..).mp v
    obtain ⟨g,l,b,rfl⟩ := (r ..).mp w
    rw [a.same h k l b]
  intro x y z v w
  obtain ⟨f,k,rfl,rfl⟩ := (r ..).mp v
  obtain ⟨g,l,rfl,b⟩ := (r ..).mp w
  rw [h.read.num_inj a.codes.toDigits k l b]

end Indexed

end Old

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
