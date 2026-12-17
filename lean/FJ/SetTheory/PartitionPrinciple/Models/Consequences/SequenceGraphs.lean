import FJ.SetTheory.PartitionPrinciple.Models.Consequences.SequenceNames
import FJ.SetTheory.PartitionPrinciple.Cardinals.Powers

/-! Every function from the internal index set to the visible labels
is read from a single packet. Equal graphs give equal packets. -/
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



namespace Stream.Ready
open Material Material.Cardinals
open Material.Language (pair pair_eq)
variable (a : Ready R e) (h : Good R e)
variable [Material.Sets (R.V e)] [Base (R.V e)] {A : R.V e}
include a

theorem identifies {w : Packet R} (k : has e w) {f : R.V e}
    (m : f ∈ functions (domain h) A)
    (n : ∀ i, edge f (h.read.num i) (h.labAt (w.data i))) :
    f = h.read.see (name w) := by
  obtain ⟨p,t⟩ := mem_functions.mp m
  apply Sets.ext
  intro z
  rw [a.mem h k]
  constructor
  · intro l
    obtain ⟨x,y,u,_,rfl⟩ := Sets.prod_mem.mp (p _ l)
    obtain ⟨i,rfl⟩ := (a.mem_domain h x).mp u
    exact ⟨i,congrArg _ (t.val l (n i))⟩
  rintro ⟨i,rfl⟩
  exact n i

theorem graph {w : Packet R} (k : has e w)
    (d : ∀ n, h.labAt (w.data n) ∈ A) :
    h.read.see (name w) ∈ functions (domain h) A := by
  have t (i : Index) := (a.mem_domain h _).mpr ⟨i,rfl⟩
  refine mem_functions.mpr ⟨?_,⟨?_,?_,?_⟩⟩
  · intro z v
    obtain ⟨i,rfl⟩ := (a.mem h k z).mp v
    exact Material.product.mpr ⟨t i,d i⟩
  · intro x
    constructor
    · intro v
      obtain ⟨i,rfl⟩ := (a.mem_domain h _).mp v
      exact ⟨_,(a.entry h k i _).mpr rfl⟩
    rintro ⟨y,l⟩
    obtain ⟨i,u⟩ := (a.mem h k (pair x y)).mp l
    exact (a.mem_domain h _).mpr ⟨_,(pair_eq u).1⟩
  · intro x y l
    obtain ⟨i,u⟩ := (a.mem h k (pair x y)).mp l
    exact (pair_eq u).2.symm ▸ d i
  intro x y z l v
  obtain ⟨i,u⟩ := (a.mem h k (pair x y)).mp l
  obtain ⟨rfl,rfl⟩ := pair_eq u
  exact ((a.entry h k i _).mp v).symm

theorem decodes {Y : Above q → R.I → Prop}
    (seen : (Event.down e.d).seen q)
    (d : Decodes h (Tokens.simple Y) point (el A))
    (later : ∀ {r t}, r ≤ t → ∀ {i}, Y r i → Y t i)
    (early : ∀ {r t}, r ≤ t → ∀ {i}, R.ground.has r.val i → Y t i → Y r i) :
    Decodes h (Tokens.simple (Ground.Arrays.packets PUnit.{2} Index Y)) name
      (el (functions (domain h) A)) where
  names z := by
    constructor
    · intro m
      obtain ⟨x,v,rfl⟩ := h.read.total z
      have l := (mem_functions.mp m).2
      have n (i : Index) := (a.mem_domain h _).mpr ⟨i,rfl⟩
      have y (i : Index) : ∃ j : R.I, has e j ∧
          edge (h.read.see x) (h.read.num i) (h.labAt j) := by
        obtain ⟨b,o⟩ := l.apply (n i)
        obtain ⟨_,j,_,c,_,rfl⟩ := (d.names b).mp (l.dst o)
        exact ⟨_,c,o⟩
      obtain ⟨w,k,c⟩ := a.represent h v y
      obtain ⟨p,b,g⟩ := (a.packetTest w k).2.1
      obtain ⟨r,o,f⟩ := h.above seen b
      refine ⟨r,w,o,k,?_,a.identifies h k m c⟩
      intro i
      obtain ⟨s,j,t,u,a',v'⟩ := (d.names _).mp (l.dst (c i))
      obtain rfl := h.distinct (a.data k i) u v'
      obtain ⟨_,_,r',s'⟩ := h.common o t
      exact early r' (R.ground.mono f (g i)) (later s' a')
    rintro ⟨r,w,b,k,u,rfl⟩
    exact a.graph h k fun i => (d.names _).mpr ⟨r,_,b,a.data k i,u i,rfl⟩
  same := by
    intro r s t w v _ _ _ l k _ _ _ _
    constructor
    · exact fun b => congrArg (fun t => h.read.see (name t)) b
    intro eq
    apply Ground.Packet.ext (Subsingleton.elim _ _)
    intro i
    have b := (a.entry h l i _).mpr rfl
    rw [eq] at b
    exact h.distinct (a.data l i) (a.data k i) ((a.entry h k i _).mp b)

end Stream.Ready

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
