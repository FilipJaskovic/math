import FJ.SetTheory.PartitionPrinciple.Models.Consequences.SequencePowers
import FJ.SetTheory.PartitionPrinciple.Cardinals.PowerBounds

/-! Both sorts of labels consist of subsets of the same wellorderable
set. The internal product coding on this set uses a retained ground pairing. -/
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
namespace Alphabet
abbrev K := ArraySize.K
def carrier (h : Good R e) := h.read.see (numbers R.C K)

def code (x : K × K) : K := Classical.choose ArraySize.pairing.pairs x
theorem unique : Function.Injective code := Classical.choose_spec ArraySize.pairing.pairs

def mark (R : Frame S) (x : K × K) : R.Point :=
  Tree.pair none (Tree.pair none (digit x.1) (digit x.2)) (digit (code x))
def pairs (R : Frame S) := Name.all (mark R)

theorem old (R : Frame S) : R.names.old (pairs R) := by
  constructor
  · refine ⟨[],fun g _ => Tree.same (fun i : K × K => ?_)⟩
    change move g (mark R i) ≈ₜ _
    unfold mark
    rw [move_pair,move_pair]
    exact pair_match (pair_match (move_constant _ _) (move_constant _ _)) (move_constant _ _)
  exact fun _ => HS_pair _ (HS_pair _ (HS_constant _ _) (HS_constant _ _)) (HS_constant _ _)

def pt (n : Nat) : K := Classical.choose ArraySize.pairing.numbers n

structure Ready (R : Frame S) (e : State R.D R.I) : Prop where
  base : ListTest R.C K e
  table : has₁ e (pairs R)
  pairTest : combo e K K
  markTest : ∀ x, has e x → has e (code x)
  head : has e (pt 0)
  next : has e (pt 1)

theorem ready (R : Frame S) : Possible (Ready R) := by
  apply ((listTest R.C K).and ((Possible.haveAt₁ (pairs R)).and
    ((Event.Stage.combine K K).and ((Possible.each fun x => Possible.haveAt (code x)).and
      ((Possible.haveAt (pt 0)).and (Possible.haveAt (pt 1))))))).map
  exact fun _ ⟨a,b,c,d,g,t⟩ => ⟨a,b,c,d,g,t⟩

namespace Ready
variable (a : Ready R e) (h : Good R e)
include a

theorem read (x y : R.V e) :
    edge (h.read.see (pairs R)) x y ↔ ∃ r s : K, has e r ∧ has e s ∧
      x = pair (h.read.num r) (h.read.num s) ∧ y = h.read.num (code (r,s)) := by
  have t (r s : K) (l : has e r) (v : has e s) : h.read.see (mark R (r,s)) =
      pair (pair (h.read.num r) (h.read.num s)) (h.read.num (code (r,s))) := by
    have b := h.read.tag a.base.toDigits l
    have c := h.read.tag a.base.toDigits v
    have d := h.read.tag a.base.toDigits (a.markTest _ ((a.pairTest _ _).mpr ⟨l,v⟩))
    exact (h.read.two (b.pair c h.read.shape) d).trans (congrArg (fun z => Material.Language.pair z (h.read.num (code (r,s)))) (h.read.two b c))
  refine (h.read.list ⟨old R,a.table⟩ (pair x y)).trans ?_
  constructor
  · rintro ⟨⟨r,s⟩,b,u⟩
    obtain ⟨l,v⟩ := (a.pairTest r s).mp b
    exact ⟨r,s,l,v,pair_eq (u.trans (t r s l v))⟩
  rintro ⟨r,s,l,v,rfl,rfl⟩
  exact ⟨_,(a.pairTest _ _).mpr ⟨l,v⟩,(t r s l v).symm⟩

variable [Material.Sets (R.V e)]

theorem contains (f : Family R e) (v : Bool) : sub (h.sort v) (Sets.power (carrier h)) := by
  intro _ m
  obtain ⟨i,l,_,rfl⟩ := (h.onSide f _ _).mp m
  apply Sets.power_mem.mpr
  intro z b
  obtain ⟨⟨r,k⟩,a',_,t⟩ := (h.read.entry (h.pointUsed l) z).mp b
  exact (h.read.hasNumber a.base _).mpr ⟨k,((h.lab.combo r k).mp a').2,t⟩

theorem square : carrier h ⊗ carrier h ≼ carrier h := by
  refine Injection.cleaned (r:=h.read.see (pairs R)) ⟨⟨?_,?_,?_⟩,?_⟩
  · intro z
    constructor
    · intro m
      obtain ⟨r,s,y,b,rfl⟩ := Sets.prod_mem.mp m
      obtain ⟨u,d,rfl⟩ := (h.read.hasNumber a.base r).mp y
      obtain ⟨v,c,rfl⟩ := (h.read.hasNumber a.base s).mp b
      exact ⟨_,(a.read h ..).mpr ⟨u,v,d,c,rfl,rfl⟩⟩
    rintro ⟨y,b⟩
    obtain ⟨u,v,k,c,rfl,_⟩ := (a.read h ..).mp b
    exact product.mpr ⟨(h.read.hasNumber a.base _).mpr ⟨_,k,rfl⟩,
      (h.read.hasNumber a.base _).mpr ⟨_,c,rfl⟩⟩
  · intro x y b
    obtain ⟨u,v,k,c,_,rfl⟩ := (a.read h ..).mp b
    exact (h.read.hasNumber a.base _).mpr ⟨_,a.markTest _ ((a.pairTest _ _).mpr ⟨k,c⟩),rfl⟩
  · intro _ _ _ b o
    obtain ⟨u,v,k,c,rfl,rfl⟩ := (a.read h ..).mp b
    obtain ⟨i,j,z,g,m,rfl⟩ := (a.read h ..).mp o
    rw [h.read.num_inj a.base.toDigits k z (pair_eq m).1,h.read.num_inj a.base.toDigits c g (pair_eq m).2]
  intro _ _ _ b o
  obtain ⟨u,v,k,c,rfl,rfl⟩ := (a.read h ..).mp b
  obtain ⟨i,j,z,g,rfl,m⟩ := (a.read h ..).mp o
  have eq := unique (h.read.num_inj a.base.toDigits (a.markTest _ ((a.pairTest _ _).mpr ⟨k,c⟩))
    (a.markTest _ ((a.pairTest _ _).mpr ⟨z,g⟩)) m)
  cases eq
  rfl

theorem laws [Base (R.V e)] (f : Family R e) (t : Material.Cardinals.Basis (h.sort false) (h.sort true)) :
    PowerLaws (h.sort false) (h.sort true) (carrier h) := by
  refine powerLaws t (a.contains h f _) (a.contains h f _) ⟨_,h.read.order a.base⟩ (a.square h)
    ((h.read.hasNumber a.base _).mpr ⟨_,a.head,rfl⟩)
    ((h.read.hasNumber a.base _).mpr ⟨_,a.next,rfl⟩) ?_
  intro l
  exact Nat.zero_ne_one (Classical.choose_spec ArraySize.pairing.numbers
    (h.read.num_inj a.base.toDigits a.head a.next l))

end Ready
end Alphabet

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
