import FJ.SetTheory.PartitionPrinciple.Models.Wide.FiveTests

/-! The internal alternatives for the wide diagram order. The three
cases use the same material universe for both directions of comparison. -/
namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable [ArraySize] {μ N : Type 1} [Index μ] [Columns μ]

open CountableGround.Closure
namespace Setup
variable {S : Setup μ N}
namespace Suborder

namespace Frame
variable {R : Frame S}


open CountableGround Event SymmetricTree Tree Name Event.Stage
open ProductName SymmetricTree.Stock
variable {e : State R.D R.I} {p q : R.D} {i j : R.I}


open Ground Ground.Rules
variable {m : Tests R} {c : Bin R.I} {x y : R.Point} {h : Good R e}
namespace Pair

variable (s : Pair (input x y) p c)

theorem presentAt (u : (R.run.filter e).seen s.endMark) :
    (Event.down e.d).seen s.q := by
  obtain ⟨r,d,k⟩ := u.2
  exact ⟨r,d,Order.trans s.over k⟩

/-- Keep the diagram bound in the first case and the exact outside
set in the third. These are needed again for the equality partition. -/
def detailed (h : Good R e) [Material.Sets (R.V e)] :=
  let X := h.read.see x
  let Y := h.read.see y
  let P := h.sort true
  let O := h.read.see s.outsideName
  ((∃ l, Material.OrderOn X l) ∧
     ∀ i, has e i → h.labAt i ∈ X → R.ground.has s.a.dia i) ∨
  (∃ a b, Material.Injection (Material.rows X Y) (Material.el P) a ∧
    Material.Injection (Material.el P) (Material.el X) b) ∨
  (s.Outside e ∧ Material.sub O (h.sort false) ∧ ∃ a b i m j, a ≠ b ∧
    Material.Injection (Material.rows X Y) (Material.both P O) i ∧
    Material.Injection (Material.el P) (Material.el O) m ∧
    Material.Injection (Material.copies a b O) (Material.el X) j)

theorem wideDetailed [WideColumns μ] : Possible (fun e => (R.run.filter e).seen s.endMark →
    ∀ h : Good R e, ∀ [Material.Sets (R.V e)], Family R e → Input h x y →
    s.detailed h) := by
  have common := (lexicon s.pin).and (rowTests (input x y))
  rcases s.both.split with ⟨a,b⟩|⟨a,b⟩|g
  · apply (Bounded.prepare (R:=R) s.a.dia).map
    intro e l u h _ _ d
    have v := s.presentAt u
    have t : (Event.down e.d).seen s.a.dia := by
      obtain ⟨r,k,o⟩ := v
      exact ⟨r,k,Order.trans s.le₁ o⟩
    left
    have small : ∀ z, z ∈ h.read.see x →
        ∃ i, has e i ∧ R.ground.has s.a.dia i ∧ z = h.labAt i := by
      intro z m
      obtain ⟨r,i,_,k,w,y⟩ := ((s.elements d v).names _).mp m
      let cone : Cone (Above s.q) := ⟨fun z => z = r,by
        rintro _ _ rfl rfl; exact ⟨_,rfl,Order.rfl,Order.rfl⟩⟩
      exact ⟨i,k,s.outer.inside s.both.children (a.none s.outer.above₂ u.1)
        (b.none s.outer.above₁ u.1) cone i ⟨r,rfl,w.2⟩,y⟩
    refine ⟨⟨_,Bounded.wellordered h l t small⟩,fun i a k => ?_⟩
    obtain ⟨j,f,g,y⟩ := small _ k
    exact (h.distinct a f y).symm ▸ g
  · apply (common.and (s.nearGraphs a b)).map
    rintro e ⟨⟨l,k⟩,o,j⟩ u h _ f d
    have v := s.presentAt u
    let z : s.startBits.Trial := ⟨e.F,1,u.1⟩
    have P := h.parents f v
    obtain ⟨_,a⟩ := o h z rfl _ _ (s.quotientRows d v l k) P
    obtain ⟨_,b⟩ := j h z rfl _ _ P (s.elements d v)
    exact .inr (.inl ⟨_,_,a,b⟩)
  have side := (s.prepareOutside.and R.doubles).and
    ((Possible.haveAt s.j).and (compareAt s.parent))
  apply (common.and (side.and (s.farGraphs g))).map
  rintro e ⟨⟨l,k⟩,⟨⟨v,w⟩,z,m⟩,o,j⟩ u h _ f d
  have a := s.presentAt u
  let y : s.startBits.Trial := ⟨e.F,1,u.1⟩
  have O := v.labels h
  obtain ⟨_,b⟩ := o h y rfl _ _ (s.quotientRows d a l k) (h.join (h.parents f a) O)
  obtain ⟨_,p⟩ := j h y rfl _ _ (w.copies h O) (s.elements d a)
  obtain ⟨n,_,b',_⟩ := m h f z
  have b'' : Material.Injection (Material.el (h.sort true))
      (Material.el (h.read.see s.outsideName)) n :=
    ⟨⟨b'.defined,fun _ z' r => v.inside h f z u.2 z' (b'.dst r),b'.unique⟩,b'.separates⟩
  exact .inr (.inr ⟨v,v.sub h f,_,_,_,_,_,w.distinct h,b,b'',p⟩)

theorem wideInternal [WideColumns μ] : Possible (fun e => (R.run.filter e).seen s.endMark →
    ∀ h : Good R e, ∀ [Material.Sets (R.V e)], Family R e → Input h x y →
    Material.Five (h.read.see x) (h.read.see y) (h.sort true) (h.sort false)) := by
  apply s.wideDetailed.map
  intro e t u h _ f d
  rcases t u h f d with ⟨⟨a,k⟩,_⟩|l|⟨_,y,b,c,i,m,j,z⟩
  · exact .inl ⟨_,a,fun _ => id,k⟩
  · exact .inr (.inl l)
  exact .inr (.inr ⟨_,b,c,i,m,j,y,z⟩)

end Pair

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
