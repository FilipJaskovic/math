import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedProjection

/-! Interpret a list of clauses whose witnesses are binary
conditions followed by diagrams above a fixed diagram. -/
namespace CountableGround
open DiagramForcing LocalClasses
open DiagramStage.Construction
open LiftedProbe (Order)
open Closure (Bound)
noncomputable section
variable [DiagramStage.Construction.ArraySize]
universe u v
variable {X : Type u} {Y : Type v} {D I A : Type 1} [Order D]

namespace Event

variable {Z : Type 2}

open SymmetricTree Tree Name
variable {P C ι α : Type 1} [Order P]


theorem Possible.bySheet [Capacity ArraySize.K] {U : Sheet I → A → Prop} (k : Size ArraySize.K A) :
    Possible (fun e : State D I => (∃ a, U e.F a) → ∃ a, has e a ∧ U e.F a) := by
  apply (Certified.fixed (I:=I) (P:=fun _ => True) (fun _ => trivial)).fromList k Event.key
  intro u h F _
  by_cases g : ∃ a, U F a
  · obtain ⟨a,v⟩ := g
    exact (Late.get (b:=scope u) (p:=saved u) (h a)).map fun _ _ c _ => ⟨a,c,v⟩
  exact .fixed fun _ _ b => (g b).elim

theorem Possible.clause (bits : A → Bin I) (P : A → Prop) :
    Possible (fun e : State D I =>
      (∃ a, (bits a).Read e.F ∧ P a) → ∃ a, has e a ∧ (bits a).Read e.F ∧ P a) := by
  apply (Answers.keep (D:=D) bits P).map
  rintro _ g ⟨a,t,p⟩
  obtain ⟨b,k,v,r⟩ := g ⟨a,p,t⟩
  exact ⟨b,k,r,v⟩

end Event
end
end CountableGround

namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section
variable [DiagramStage.Construction.ArraySize]

variable {μ N : Type 1} [Index μ] [Columns μ]

open CountableGround.Closure
namespace Setup
variable {spec : Stage μ → Prop} {S : Setup μ N spec}
namespace Suborder

namespace Frame
variable [Presentation S] {R : Frame S}


open CountableGround Event SymmetricTree Tree Name Event.Stage
open ProductName SymmetricTree.Stock
variable {e : State R.Pos R.I} {p q : R.Pos} {i j : R.I}

variable {B W : Type 1}
abbrev Lines (q : R.Pos) (B W : Type 1) := Clauses B (Above q) W R.I


def here (e : State R.Pos R.I) (t : Above q) :=
  has e t.val ∧ (Event.down e.d).seen t.val

omit [Columns μ] in
theorem aboveTest (q : R.Pos) :
    Possible (fun e : State R.Pos R.I => ∀ r : Above q, has e r ↔ has e r.val) := by
  have t (p : R.Pos) : Possible (fun e : State R.Pos R.I => ∀ a : q ≤ p,
      has e (⟨p,a⟩ : Above q)) := by
    by_cases k : q ≤ p
    · exact (Possible.haveAt (⟨p,k⟩ : Above q)).map fun _ h _ => h
    exact .fixed fun _ a => (k a).elim
  apply ((Possible.each fun r : Above q => Possible.haveAt r.val).and (Possible.each t)).map
  exact fun _ ⟨u,v⟩ r => ⟨u r,fun h => v r.val h r.over⟩

abbrev LineIndex (q : R.Pos) (B W : Type 1) := Above q × W × B × R.I

def picture (bits : B → Bin R.I) (w : W → R.Point) (T : Lines q B W) :
    Picture R (LineIndex q B W) where
  used a := T a.2.2.1 a.1 a.2.1 a.2.2.2
  mark a := ⟨bits a.2.2.1,a.1.val⟩
  x a := w a.2.1
  y a := point a.2.2.2

structure Prepared (bits : B → Bin R.I) (w : W → R.Point) (T : Lines q B W)
    (e : State R.Pos R.I) : Prop where
  ready : (picture bits w T).ready e
  above : ∀ r : Above q, has e r ↔ has e r.val
  c₁ : combo e (Above q) (W × B × R.I)
  c₂ : combo e W (B × R.I)
  c₃ : combo e B R.I
  picks : ∀ r : Above q, has e r → ∀ u, has e u →
    (∃ z : B × R.I, (bits z.1).Read e.F ∧ T z.1 r u z.2) →
    ∃ z : B × R.I, has e z ∧ (bits z.1).Read e.F ∧ T z.1 r u z.2

omit [Columns μ] in
theorem prepareLines (bits : B → Bin R.I) (w : W → R.Point) (T : Lines q B W) :
    Possible (Prepared bits w T) := by
  have a := Possible.each (D:=R.Pos) (I:=R.I) fun r : Above q => Possible.each fun u =>
    Possible.clause (fun z : B × R.I => bits z.1) (fun z => T z.1 r u z.2)
  apply ((picture bits w T).prepare.and ((aboveTest q).and
    ((Event.Stage.combine (Above q) (W × B × R.I)).and
      ((Event.Stage.combine W (B × R.I)).and ((Event.Stage.combine B R.I).and a))))).map
  exact fun _ ⟨t,b,d,f,g,h⟩ => ⟨t,b,d,f,g,h⟩

variable {T : Lines q B W} {bits : B → Bin R.I} {w : W → R.Point}
theorem Prepared.edges (a : Prepared bits w T e) (h : Good R e)
    (b : (picture bits w T).Supported q) (x y : R.V e) :
    Material.edge (h.read.see (picture bits w T).name) x y ↔
      ∃ r u z i, here e r ∧ has e u ∧ has e z ∧ has e i ∧ (bits z).Read e.F ∧ T z r u i ∧
        x = h.read.see (w u) ∧ y = h.labAt i := by
  refine (Picture.edges h a.ready b x y).trans ?_
  constructor
  · rintro ⟨⟨r,u,z,i⟩,l,f,⟨g,t⟩,v,k⟩
    obtain ⟨d,m⟩ := (a.c₁ r (u,z,i)).mp l
    obtain ⟨n,c⟩ := (a.c₂ u (z,i)).mp m
    obtain ⟨j,o⟩ := (a.c₃ z i).mp c
    exact ⟨r,u,z,i,⟨(a.above r).mp d,t⟩,n,j,o,g,f,v,k⟩
  rintro ⟨r,u,z,i,⟨d,t⟩,n,j,o,g,f,v,k⟩
  exact ⟨(r,u,z,i),(a.c₁ _ _).mpr ⟨(a.above r).mpr d,(a.c₂ _ _).mpr
    ⟨n,(a.c₃ _ _).mpr ⟨j,o⟩⟩⟩,f,⟨g,t⟩,v,k⟩

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Suborder.Frame
#print axioms Prepared.edges
#print axioms prepareLines
