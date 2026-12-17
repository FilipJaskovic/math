import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.StockClosure
import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.RetainedZF

/-! A total notation for the object read from an available name.
Off the available stock its value is immaterial. -/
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

namespace Stage
variable {e : State D I} {L : Stage D I P C} {s : ι → Option C} {x : ι → Name C}
  {t : α → Option C} {y : α → Name C} {a b : Name C}
variable {S : Shelf C}
open Shelf


structure Reader (L : Stage D I P C) (S : Shelf C) (e : State D I) : Prop extends Calm L S e where
  default : Used S e (constant omega)
  constants : ∀ z, S.old (constant z)

theorem reader (L : Stage D I P C) (c : ∀ z, S.old (constant z)) :
    Possible (Reader L S) :=
  ((L.calm S).and (Possible.haveAt₁ (constant (C:=C) omega))).map
    fun _ ⟨h,t⟩ => ⟨h,⟨c _,t⟩,c⟩

namespace Reader
variable (h : Reader L S e)

open Classical in
def see (a : Name C) : L.Model S e :=
  if u : Used S e a then L.showName u else L.showName h.default

theorem atName (u : Used S e a) : h.see a = L.showName u := by
  unfold see
  exact dif_pos u

theorem total (z : L.Model S e) : ∃ a, Used S e a ∧ z = h.see a := by
  obtain ⟨a,u,rfl⟩ := L.full h.shape z
  exact ⟨a,u,(h.atName u).symm⟩

theorem two (u : Used S e a) (v : Used S e b) :
    h.see (Tree.pair none a b) = Material.Language.pair (h.see a) (h.see b) := by
  rw [h.atName (u.pair v h.shape),h.atName u,h.atName v]
  exact L.showPair h.shape u v

theorem belongs (u : Used S e a) (v : Used S e b) :
    Basis.reads (L.filter e) (L.basis.mem a b) ↔ h.see a ∈ h.see b := by
  rw [h.atName u,h.atName v]
  exact h.toCalm.mem _ _ u.active v.active

theorem entry (u : Used S e (node ι s x)) (z : L.Model S e) :
    z ∈ h.see (node ι s x) ↔ ∃ i, has e i ∧ enabled (L.on e) (s i) ∧ z = h.see (x i) := by
  rw [h.atName u,entries h.shape]
  exact exists_congr fun i =>
    ⟨fun ⟨k,l,r⟩ => ⟨k,l,r.trans (h.atName (u.below h.shape k)).symm⟩,
     fun ⟨k,l,r⟩ => ⟨k,l,r.trans (h.atName (u.below h.shape k))⟩⟩

theorem list (u : Used S e (Name.all x)) (z : L.Model S e) :
    z ∈ h.see (Name.all x) ↔ ∃ i, has e i ∧ z = h.see (x i) := by
  refine (h.entry u z).trans ?_
  exact exists_congr fun _ => ⟨fun ⟨k,_,r⟩ => ⟨k,r⟩,fun ⟨k,r⟩ => ⟨k,trivial,r⟩⟩

theorem noLoop (z : L.Model S e) : z ∉ z := by
  induction z using Shelf.inductionOn with | h w ih =>
  exact fun k => ih w k k

end Reader

def combo (e : State D I) (A B : Type 1) :=
  ∀ x : A, ∀ y : B, has e (x,y) ↔ has e x ∧ has e y

def restricts (e : State D I) (U : ι → Prop) :=
  ∀ i, ∀ t : U i, has e (⟨i,t⟩ : Subtype U) ↔ has e i

theorem combine (A B : Type 1) : Possible (fun e : State D I => combo e A B) := by
  apply ((Possible.each fun v : A × B => (Possible.haveAt v.1).and (Possible.haveAt v.2)).and
    (Possible.each fun i => Possible.each fun j => Possible.haveAt (i,j))).map
  exact fun _ ⟨b,c⟩ i j => ⟨b (i,j),fun ⟨k,l⟩ => c i k j l⟩

theorem restrictTest (U : ι → Prop) : Possible (fun e : State D I => restricts e U) := by
  have a := Possible.each (D:=D) (I:=I) fun i => Possible.given fun k : U i =>
    Possible.choose (L:=fun j : Subtype U => j.val = i) ⟨⟨i,k⟩,rfl⟩
  apply ((Possible.each fun j : Subtype U => Possible.haveAt j.val).and a).map
  rintro e ⟨v,w⟩ i k
  refine ⟨v _,?_⟩
  intro h
  obtain ⟨⟨j,l⟩,b,rfl⟩ := w i h k
  exact b

def portion (U : ι → Prop) (s : ι → Option C) (x : ι → Name C) :=
  node (Subtype U) (fun j => s j.val) (fun j => x j.val)

theorem Reader.part (h : Reader L S e) {U : ι → Prop} (r : restricts e U)
    (a : Used S e (portion U s x)) (z : L.Model S e) :
    z ∈ h.see (portion U s x) ↔
      ∃ i, has e i ∧ U i ∧ enabled (L.on e) (s i) ∧ z = h.see (x i) := by
  refine (h.entry a z).trans ?_
  constructor
  · rintro ⟨⟨i,k⟩,l,b,c⟩
    exact ⟨i,(r i k).mp l,k,b,c⟩
  rintro ⟨i,l,k,b,c⟩
  exact ⟨⟨i,k⟩,(r i k).mpr l,b,c⟩

end Stage
end Event
end
end CountableGround
#print axioms CountableGround.Event.Stage.Reader.part
