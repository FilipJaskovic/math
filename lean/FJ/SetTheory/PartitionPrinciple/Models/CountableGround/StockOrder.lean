import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.StockGraphs

/-! A wellordered set of the model, one place per retained
index of any one ground type. -/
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
  {t : α → Option C} {y : α → Name C} {a : Name C}
variable {S : Shelf C}
open Shelf


open DiagramSelection SymmetricTree.Stock
variable {G : Type 1} [Group G] [Action G D] [Action G I] [OrderedAction G D]
  {J : Ground D I G} [Action G C]

open Zermelo (earlier)

def numbers (C A : Type 1) := Name.all (digit (C:=C) (A:=A))
def earlierEq (i : A × A) := ¬earlier i.2 i.1
def rankOrder (C A : Type 1) := graph (earlierEq (A:=A)) (fun _ => none)
  (fun i => digit (C:=C) i.1) (fun i => digit i.2)

structure ListTest (C A : Type 1) (e : State D I) : Prop extends Digits C A e where
  list : has₁ e (numbers C A)
  ranks : Available (earlierEq (A:=A)) (fun _ => none)
    (fun i => digit (C:=C) i.1) (fun i => digit i.2) e
  split : combo e A A

theorem listTest (C A : Type 1) : Possible (fun e : State D I => ListTest C A e) := by
  apply ((digitTest C A).and ((Possible.haveAt₁ (numbers C A)).and
    ((available (earlierEq (A:=A)) (fun _ => none)
      (fun i => digit (C:=C) i.1) (fun i => digit i.2)).and (combine A A)))).map
  exact fun _ ⟨d,y,r,c⟩ => ⟨d,y,r,c⟩

omit [ArraySize] in
theorem numbersOld (J : Ground D I G) (C A : Type 1) [Action G C] :
    (stock J C).old (numbers C A) := by
  constructor
  · refine ⟨[],fun g _ => ?_⟩
    exact same (fun _ => move_constant g _)
  exact fun _ => HS_constant _ _

omit [ArraySize] in
theorem orderOld (J : Ground D I G) (C A : Type 1) [Action G C] :
    (stock J C).old (rankOrder C A) := by
  constructor
  · exact ⟨[],fun g _ => swapGraph (a:=id) (g:=g) (U:=earlierEq (A:=A)) (s:=fun _ => none)
      (x:=fun i : A × A => digit (C:=C) i.1) (y:=fun i : A × A => digit (C:=C) i.2)
      (fun i s => ⟨s,rfl,move_constant g (ordinal i.1),move_constant g (ordinal i.2)⟩)
      (fun i s => ⟨i,s,rfl⟩)⟩
  exact fun _ => HS_pair _ (HS_constant _ _) (HS_constant _ _)

namespace Reader
variable (h : Reader L (stock J C) e) (b : ListTest C A e)
include b

theorem hasNumber (z : L.Model (stock J C) e) :
    z ∈ h.see (numbers C A) ↔ ∃ i : A, has e i ∧ z = h.num i :=
  h.list ⟨numbersOld J C A,b.list⟩ z

theorem ordered {i j : A} (u : has e i) (v : has e j) :
    Material.edge (h.see (rankOrder C A)) (h.num i) (h.num j) ↔ ¬earlier j i := by
  refine (h.edges b.ranks (orderOld J C A) _ _).trans ?_
  constructor
  · rintro ⟨⟨k,l⟩,a,c,_,g,t⟩
    obtain ⟨d,r⟩ := (b.split k l).mp a
    rw [h.num_inj b.toDigits u d g,h.num_inj b.toDigits v r t]
    exact c
  exact fun t => ⟨(i,j),(b.split i j).mpr ⟨u,v⟩,t,trivial,rfl,rfl⟩

theorem order :
    Material.OrderOn (h.see (numbers C A)) (h.see (rankOrder C A)) := by
  constructor
  · intro x y k l f g
    obtain ⟨i,u,rfl⟩ := (h.hasNumber b x).mp k
    obtain ⟨j,v,rfl⟩ := (h.hasNumber b y).mp l
    exact congrArg h.num (((Zermelo.line i j).resolve_left
      ((h.ordered b v u).mp g)).resolve_right ((h.ordered b u v).mp f))
  rintro x sub ⟨y,a⟩
  obtain ⟨i,b₀,rfl⟩ := (h.hasNumber b y).mp (sub y a)
  obtain ⟨j,⟨d,l⟩,g⟩ := Zermelo.first (fun k : A => has e k ∧ h.num k ∈ x) ⟨i,b₀,a⟩
  refine ⟨_,l,?_⟩
  intro z u
  obtain ⟨r,v,rfl⟩ := (h.hasNumber b z).mp (sub z u)
  exact (h.ordered b d v).mpr fun f => g r f ⟨v,u⟩

end Reader

end Stage
end Event
end
end CountableGround
#print axioms CountableGround.Event.Stage.Reader.order
