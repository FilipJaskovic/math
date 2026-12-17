import FJ.SetTheory.PartitionPrinciple.Forcing.TileGround
import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.GraphValues

/-!
A single child mark makes each orbit relation functional at compatible
placements. The action on W is on name tokens, before evaluation.
-/
namespace DiagramForcing
open LiftedProbe (Order Join leOfEq)
open LiftedProbe.Order (trans)
open HorizontalProbe (Monoid)
open DiagramStage (System)
open DiagramStage.System (endpt root source fits)
open DiagramSelection
noncomputable section

variable {T P G I : Type 1} [Monoid T] [Order P] [Mul P] [System P T]
open LocalClasses
variable {kind : I → Bool} {p r s : Tile P T I kind}
  [Group G] [Action G I] [Colored G kind] {W A Z : Type 1} [Action G W]

namespace Seed

/-- The index of the identity arrow of a full tile. -/
def centre (r : Tile P T I kind) (j : I) : Prop :=
  ∃ w, endpt w = (1 : T) ∧ root w = (1 : T) ∧ r.puts (.inr w) j

omit [Colored G kind] in
theorem marked (h : p.Full) : ∃ j, centre p j ∧ kind j = false := by
  obtain ⟨w,l,m⟩ := System.idAt (P := P) (1 : T)
  obtain ⟨j,u⟩ := (p.positions (.inr w)).mp (Tile.freeSlot h _)
  exact ⟨j,⟨w,l,m,u⟩,p.typed u⟩

variable {j : I} {g h : G}

theorem determine (a : centre p j) (x : g • p ≤ r) (y : h • p ≤ r)
    (z : g • j = h • j) : ∀ i, p.contains i → g • i = h • i := by
  obtain ⟨w,l,m,u⟩ := a
  obtain ⟨b,x⟩ := x
  obtain ⟨c,y⟩ := y
  have v := (Tile.moved g p _ _).mpr u
  have v' := (Tile.moved h p _ _).mpr u
  rw [z] at v
  have e : b * w = c * w := Sum.inr.inj (r.faithful (x.carry v) (y.carry v'))
  have hp : p.level ≤ 1 := m ▸ (show p.level ≤ root w from Tile.allowed u)
  have ph := Order.antisymm hp (HorizontalProbe.initial _)
  rw [System.rightUnit l (m.trans (ph.symm.trans x.fromLevel.symm)),
      System.rightUnit l (m.trans (ph.symm.trans y.fromLevel.symm))] at e
  subst c
  rintro i ⟨z,k⟩
  exact r.single (x.carry ((Tile.moved g p _ _).mpr k)) (y.carry ((Tile.moved h p _ _).mpr k))


structure Entry (G W : Type 1) [Group G] [Action G I] [Action G W]
    {P T : Type 1} [Monoid T] [Order P] [Mul P] [System P T] (p : Tile P T I kind) where
  symbol : W
  label : I
  rootMark : centre p label
  supported : ∀ g : G, (∀ i, p.contains i → g • i = i) → g • symbol = symbol

namespace Entry
variable (e : Entry G W p)

def put (r : Tile P T I kind) (i : I) (w : W) : Prop :=
  ∃ g : G, g • p = r ∧ g • e.label = i ∧ g • e.symbol = w

theorem fixed (a : G) (r : Tile P T I kind) (i : I) (w : W) :
    e.put (a • r) (a • i) (a • w) ↔ e.put r i w := by
  constructor
  · rintro ⟨g,u,v,z⟩
    exact ⟨Inv.inv a * g,by rw [Action.compose,u,cancelAct],
      by rw [Action.compose,v,cancelAct], by rw [Action.compose,z,cancelAct]⟩
  · rintro ⟨g,rfl,rfl,rfl⟩
    exact ⟨a*g,Action.compose _ _ _,Action.compose _ _ _,Action.compose _ _ _⟩

theorem literal {u v : W} {t} (a : e.put r j u) (b : e.put s j v) (x : r ≤ t)
    (y : s ≤ t) : u = v := by
  obtain ⟨g,rfl,rfl,rfl⟩ := a
  obtain ⟨h,rfl,k,rfl⟩ := b
  have z := determine e.rootMark y x k
  have d := e.supported (Inv.inv g * h) (fun i hi => by
    rw [Action.compose,z i hi,cancelAct])
  simpa only [Action.compose,undoAct] using (congrArg (fun t => g • t) d).symm


variable (d : Cone (Tile P T I kind)) (L : I → A) (val : W → Z)

def graph (a : A) (z : Z) : Prop :=
  ∃ r i w, d.seen r ∧ e.put r i w ∧ L i = a ∧ val w = z

theorem function (inj : Function.Injective L) : Assemble.single (e.graph d L val) := by
  rintro _ _ _ ⟨r,i,u,k,l,rfl,rfl⟩ ⟨s,j,v,m,n,o,rfl⟩
  obtain ⟨t,_,x,y⟩ := d.common _ _ k m
  have eq := inj o
  subst j
  exact congrArg val (e.literal l n x y)

theorem input {a z} (h : e.graph d L val a z) :
    ∃ i, kind i = false ∧ L i = a := by
  obtain ⟨r,i,w,_,⟨g,rfl,rfl,rfl⟩,rfl,_⟩ := h
  obtain ⟨b,_,_,l⟩ := e.rootMark
  exact ⟨_,(g • p).typed ((Tile.moved g p _ _).mpr l),rfl⟩

theorem covers (h : d.seen p) : e.graph d L val (L e.label) (val e.symbol) :=
  ⟨p,e.label,e.symbol,h,⟨1,Action.ident _,Action.ident _,Action.ident _⟩,rfl,rfl⟩

end Entry

end Seed
end
end DiagramForcing

#print axioms DiagramForcing.Seed.Entry.function
#print axioms DiagramForcing.Seed.Entry.fixed
#print axioms DiagramForcing.Seed.Entry.covers
