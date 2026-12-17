import FJ.SetTheory.PartitionPrinciple.Models.Consequences.ChildSquare

/-! An internal wellorderable row is confined to every retained diagram
containing the index and supporting the relation. A fresh copy moves
any potential counterexample beyond the diagram bounding the row. -/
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



open Material.Cardinals
variable {x : R.Point} {h : Good R e}

theorem smallRows (R : Frame S) [Regime R] : Possible (fun e => ∀ h : Good R e, Family R e →
    ∀ [Material.Sets (R.V e)] [Base (R.V e)],
      ∀ D, Material.sub D (h.sort false) → WO D → Fits h D) := by
  apply (R.typesWithBounds.and (R.canonicalPartition.and R.seed)).map
  rintro e ⟨k,w,b⟩ h f _ _ D v o
  have n := noOrder (b h f).choiceWO (w h f)
  rcases k h f D v with a|u|u
  · exact a.2
  · exact (n (o.down u.bwd)).elim
  obtain ⟨r,d⟩ := BadProjection (w h f)
  obtain ⟨j,t⟩ := nonempty n
  exact (n (o.down (((d.2.2 j t).bwd.trans
    (sub_le (fun _ m => ((mem_row (fnEv r)).mp m).1))).trans u.bwd))).elim

namespace Row
def ask (x : R.Point) (i j : R.I) :=
  R.run.basis.mem (Tree.pair none (point i) (point j)) x

theorem moves (g : R.G) (f : move g x ≈ₜ x) (i j : R.I) (m : R.P) :
    (ask x (g • i) (g • j)).holds (g • m) ↔ (ask x i j).holds m := by
  have a : move g (Tree.pair none (point i) (point j)) ≈ₜ
      Tree.pair none (point (g • i)) (point (g • j)) := by
    rw [move_pair]
    exact pair_match (moveBadge _ _) (moveBadge _ _)
  exact (atoms R.ground ArraySize.K).mem_move atoms_move a f

theorem reads (h : Good R e) (u : Used R.names e x) (a : has e i) (b : has e j) :
    (∃ m, (R.run.filter e).seen m ∧ (ask x i j).holds m) ↔
      Material.edge (h.read.see x) (h.labAt i) (h.labAt j) := by
  have v := h.pointUsed a
  have w := h.pointUsed b
  refine (h.read.belongs (v.pair w h.read.shape) u).trans ?_
  rw [h.read.two v w]
  exact Iff.rfl

def sealed (x : R.Point) (i : R.I) (p : R.D) (m : R.P) :=
  ∀ n, m ≤ n → ∀ j, (ask x i j).holds n → R.ground.has p j

def escape (x : R.Point) (i : R.I) (q : R.D) (m : R.P) :=
  ∃ j, ¬R.ground.has q j ∧ (ask x i j).holds m

theorem separation (a : fixes p x) (b : R.ground.has p i) (l : p ≤ q) :
    DenseHere (Marked.bare R.ground ArraySize.K q)
      (fun m => sealed x i p m ∨ escape x i q m) := by
  intro m o
  by_cases s : sealed x i p m
  · exact ⟨m,Order.rfl,.inl s⟩
  unfold sealed at s
  obtain ⟨n,c⟩ := Classical.not_forall.mp s
  obtain ⟨d,s⟩ := Classical.not_imp.mp c
  obtain ⟨j,u⟩ := Classical.not_forall.mp s
  obtain ⟨v,z⟩ := Classical.not_imp.mp u
  obtain ⟨t,k,w⟩ := oneMore n j
  let y := Marked.bare R.ground ArraySize.K p
  have e : y ≤ m := ⟨Order.trans l o.dia,fun h => h.elim⟩
  have r : m ≤ t := Order.trans d k
  obtain ⟨g,t',f,dis,le,ge⟩ := (Marked.space R.ground ArraySize.K).copy
    (Marked.restrict_face (Order.trans e r)) (Marked.restrict_chain e t).le
  have f' : R.ground.Fix p g := f
  have moved := (moves g (a g f') i j t).mpr (Value.stronger _ k v)
  rw [f' i b] at moved
  refine ⟨t',Order.trans (Marked.restrict_le r) le,.inr
    ⟨g • j,?_,Value.stronger _ ge moved⟩⟩
  intro u
  have h : R.ground.has p (g • j) :=
    dis _ ((R.ground.moved _ _ _).mpr w) (R.ground.mono o.dia u)
  have fixed := f'.inv _ h
  rw [cancelAct] at fixed
  exact z (fixed.symm ▸ h)


theorem limits (a : fixes p x) (b : R.ground.has p i) (l : p ≤ q) :
    Possible (fun e => (Event.down e.d).seen q →
      (∀ j, has e j → (∃ m, (R.run.filter e).seen m ∧ (ask x i j).holds m) →
        R.ground.has q j) →
      ∀ j, has e j → (∃ m, (R.run.filter e).seen m ∧ (ask x i j).holds m) →
        R.ground.has p j) := by
  have keep := Possible.each (D:=R.D) (I:=R.I) fun m =>
    Possible.given fun u : escape x i q m => Possible.choose u
  apply ((encounter (R:=R) (separation a b l)).and keep).map
  intro e v t u j _ z
  obtain ⟨m,k,g,h|h⟩ := v.1 ⟨fun _ _ _ l => l.elim,t⟩
  · obtain ⟨n,w,f⟩ := z
    obtain ⟨y,_,r,s⟩ := (R.run.filter e).common _ _ g w
    exact h _ r _ (Value.stronger _ s f)
  obtain ⟨j,k,r,f⟩ := v.2 m k h
  exact (r (u j k ⟨m,g,f⟩)).elim

def Enclosed (h : Good R e) (D : R.V e) (i : R.I) (p : R.D) :=
  ∀ j, has e j → Material.edge D (h.labAt i) (h.labAt j) → R.ground.has p j

theorem confined (a : fixes p x) (b : R.ground.has p i) :
    Possible (fun e => (Event.down e.d).seen p → ∀ h : Good R e,
      Used R.names e x → has e i → (∃ q, (Event.down e.d).seen q ∧
        Enclosed h (h.read.see x) i q) → Enclosed h (h.read.see x) i p) := by
  apply (Possible.each (fun q => Possible.given fun l : p ≤ q => limits a b l)).map
  rintro e v u h g y ⟨q,z,w⟩
  obtain ⟨t,⟨m,r,k⟩,l,d⟩ := (Event.down e.d).common _ _ u z
  have s := v m (h.kept _ r) (Order.trans l k) (Event.old r)
    (fun j f t => R.ground.mono (Order.trans d k) (w j f ((reads h g y f).mp t)))
  exact fun j f t => s j f ((reads h g y f).mpr t)

theorem enclosure (R : Frame S) : Possible (fun e =>
    ∀ x, Used R.names e x → ∀ i, has e i → ∀ p, has e p →
      fixes p x → R.ground.has p i → (Event.down e.d).seen p →
      ∀ h : Good R e, (∃ q, (Event.down e.d).seen q ∧ Enclosed h (h.read.see x) i q) →
        Enclosed h (h.read.see x) i p) := by
  have k : Possible (fun e => ∀ x, Used R.names e x → ∀ i, has e i → ∀ p, has e p →
      fixes p x → R.ground.has p i → (Event.down e.d).seen p →
      ∀ h : Good R e, Used R.names e x → has e i →
        (∃ q, (Event.down e.d).seen q ∧ Enclosed h (h.read.see x) i q) →
          Enclosed h (h.read.see x) i p) :=
    liftName fun _ _ => Possible.each fun _ => Possible.each fun _ =>
      Possible.given fun a => Possible.given fun b => confined a b
  exact k.map fun _ d x u i a p v l t m h => d x u i a p v l t m h u a

end Row

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
