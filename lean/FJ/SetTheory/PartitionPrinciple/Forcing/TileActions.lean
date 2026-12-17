import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.OrbitPaths
import FJ.SetTheory.PartitionPrinciple.Forcing.Cofinality

/-! Above a fixed base placement the full permutation group is
replaced by its pointwise stabilizer. -/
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
open Ground (Above)
open Point
variable {kind : I → Bool} {q p t : Tile P T I kind} {K L κ : Type 1} {α β E : P}
variable [Group G] [Action G I] [Colored G kind]

abbrev Club (G : Type 1) [Group G] [Action G I] (q : Tile P T I kind) :=
  (fixed (Tile.sites P T kind) G q).Elem

theorem clubFix (a : Club G q) : a.val • q = q := Tile.rigid _ _ a.ok

namespace Ground.Above
theorem ext {D : Type 1} [Order D] {x : D} {a b : Above x} (e : a.val = b.val) : a = b := by
  cases a; cases b; simp_all only

def move (a : Club G q) (r : Above q) : Above q :=
  ⟨a.val • r.val,by simpa only [clubFix] using OrderedAction.mono a.val r.over⟩

instance : Action (Club G q) (Above q) where
  smul := move
  ident r := ext (Action.ident (G:=G) r.val)
  compose a b r := ext (Action.compose a.val b.val r.val)

instance : OrderedAction (Club G q) (Above q) where
  mono a r s u := OrderedAction.mono a.val (show r.val ≤ s.val from u)

theorem act (a : Club G q) (r : Above q) : (a • r).val = a.val • r.val := rfl

def sitesAt (q : Tile P T I kind) : Sites (Above q) I where
  has r i := r.val.contains i
  mono := by
    rintro _ _ ⟨f,k⟩ i h
    exact k.mono h

theorem live (r : Above q) : ∃ i, (sitesAt q).has r i := by
  obtain ⟨i,h⟩ := (r.val.positions (.inl 1)).mp trivial
  exact ⟨i,_,h⟩

theorem rigid (a : Club G q) (r : Above q) (u : (sitesAt q).Fix r a) :
    a • r = r := ext (Tile.rigid a.val r.val u)

end Ground.Above


namespace Listing
variable {v : Vertex (Above q)} (A : Listing v)

/-- The placement at the n'th arrow, recovered with all its indices. -/
def atN (n : Nat) : Above q := Classical.choose (A.ok n)

theorem step (n : Nat) : v.has (A.atN n) := (Classical.choose_spec (A.ok n)).1
theorem map (n : Nat) : (A.atN n).val.Along v.root.val (A.atStep n) :=
  (Classical.choose_spec (A.ok n)).2

def path : Spine v where
  step n := v.restrict (A.step n)
  here n := v.contract _
  down i j u := (v.contract _).comparable (v.contract _)
    (((A.map i).factors (A.map j)).mp (A.up i j u))
  covers s h := by
    obtain ⟨i,r⟩ := A.contractions _ h
    exact ⟨i,r _ (A.map i)⟩

variable {a : Club G q} {d : Above q}

def lines (a : Club G q) (l : Nat) (f : P) :=
  (a • A.path.step l).On v ∧ (a.val • (A.atN l).val).Along v.root.val f

theorem start (w : v.Link (a • v)) : ∃ n f, A.lines a n f := by
  have z : v.Link (Inv.inv a • v) := by
    simpa only [cancelAct] using w.symm.move (Inv.inv a)
  obtain ⟨i,p⟩ := A.path.reaches z
  have k := (p i (Nat.le_refl _)).move a
  rw [undoAct] at k
  obtain ⟨f,h⟩ := (show a.val • (A.atN i).val ≤ v.root.val from k.below)
  exact ⟨i,f,k,h⟩

theorem later (w : v.Link (a • v)) {l : Nat} {f : P} (h : A.lines a l f) (N : Nat) :
    ∃ k u, l ≤ k ∧ fits (A.atStep l) u ∧ A.atStep k = A.atStep l * u ∧
      A.lines a k (f*u) ∧ A.atStep N ≤ f*u := by
  have z : v.Link (Inv.inv a • A.path.step N) := by
    have m := (A.path.here N).link.transitive w
    simpa only [cancelAct] using m.symm.move (Inv.inv a)
  obtain ⟨i,p⟩ := A.path.reaches z
  let k := max i l
  have lk : l ≤ k := Nat.le_max_right _ _
  have e := (p k (Nat.le_max_left _ _)).move a
  rw [undoAct] at e
  have d := (A.path.down _ _ lk).move a
  obtain ⟨u,t⟩ := (show (A.atN k).val ≤ (A.atN l).val from (A.path.down _ _ lk).below)
  have b := h.2.through (Tile.carryMove t a.val)
  exact ⟨k,u,lk,System.fitsIff.mpr ((A.map l).fromLevel.symm ▸ t.into),
    (A.map k).exclusive ((A.map l).through t),⟨d.follow h.1,b⟩,((A.map N).factors b).mpr e.below⟩

end Listing
end
end DiagramForcing
#print axioms DiagramForcing.Listing.later
