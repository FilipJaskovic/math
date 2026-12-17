import FJ.SetTheory.PartitionPrinciple.OneSort.Base
import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedWidth

/-! Keep the full diagrams of the selected order. Every contraction in this
suborder has equal endpoints. Both colours are ordinary labels. -/
namespace DiagramStage
open LiftedProbe HorizontalProbe HorizontalWords
open Order (trans)
open DiagramStage.System (endpt root fits source)
noncomputable section
namespace Construction.Plain
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
open Setup.Suborder.Frame
variable {M N κ : Type 1} [Index M] {S : Setup M N OneSort} {R : Setup.Suborder.Frame S}


structure D (R : Setup.Suborder.Frame S) where
  saved : R.D
  full : saved.val.Full

abbrev D.tile (d : D R) := d.saved.val

theorem D.ext {s t : D R} (e : s.saved = t.saved) : s = t := by
  cases s; cases t; simp_all only

instance : Order (D R) where
  le s t := s.saved ≤ t.saved
  rfl := Order.rfl
  trans := Order.trans
  antisymm := fun h k => D.ext (Order.antisymm h k)

instance : Action R.G (D R) where
  smul g s := ⟨g • s.saved,s.full⟩
  ident t := D.ext (Action.ident (G:=R.G) t.saved)
  compose g h t := D.ext (Action.compose g h t.saved)

instance : OrderedAction R.G (D R) where
  mono g r t h := show g • r.saved ≤ g • t.saved from OrderedAction.mono g h

def sites (R : Setup.Suborder.Frame S) : Sites (D R) R.I where
  has d := R.sites.has d.saved
  mono h := R.sites.mono h

theorem joint (t r : D R) : ∃ u, t ≤ u ∧ ∀ i, (sites R).has r i → (sites R).has u i := by
  obtain ⟨w,h,b,k⟩ := Setup.Suborder.Frame.joint t.saved r.saved
  exact ⟨⟨w,b⟩,h,k⟩

theorem initial (R : Setup.Suborder.Frame S) : Nonempty (D R) := by
  obtain ⟨t⟩ := R.initial
  obtain ⟨w,_,b,_⟩ := Setup.Suborder.Frame.joint t t
  exact ⟨⟨w,b⟩⟩

theorem contain {x y z : D R} (a : ∃ w, x.tile ≤ w ∧ y.tile ≤ w ∧ z.tile ≤ w) :
    ∃ w, x ≤ w ∧ y ≤ w ∧ z ≤ w := by
  obtain ⟨w,u,v,f⟩ := allThree (x:=x.saved) (y:=y.saved) (t:=z.saved) a
  obtain ⟨t,h,b,_⟩ := Setup.Suborder.Frame.joint w w
  exact ⟨⟨t,b⟩,Order.trans (a:=x.saved) (c:=t) u h,Order.trans (a:=y.saved) (c:=t) v h,
    Order.trans (a:=z.saved) (c:=t) f h⟩

theorem meetAt {t x y : D R} (a : t ≤ x) (b : t ≤ y) (c : (sites R).Separated t x y) :
    Touch x.tile y.tile :=
  ⟨t.tile,t.full,a,b,(separate (p:=t.saved) (r:=x.saved) (t:=y.saved)).mp c⟩

variable [Capacity M]

def ground (R : Setup.Suborder.Frame S) : Ground (D R) R.I R.G where
  toSites := sites R
  moved g d i := Tile.moves g.val d.tile _
  rigidity g d h := D.ext (eqD (Tile.rigid g.val d.tile
    ((fixedAt (p:=d.saved) (g:=g)).mp h)))
  spare t x y s r b := R.spare t.saved x.saved y.saved s.saved r.saved b
  patch := fun {x y z a b} => R.patch (p:=x.saved) (s:=y.saved) (r:=z.saved) (a:=a) (b:=b)
  amalgamate := by
    intro t x y a b c
    obtain ⟨w,i,j⟩ := binary S.fill S.D.checks.pair x.full y.full (meetAt a b c)
    obtain ⟨u,h,k,_⟩ := contain (x:=x) (y:=y) (z:=y) ⟨w,i,j,j⟩
    exact ⟨u,h,k⟩
  triple := by
    intro x y z p s t a b c e f g h i j
    exact contain (ternary S.fill S.D.checks.triple x.full y.full z.full
      (meetAt a b c) (meetAt e f g) (meetAt h i j))

def all (_ : D R) := True

theorem wide [FitsRows M κ] (R : Setup.Suborder.Frame S) : (ground R).Wide κ all := by
  intro d c z
  obtain ⟨r,h,k,a,b⟩ := R.wideAt d.saved c z
  exact ⟨⟨r,k⟩,h,trivial,a,b⟩

end Construction.Plain
end
end DiagramStage
