import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedOrder

/-! Passing the two and three tile amalgamations to the suborder.
All overlap checks are on the selected indices. -/

namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable {M N κ : Type 1} [Index M]

open CountableGround.Closure
namespace Setup
variable {spec : Stage M → Prop} {S : Setup M N spec}
namespace Suborder

namespace Frame
variable {R : Frame S}


def sites (R : Frame S) : Sites R.D R.I where
  has d i := d.val.contains (R.forget i)
  mono := by
    rintro s t ⟨f,h⟩ i v
    exact h.mono v

variable {p r t x y : R.D} {i : R.I} {g h : R.G}

theorem separate : R.sites.Separated p r t ↔
    ∀ j, r.val.contains j → t.val.contains j → p.val.contains j :=
  ⟨fun a j u v => a (R.lift j (inside r u)) u v,fun a _ => a _⟩

theorem fixedAt : R.sites.Fix p g ↔
    ∀ j, p.val.contains j → g.val • j = j := by
  constructor
  · intro u j v
    exact congrArg R.forget (u (R.lift j (inside p v)) v)
  exact fun u i k => eqI (u _ k)

theorem allThree (a : ∃ w, x.val ≤ w ∧ y.val ≤ w ∧ t.val ≤ w) :
    ∃ w, x ≤ w ∧ y ≤ w ∧ t ≤ w := by
  obtain ⟨w,v,l⟩ := R.req.1 _ x.ok _ y.ok _ t.ok a
  exact ⟨⟨_,v⟩,l⟩

theorem spare (R : Frame S) [Capacity M] : R.sites.Spare R.G := by
  intro t x y s r b
  have k : ∀ i, s.val.contains i ∨ r.val.contains i → t.val.contains i := by
    intro i m
    have u := m.elim (inside s) (inside r)
    exact b (R.lift i u) m
  obtain ⟨g,a,p,l⟩ := R.req.2.2.1 t.val t.ok x.val x.ok y.val y.ok s.val s.ok r.val r.ok k
  exact ⟨⟨g,a⟩,fun i o => eqI (p _ o),fun i => l _⟩

variable [Capacity M]

theorem patch (R : Frame S) : R.sites.Patch R.G := by
  intro x y z a b u v k t
  obtain ⟨g,l⟩ := (Tile.indexSupply S.room).patch (fixedAt.mp u) (fixedAt.mp v) (separate.mp k) (separate.mp t)
  obtain ⟨h,w,e,f⟩ := R.req.2.2.2.1 _ y.ok _ z.ok _ a.ok _ b.ok ⟨g,l⟩
  exact ⟨⟨h,w⟩,fun i q => eqI (e _ q),fun i q => eqI (f _ q)⟩

end Frame
end Suborder

variable {U : Setup M N} [Capacity M]
namespace Suborder
namespace Frame

def ground (R : Frame U) : Ground R.D R.I R.G where
  toSites := R.sites
  moved g d i := U.ground.moved g.val d.val _
  rigidity g d m := eqD (U.ground.rigidity g.val d.val (fixedAt.mp m))
  spare := R.spare
  patch := R.patch
  amalgamate := by
    intro p x y a b k
    obtain ⟨w,i,j⟩ := U.ground.amalgamate (p:=p.val) (x:=x.val) (y:=y.val) a b (separate.mp k)
    obtain ⟨v,f,g,_⟩ := allThree (x:=x) (y:=y) (t:=y) ⟨w,i,j,j⟩
    exact ⟨v,f,g⟩
  triple := by
    intro x y z p s t a b c e f g h i j
    exact allThree (U.ground.triple (p:=p.val) (s:=s.val) (t:=t.val)
      a b (separate.mp c) e f (separate.mp g) h i (separate.mp j))
end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
#print axioms DiagramStage.Construction.Setup.Suborder.Frame.ground
