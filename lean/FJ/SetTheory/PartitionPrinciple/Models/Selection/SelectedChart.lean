import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedPaths

/-! Positions and full chart alignments are inherited from the
large order. In particular full diagrams in the small order are
still a single orbit. -/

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
variable {S : Setup M N}
namespace Suborder

namespace Frame
variable {R : Frame S}

variable {q : R.D} {r s : Above q} {v w : Vertex (Above q)}

open Ground
variable [Capacity M] {p : R.D}

theorem intersections (q : R.D) : R.ground.Intersections q := by
  intro r s t u w
  obtain ⟨p,a,b,g⟩ := (S.positions q.val).cap (up r) (up s) (up t) u w
  exact ⟨back p a,a,b,separate.mpr g⟩

def positions (q : R.D) : Positions R.ground q (H q) M where
  fix := fixing _
  cap := intersections _
  pos r i a := (S.positions q.val).pos (up r) (R.forget i) a
  inj r _ _ h k e := eqI ((S.positions q.val).inj (up r) _ _ h k e)
  move g r i h k := (S.positions q.val).move (big g) (up r) (R.forget i) h k

abbrev largeChart (S : Setup M N) : Chart S.ground Tile.Full S.slots S.D.A.P :=
  Tile.chart S.fill S.D.two S.D.three S.room

def chart (R : Frame S) : Chart R.ground Full S.slots S.D.A.P where
  slot t h v := R.lift ((largeChart S).slot t.val h v) (inside t ((largeChart S).inside _ h v))
  inj t h := fun _ _ e => (largeChart S).inj t.val h (congrArg R.forget e)
  inside t h v := (largeChart S).inside t.val h v
  fills t h i u := by
    obtain ⟨v,e⟩ := (largeChart S).fills t.val h _ u
    exact ⟨v,eqI e⟩
  aligned r s h k := by
    obtain ⟨g,l⟩ := (largeChart S).aligned r.val s.val h k
    have d := (largeChart S).unique _ _ h k g l
    obtain ⟨f,_,m⟩ := replace r g (d.symm ▸ s.ok)
    exact ⟨f,fun v => eqI ((m _ ((largeChart S).inside _ h v)).trans (l v))⟩
  unique d e h k g u := eqD ((largeChart S).unique d.val e.val h k g.val
    (fun v => congrArg R.forget (u v)))
  tag r d x h := (largeChart S).tag r.val d.val x h
  common r d e a b k h c v x :=
    eqI ((largeChart S).common r.val d.val e.val a b k h c v x)

theorem natural (R : Frame S) : R.chart.Natural := by
  have u : (largeChart S).Natural := Tile.chartNatural
  exact ⟨fun g _ h => u.all g.val h,
    fun g d h k v => eqI (u.slots g.val (d:=d.val) h k v),
    fun g d t l h k => u.tags g.val (d:=d.val) (t:=t.val) l h k⟩
end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
#print axioms DiagramStage.Construction.Setup.Suborder.Frame.natural
