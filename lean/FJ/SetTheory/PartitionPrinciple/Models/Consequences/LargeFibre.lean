import FJ.SetTheory.PartitionPrinciple.Models.Consequences.Enclosure
import FJ.SetTheory.PartitionPrinciple.Cardinals.ParentImages

/-! Cutting a diagram back to all its parents while keeping the support
of the graph bounds the parents of the range. This gives the partial-map
and section claims in §4 and the large-fibre lemma of §15. -/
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

def Screens (p t r : R.D) : Prop :=
  p ≤ r ∧ r ≤ t ∧ (∀ i : R.I, i.1 = true → R.ground.has t i → R.ground.has r i) ∧
    ∀ i j, Edge t i j → R.ground.has r i → R.ground.has p j

theorem screen {t : R.D} (b : Full p) (u : p ≤ t) : ∃ r, Screens p t r := by
  obtain ⟨s,w⟩ := Tile.existsWindow (q:=p.val) (r:=t.val) b u
  exact ⟨⟨s,Frame.down t w.under⟩,w.over,w.under,fun _ e h => w.parents e h,
    fun _ _ a => (w.children a).mp⟩

def Framed (e : State R.D R.I) (x : R.Point) : Prop :=
  ∃ p, (Event.down e.d).seen p ∧ fixes p x ∧ Bounded.Ready (R:=R) p e ∧
    ∀ t, has e t → p ≤ t → ∃ r, has e r ∧ Screens p t r

theorem framed (R : Frame S) : Possible (fun e =>
    ∀ x, Used R.names e x → Framed e x) := by
  apply liftName
  intro x u
  have d : Event.dense (fun m : R.P => Full m.dia ∧ fixes m.dia x) := fullSupport u
  apply ((R.run.meet _ d).and
    (Possible.each fun m : R.P => Possible.given fun b : Full m.dia =>
      (Bounded.prepare (R:=R) m.dia).and (Possible.each fun t =>
        Possible.given fun l : m.dia ≤ t => Possible.choose (screen b l)))).map
  rintro e ⟨⟨m,t,k,b,g⟩,v⟩
  exact ⟨m.dia,k.2,g,v m t b⟩

theorem GoodOnto (h : Good R e) (f : Family R e) :
    Material.Onto (Material.el (h.sort true)) h.parent := by
  intro y u
  obtain ⟨j,t,a,rfl⟩ := (h.onSide f _ _).mp u
  obtain ⟨i,d,v|v⟩ := f.total j t
  · exact Bool.noConfusion (a.symm.trans v.types.1)
  exact ⟨_,(h.arc f _ _).mpr ⟨i,j,d,t,v,rfl,rfl⟩⟩

theorem parentRange {h : Good R e} {x : R.Point} {D : R.V e}
    [Material.Sets (R.V e)] [Base (R.V e)] (f : Family R e) (a : Framed e x)
    (s : Material.sub D (h.sort false))
    (covers : ∀ y, y ∈ D → ∃ z, z ∈ h.sort true ∧ Material.edge (h.read.see x) z y)
    (d : ∀ i, has e i → i.1 = true → ∀ r, has e r → fixes r x → R.ground.has r i →
      (Event.down e.d).seen r → Row.Enclosed h (h.read.see x) i r) :
    WO (image D (ev h.parent)) := by
  obtain ⟨p,v,g,b,k⟩ := a
  refine ⟨_,Bounded.wellordered h b v ?_⟩
  intro y z
  obtain ⟨child,m,rfl⟩ := (mem_image (fnEv h.parent)).mp z
  obtain ⟨i,j,u,c,⟨s',_,w,y'⟩,eq,lab⟩ :=
    (h.arc f _ _).mp (app (h.projection f) (s _ m))
  refine ⟨j,c,?_,lab⟩
  obtain ⟨z,m',edge⟩ := covers child m
  rw [eq] at edge
  obtain ⟨r,_,a,o,z',rfl⟩ := ((h.parents f v).names z).mp m'
  obtain ⟨r',w',y'₀⟩ := h.above v w
  obtain ⟨q,hq,rq,sq⟩ := h.common a w'
  obtain ⟨u',h',e,r',ad,sub⟩ := k _ hq.1 q.over
  have r : R.ground.has u' i := d _ o z'.2 u' h' (fun _ t => g _ (t.under e))
    (ad _ z'.2 (R.ground.mono rq z'.1)) (downInitial r' hq.2) i u edge
  exact sub _ _ (R.roster.later (Order.trans y'₀ sq) y') r

theorem parentControl (R : Frame S) [Regime R] : Possible (fun e => ∀ h : Good R e, Family R e →
    ∀ [Material.Sets (R.V e)] [Material.Pairing (R.V e)] [Base (R.V e)],
    ParentControl (h.sort false) (h.sort true) h.parent) := by
  apply ((R.framed.and (Row.enclosure R)).and
    (R.typesWithBounds.and R.cardinalBasis)).map
  rintro e ⟨⟨l,w⟩,s,k⟩ h f _ _ _ D sub F d m small
  have a := k h f
  obtain ⟨Y,_,q⟩ := Material.graph (h.sort true) (h.sort false)
    (p:=fun y z => z ∈ D ∧ F z = y)
    (isDefined₂ (p:=fun y z => z ∈ D ∧ F z = y)
      (fun u v => .and (v.mem (.const _)) ((d v).eq u)))
    (fun _ _ ⟨r,z⟩ => ⟨z ▸ m _ r,sub _ r⟩)
  obtain ⟨x,u,rfl⟩ := h.read.total Y
  have bounded (j : R.I) (v : has e j) (r : j.1 = true) :
      ∃ t, (Event.down e.d).seen t ∧ Row.Enclosed h (h.read.see x) j t := by
    have p := (h.onSide f true _).mpr ⟨j,v,r,rfl⟩
    have b : Material.sub (row D F (h.labAt j)) (h.sort false) :=
      fun _ z => sub _ ((mem_row d).mp z).1
    rcases s h f _ b with ⟨_,t,c,b⟩|g|g
    · exact ⟨t,c,fun i v' o => b i v' ((mem_row d).mpr ((q ..).mp o))⟩
    · exact (a.nw ((small _ p).down g.bwd)).elim
    exact (a.nwB ((small _ p).down g.bwd)).elim
  exact parentRange f (l _ u) sub (fun y b => ⟨_,m y b,(q ..).mpr ⟨b,rfl⟩⟩)
    (fun i v t r z k' h' u' => w _ u _ v r z k' h' u' h (bounded i v t))

theorem controlled (R : Frame S) [Regime R] : Possible (fun e => ∀ h : Good R e, Family R e →
    ∀ [Material.Sets (R.V e)] [Material.Pairing (R.V e)] [Base (R.V e)],
    Projects (h.sort false) (h.sort true) h.parent ∧
    ParentControl (h.sort false) (h.sort true) h.parent) :=
  (R.parentControl.and R.fibres).map fun _ ⟨c,t⟩ h f _ _ _ =>
    ⟨⟨h.projection f,GoodOnto h f,fun _ m => fibresOf (h.projection f) (t h f) m⟩,c h f⟩

theorem largeFibre (R : Frame S) [Regime R] : Possible (fun e => ∀ h : Good R e, Family R e →
    ∀ [Material.Sets (R.V e)] [Material.Pairing (R.V e)] [Base (R.V e)],
    LargeFibre (h.sort false) (h.sort true)) :=
  (R.parentControl.and R.cardinalBasis).map fun _ ⟨k,a⟩ h f _ _ _ =>
    (k h f).large (a h f) (h.projection f) (GoodOnto h f)

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
