import FJ.SetTheory.PartitionPrinciple.Models.Full.Orbits
import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedStabilizers
import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.BinarySize

/-! Count orbits over a fixed placement. A full extension covers the entire
binary condition and the vertex root. Its embedding of the fixed placement
determines it up to the stabilizer. -/
namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable [ArraySize] {μ N : Type 1} [Index μ] [Columns μ]

open CountableGround.Closure
namespace Setup
variable {S : Setup μ N}
namespace Suborder

namespace Frame
variable {R : Frame S}

local notation "K" => ArraySize.K
variable {q t : R.D}

omit [ArraySize] [Columns μ] in
theorem siteCount [Capacity μ] (p : R.D) : Size μ (Subtype (R.ground.has p)) :=
  (Suborder.inside p.val).via (fun i => ⟨R.forget i.val,i.property⟩)
    (fun _ _ e => Subtype.ext (eqI (congrArg Subtype.val e)))

def localBits (t : R.D) (c : Bits R.I K) :=
  ∀ i k b, c.bit i k b → R.ground.has t i

theorem countLocal (t : R.D) : Size μ (Subtype (localBits t)) := by
  apply ((siteCount t).bits Columns.length).via (fun c => c.val.part (R.ground.has t))
  intro c d h
  have eq (i : R.I) (a : R.ground.has t i) (k : K) (b : Bool) :
      c.val.bit i k b = d.val.bit i k b :=
    congrArg (fun z : Bits (Subtype (R.ground.has t)) K => z.bit ⟨i,a⟩ k b) h
  apply Subtype.ext
  apply Bits.ext
  exact fun i k b => ⟨fun l => (eq i (c.property i k b l) k b).mp l,
    fun l => (eq i (d.property i k b l) k b).mpr l⟩

def aboveAt (q t : R.D) (v : Vertex (Above q)) := v.root.val ≤ t

omit [ArraySize] [Columns μ] in
theorem countAt [Capacity μ] (q t : R.D) : Size μ (Subtype (aboveAt q t)) := by
  apply ((below t.val).pair (fun r => Suborder.here q.val r.val)).via
    (fun v => ⟨⟨v.val.root.val.val,v.property⟩,extend v.val,rfl⟩)
  intro v w h
  exact Subtype.ext (extend_inj (congrArg
    (fun z : (Σ r : {r : S.conditions // r ≤ t.val}, At q.val r.val) => z.2.val) h))

omit [ArraySize] [Columns μ] in
theorem moveFull [Capacity μ] {r : R.D} {f : S.D.A.P}
    (x : Full t) (y : Full r) (b : q.val.Along t.val f) (e : q.val.Along r.val f) :
    ∃ g : H q, g.val • t = r := by
  obtain ⟨g,l⟩ := Tile.relabel S.room ((show t.val.level = 1 from x).trans
    (show r.val.level = 1 from y).symm)
  obtain ⟨h,a,v⟩ := R.req.2.1 _ t.ok _ r.ok ⟨g,l⟩
  let z : R.G := ⟨h,a⟩
  have m : R.sites.Fix q z := by
    apply fixedAt.mpr
    rintro i ⟨s,u⟩
    have j : Tile.puts (h • t.val) _ (h • i) := (Tile.moved h t.val _ i).mpr (b.carry u)
    rw [v] at j
    exact r.val.single j (e.carry u)
  exact ⟨⟨z,m⟩,eqD v⟩

def Shape (q : R.D) (f : S.D.A.P) :=
  ∃ t : R.D, Full t ∧ q.val.Along t.val f

def representative (q : R.D) (f : Subtype (Shape q)) :=
  Classical.choose f.property

theorem orbitBound (q : R.D) : Ground.OrbitBound (H q) μ (Above q) R.I := by
  let Allowed (w : Vertex (Above q) × Bits R.I K) :=
    ∃ f : Subtype (Shape q), aboveAt q (representative q f) w.1 ∧
      localBits (representative q f) w.2
  refine ⟨Allowed,?_,?_⟩
  · have size := (S.D.A.highBound.sub (Shape q)).pair
      (fun f => (countAt q (representative q f)).prod (countLocal (representative q f)))
    apply size.image (fun x => ⟨(x.2.1.val,x.2.2.val),x.1,x.2.1.property,x.2.2.property⟩)
    rintro ⟨⟨v,c⟩,f,a,b⟩
    exact ⟨⟨f,⟨v,a⟩,⟨c,b⟩⟩,rfl⟩
  intro v c
  letI := (Columns.length (μ:=μ)).fitsRows
  obtain ⟨t,h,full,d,_⟩ := R.wide v.root.val c none
  obtain ⟨f,e⟩ := (Order.trans v.root.over h : q ≤ t)
  let w : Subtype (Shape q) := ⟨f,t,full,e⟩
  have y : Full (representative q w) ∧ q.val.Along (representative q w).val f :=
    Classical.choose_spec w.property
  obtain ⟨g,b⟩ := moveFull full y.1 e y.2
  refine ⟨g,w,?_,?_⟩
  · change g.val • v.root.val ≤ representative q w
    rw [← b]
    exact OrderedAction.mono g.val h
  intro i j l u
  rw [← b]
  have z : c.bit (Inv.inv g • i) j l := u
  have r := (R.ground.moved g.val t _).mpr (d _ _ _ z)
  change R.ground.has (g.val • t) (g • (Inv.inv g • i)) at r
  rwa [undoAct] at r

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
