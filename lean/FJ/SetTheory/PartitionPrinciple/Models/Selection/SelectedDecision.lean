import FJ.SetTheory.PartitionPrinciple.Models.Selection.GeneratedTables

/-! The two binary decisions in the restricted product and the
stabilizer data for the auxiliary fibre. -/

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

open Ground.Arrays
variable {i j : R.I} {a : Marked R.ground κ}

variable {k : Size M κ} {t : R.D}

theorem far_move (g : R.G) (u : R.ground.Fix p g) (t : R.D) (i : R.I) :
    far p t i → far p (g • t) (g • i) :=
  Final.far_move (room:=S.fill) (two:=S.D.two) (three:=S.D.three) (supply:=S.room)
    g.val (fixedAt.mp u) t.val (R.forget i)

theorem near_move (g : R.G) (u : R.ground.Fix p g) (t : R.D) (i : R.I) :
    near p t i → near p (g • t) (g • i) :=
  Final.near_move (room:=S.fill) (two:=S.D.two) (three:=S.D.three) (supply:=S.room)
    g.val (fixedAt.mp u) t.val (R.forget i)

theorem decision (b : Full a.dia) (f : Full q) (u : Along a.dia q) (l : Size M κ)
    {X : Table R.ground κ} (h : Supports a.dia X) :
    ∃ w : Marked R.ground κ, a ≤ w ∧ w.dia = a.dia ∧ (data b f u l).choice w.bits X := by
  letI := l.fitsRows
  obtain ⟨v,k,r,z|d⟩ := decideAt R.wide (a:=a) rfl h far_move
  · obtain ⟨w,m,e,y⟩ := decideAt R.wide r h near_move
    have b := z.up (e:=w.bits) (fun _ _ _ s => m.data s)
    exact ⟨w,Order.trans k m,e,y.elim (fun x => .inl ⟨b,x⟩) (fun x => .inr (.inl ⟨b,x⟩))⟩
  exact ⟨v,k,r,.inr (.inr d)⟩

def constantFibre (κ : Type 1) (j : R.I) : Membership R.ground κ :=
  ⟨fibre κ j,fun _ => fibre κ j⟩

theorem constantOK (u : R.ground.has p j) (h : p ≤ q) :
    ∀ g, R.ground.Fix q g → (constantFibre κ j).agrees g := by
  intro g k
  have e := fixedFibre (κ:=κ) u g (k.under h)
  have w (i) (m : Marked R.ground κ) :
      (fibre κ j (g • i)).holds (g • m) ↔ (fibre κ j i).holds m := by
    have y := sent g (fibre κ j) m i
    rw [e] at y
    exact y
  exact ⟨w,fun _ => w⟩

def column (κ : Type 1) (u : R.ground.has p j) (h : p ≤ q) :=
  rows (R:=R) (constantFibre κ j) q (constantOK u h)

theorem outside (a : Full p) (b : Full q) (u : Along p q) (l : Size M κ)
    (n : q ≤ t) (e : Edge t i j) (d : ¬R.ground.has q j) :
    inOuter (data a b u l) ⟨t,n⟩ i := by
  exact ⟨Tile.Edge.source e,fun m => d (((Tile.cut_ok b (up (q:=q) ⟨t,n⟩)).children e).mp m)⟩

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
