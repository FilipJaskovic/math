import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedDecision

/-! Prepare a pair of old names, starting anywhere in the two
orders. The rows can come from any supported relation. The list
of tables used by the two comparisons has size at most M. -/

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

structure Pair (m : Membership R.ground κ) (p : R.D) (c : Bits R.I κ) where
  size : Size M κ
  a : Marked R.ground κ
  oldD : p ≤ a.dia
  oldK : c.Extends a.bits
  base : ∀ g, R.ground.Fix a.dia g → m.agrees g
  q : R.D
  r : R.D
  t : R.D
  first : Full a.dia
  second : Full q
  third : Full r
  fourth : Full t
  aq : Along a.dia q
  qr : q ≤ r
  rt : Along r t
  j : R.I
  held : R.ground.has r j
  parent : j.1 = true
  added : ¬R.ground.has q j
  children : only (R:=R) m
  split : (data first second aq size).choice a.bits m.X

namespace Pair
variable {m : Membership R.ground κ} {c : Bits R.I κ} (s : Pair m p c)

theorem existsAt (k : Size M κ) (x : pinned (R:=R) m) (y : only (R:=R) m)
    (p : R.D) (c : Bits R.I κ) : Nonempty (Pair m p c) := by
  obtain ⟨z,g⟩ := x
  letI := k.fitsRows
  obtain ⟨a,r,ac,f,l,_⟩ := start p z c none
  have e : ∀ g, R.ground.Fix a.dia g → m.agrees g :=
    fun w h => g w (fun i u => h i (l _ u))
  obtain ⟨q,v,b⟩ := next f
  obtain ⟨w,t,d,u⟩ := decision f b v k (rows (R:=R) m a.dia e).fixed
  obtain ⟨h,j,n,i,i₁,i₂,i₃⟩ := freshParent b
  obtain ⟨o,m',m₀⟩ := next n
  have kc : c.Extends w.bits := by
    rw [← ac]
    exact fun _ _ _ r => t.data r
  have d' : p ≤ w.dia := Order.trans r t.dia
  have e' : ∀ g, R.ground.Fix w.dia g → m.agrees g := fun x h => e _ (d ▸ h)
  have b' : Full w.dia := d.symm ▸ f
  have v' : Along w.dia q := d.symm ▸ v
  refine ⟨⟨k,w,d',kc,e',q,h,o,b',b,n,m₀,v',j,m',i,i₂,i₁,i₃,y,?_⟩⟩
  have same : (data b' b v' k).near = (data f b v k).near := by
    change near w.dia = near a.dia
    rw [d]
  have same' : (data b' b v' k).far = (data f b v k).far := by
    change far w.dia = far a.dia
    rw [d]
  unfold Data.choice
  rw [same,same',d]
  exact u

theorem le₁ : s.a.dia ≤ s.q := Tile.Along.below s.aq
theorem le₂ : s.r ≤ s.t := Tile.Along.below s.rt
theorem over : s.q ≤ s.t := Order.trans s.qr s.le₂

def outer : payload s.a.dia s.q κ := data s.first s.second s.aq s.size
def inner : payload s.r s.t κ := data s.third s.fourth s.rt s.size

def left : Rows R.ground κ s.q := rows (R:=R) m _ (fun _ h => s.base _ (h.under s.le₁))
def right : Rows R.ground κ s.t := column κ s.held s.le₂

def secondMark := enlarge s.a s.r (Order.trans s.le₁ s.qr)

theorem both : Alongside s.outer s.left s.a s.inner s.right s.secondMark (region s.t s.j) where
  start := rfl
  openAt := rfl
  keep := rfl
  shift := s.over
  stable := (words (R:=R) m).stable
  fixed := (rows (R:=R) m _ s.base).fixed
  children i t h e := Bool.noConfusion ((s.children i t h).symm.trans e)
  split := s.split
  fixed' := fixedFibre s.held
  none := avoids s.held _
  yes := letI := s.size.fitsRows; available (a:=s.secondMark) s.held s.parent
  exact := (Frame.exact s.t s.j).1
  decided := (Frame.exact s.t s.j).2
  link := {
    before := fun _ _ h => h
    after := fun _ _ _ x h => ⟨h,x.2⟩
    apart := fun _ r i h o => o.2 (s.outer.parents.retained r i o.1 h.2)
    additional := fun r _ h => outside s.first s.second s.aq s.size
      (Order.trans s.over r.over) h s.added }
  faithful := faithful

def names : Alongside.Keys s.left (R.Code κ) :=
  keys (R:=R) m _ (fun _ h => s.base _ (h.under s.le₁))
end Pair
end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
#print axioms DiagramStage.Construction.Setup.Suborder.Frame.Pair.existsAt
#print axioms DiagramStage.Construction.Setup.Suborder.Frame.Pair.both
