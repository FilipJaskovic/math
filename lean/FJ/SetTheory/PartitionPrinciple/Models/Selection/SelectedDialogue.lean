import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedListening

/-! Select a language solely from the binary outcome. The tests
on diagrams can consequently depend on that language. -/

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
variable {spec : Stage μ → Prop} {S : Setup μ N spec}
namespace Suborder

namespace Frame
variable [Presentation S] {R : Frame S}


open CountableGround Event SymmetricTree Tree Name Event.Stage
open ProductName SymmetricTree.Stock
variable {e : State R.Pos R.I} {p q : R.Pos} {i j : R.I}

variable {m : Tests R} {z : Tab R} {x y : R.Point} {w : WordIndex R}

variable {L : Speech q} {r t : Above q} {a : R.P} {c : Bin R.I}


structure Meaning (m : Tests R) (L : Speech q) (e : State R.Pos R.I) : Prop where
  present : (Event.down e.d).seen q
  heard : Speech.Listened L e
  row : ∀ i, L.row i = (some i,[])
  up : ∀ {a : R.P} {r : Above q} {w i}, a.dia ≤ r.val → a.Live e.F →
    (decode m w i).holds a → L.read r w i
  down : ∀ {r w i}, L.read r w i →
    ∃ a : R.P, a.dia = r.val ∧ a.Live e.F ∧ (decode m w i).holds a
  domain : ∀ {r i}, L.domain r i → L.read r (none,[]) i
  use : ∀ {r i}, R.board.has r.val i → L.read r (none,[]) i → L.domain r i

section Standard
variable {S : Setup μ N} {R : Frame S}
variable {e : State R.D R.I} {p q : R.D} {i j : R.I}
variable {m : Tests R} {c : Bin R.I}

namespace Pair
variable (s : Pair m p c)

def endMark : R.P := enlarge s.a s.t (Order.trans s.le₁ s.over)

theorem voice {L : Speech (R:=R) s.q} {B : Ledger L R.P} (v : s.inventory.Passed e.F L B)
    (l : Speech.Listened L e) (u : (R.run.filter e).seen s.endMark) :
    Meaning m L e where
  present := by
    obtain ⟨r,d,k⟩ := u.2
    exact ⟨r,d,Order.trans s.over k⟩
  heard := l
  row i := congrFun v.rows i
  up := by
    intro a r w i b k g
    exact v.literal.lift a w i ((v.binary a).mpr k) ((v.table w i a).mpr g) r b
  down := by
    intro r w i g
    obtain ⟨a,x,y,z⟩ := (B.spelling r w i).mp g
    exact ⟨a,(v.literal.identifies a r).mp x,(v.binary a).mp y,(v.table w i a).mp z⟩
  domain := by
    intro r i g
    have w := ((B.listed r i).mp g).2
    rw [v.x] at w
    exact w
  use := by
    intro r i a g
    apply (B.listed _ _).mpr
    rw [v.x]
    exact ⟨v.record.compatible _ _ a,g⟩

theorem dialogue [Narrow μ] [SmallFrame R] :
    Possible (fun e => (R.run.filter e).seen s.endMark →
      ∃ L : Speech (R:=R) s.q, ∃ B : Ledger L R.P, s.inventory.Passed e.F L B ∧ Meaning m L e) := by
  letI := Narrow.closed (μ:=μ)
  let ok (F : Sheet R.I) (L : Speech (R:=R) s.q) := ∃ B, s.inventory.Passed F L B
  let chosen (F : Sheet R.I) : Speech (R:=R) s.q := by
    classical
    exact if t : ∃ L, ok F L then Classical.choose t else Speech.empty (R:=R) _
  have g := Certified.met (Narrow.small.under (s.bound binaryCuts)) (fun _ u d =>
    s.dense u d d (Bits.Extends.self _))
  apply (g.realize.and (Speech.listen chosen)).map
  rintro e ⟨k,l⟩ d
  have t : ∃ L, ok e.F L := (s.pass d.1 k Capacity.large).2
  have a : ok e.F (chosen e.F) := by
    unfold chosen
    rw [dif_pos t]
    exact Classical.choose_spec t
  obtain ⟨B,u⟩ := a
  exact ⟨_,B,u,s.voice u l d⟩

end Pair
end Standard
end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Suborder.Frame
#print axioms Pair.dialogue
