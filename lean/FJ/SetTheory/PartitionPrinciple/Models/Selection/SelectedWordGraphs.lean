import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedQuotient

/-! A translate of a finite word has another ground code. The
graph uses the table at the code, so uniqueness of the code is
unnecessary. -/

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


variable {K : Type 1} [Group K] [Action K R.I] [Action K (Above q)]
variable {A : DiagramForcing.Basis K R.I ArraySize.K}
variable (Z : Ground.Fixing R.board q K)

theorem pointFixed (u : ProductName.Exhausts Z) (T : Lines q A.Below R.I) :
    (picture (fun b : A.Below => b.val) point (Ground.Fixing.translateLabels K T)).Supported q where
  first _ _ := pointOld _
  second _ _ := pointOld _
  shift g k := by
    obtain ⟨f,rfl⟩ := u g k
    rintro ⟨r,w,b,i⟩ z
    refine ⟨(f • r,f • w,f • b,f • i),(Ground.Fixing.labels_fixed T f b r w i).mpr z,
      (ProductName.position_move (B:=A) Z f b r).symm,?_,?_⟩
    · rw [Z.index]; exact moveBadge (D:=R.Pos) (I:=R.I) (Z.perm f) _
    rw [Z.index f i]; exact moveBadge (Z.perm f) i


def translatedWords (m : Tests R) (T : Lines q A.Below (Tab R)) :
    Lines q A.Below (WordIndex R) :=
  fun b r w i => Z.translateRows (words m).stock T b r (decode m w) i

theorem wordsFixed (u : ProductName.Exhausts Z) (h : pinned m) (T : Lines q A.Below (Tab R)) :
    (picture (fun b : A.Below => b.val) (wordName m) (translatedWords Z m T)).Supported q where
  first u _ := everyWord h u.2.1
  second _ _ := pointOld _
  shift g k := by
    obtain ⟨f,rfl⟩ := u g k
    rintro ⟨r,w,b,i⟩ z
    have o : (words m).stock.allows (decode m w) := ⟨w,rfl⟩
    obtain ⟨u,l⟩ := (words m).stable (Z.perm f) o
    have eq : decode m u = send (Z.perm f) (decode m w) := l
    refine ⟨(f • r,u,f • b,f • i),?_,
      (ProductName.position_move (B:=A) Z f b r).symm,?_,?_⟩
    · change Z.translateRows (words m).stock T
        (f • b) (f • r) (decode m u) (f • i)
      rw [eq]
      exact (Z.rows_fixed faithful _ T f b r (decode m w) i).mpr z
    · change move (Z.perm f) (Tab.name (decode m w)) ≈ₜ Tab.name (decode m u)
      rw [eq]
      exact Tab.shift (Z.perm f) _
    rw [Z.index f i]; exact moveBadge (Z.perm f) i

section Standard
variable {S : Setup μ N} {R : Frame S}
variable {e : State R.D R.I} {p q : R.D} {i j : R.I}
variable {m : Tests R} {c : Bin R.I}

namespace Pair
variable (s : Pair m p c)

include s in
theorem pin : pinned m := ⟨s.a.dia,s.base⟩

def clauses := s.firstRules.mainClauses s.left s.both.start

theorem lowOut :
    (picture s.inventory.bits (wordName m) s.inventory.main.lowOut).Supported s.q :=
  wordsFixed (R:=R) (q:=s.q) (A:=s.outer.basis (a:=s.a) rfl) (fixing s.q) (fun g k => ⟨⟨g,k⟩,rfl⟩) s.pin s.clauses.lowOut

theorem highOut :
    (picture s.inventory.bits (wordName m) s.inventory.main.highOut).Supported s.q :=
  wordsFixed (R:=R) (q:=s.q) (A:=s.outer.basis (a:=s.a) rfl) (fixing s.q) (fun g k => ⟨⟨g,k⟩,rfl⟩) s.pin s.clauses.highOut

theorem lowIn :
    (picture s.inventory.bits point s.inventory.main.lowIn).Supported s.q :=
  translatedPoint (A:=s.outer.basis (a:=s.a) rfl) s.clauses.lowIn

theorem other :
    (picture s.inventory.more point s.inventory.other).Supported s.t :=
  translatedPoint (A:=s.inner.basis (a:=s.secondMark) rfl)
    (s.secondRules.goIn s.right s.both.openAt)

end Pair
end Standard
end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Suborder.Frame
#print axioms Pair.lowOut
#print axioms Pair.other
