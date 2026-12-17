import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedPresentation

/-! Starting from the domain and the actual rows, close under exactly
the two operations used for transport and descent. A word describes
each resulting table. -/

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
variable [Presentation S] {R : Frame S}

variable {q : R.Pos} {r s : Above q} {v w : Vertex (Above q)}

open Ground
variable [Capacity M] {p : R.Pos}

open Ground.Arrays
variable {i j : R.I} {a : Marked R.board κ}

def pinned (m : Membership R.board κ) :=
  ∃ p, ∀ g, R.board.Fix p g → m.agrees g

def only (m : Membership R.board κ) :=
  ∀ i t, (m.X i).holds t → i.1 = false

variable (m : Membership R.board κ)

abbrev Op (R : Frame S) (κ : Type 1) [Capacity M] :=
  R.G ⊕ (Marked R.board κ × Marked R.board κ)
abbrev Code (R : Frame S) (κ : Type 1) :=
  Option R.I × List (R.Op κ)

def applyOp (x : Table R.board κ) : Op R κ → Table R.board κ
  | .inl g => send g x
  | .inr v => (Marked.space R.board κ).mix v.1 v.2 x

def decode (w : R.Code κ) : Table R.board κ :=
  w.2.foldl applyOp (w.1.elim m.X m.E)

def words : ListOfTables R.board κ (R.Code κ) where
  atCode := decode m
  permutes := by
    intro g t
    refine ⟨(t.1,t.2 ++ [.inl g]),?_⟩
    rw [show decode m (t.1,t.2 ++ [.inl g]) = send g (decode m t) by
      simp only [decode,List.foldl_append,List.foldl_cons,List.foldl_nil,applyOp]]
    exact fun _ _ => Iff.rfl
  combines := by
    intro t p s
    refine ⟨(t.1,t.2 ++ [.inr (p,s)]),?_⟩
    rw [show decode m (t.1,t.2 ++ [.inr (p,s)]) =
        (Marked.space R.board κ).mix p s (decode m t) by
      simp only [decode,List.foldl_append,List.foldl_cons,List.foldl_nil,applyOp]]
    exact fun _ _ => Iff.rfl

theorem sizeCodes (R : Frame S) [SmallFrame R] (u : Size M κ) : Size M (R.Code κ) :=
  R.sizeI.option.prod (R.sizeG.sum ((R.marksSize u).prod (R.marksSize u))).list

theorem sizeStock [SmallFrame R] (u : Size M κ) : Size M (Subtype (words m).stock.allows) :=
  (sizeCodes R u).image (fun k => ⟨_,k,rfl⟩) (by rintro ⟨_,k,rfl⟩; exact ⟨k,rfl⟩)

def rows (q : R.Pos) (base : ∀ g, R.board.Fix q g → m.agrees g) : Rows R.board κ q :=
  m.rows (words m) base (fun x => ⟨(some x,[]),rfl⟩)

def keys (q : R.Pos) (base : ∀ g, R.board.Fix q g → m.agrees g) :
    Alongside.Keys (rows m q base) (R.Code κ) where
  list := words m
  domain := (none,[])
  row i := (some i,[])
  agrees := rfl
  same := rfl
  rows _ := rfl

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction

#print axioms DiagramStage.Construction.Setup.Suborder.Frame.words
