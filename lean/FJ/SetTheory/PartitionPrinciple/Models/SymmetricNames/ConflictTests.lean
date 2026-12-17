import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.ReadMembership
import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.NoMap

/-! From each supported table produce a single dense test, even
without an initial condition asserting that it describes a function.
Either there is a collision or an uncaptured output. -/

namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable {M N κ : Type 1} [Index M] [Capacity M]


open SymmetricTree Tree
namespace Setup
variable {S : Setup M N} {C : Type 1} [Action (permutations N) C]

namespace Decisions

variable {K L : Type 1} (R : S.Decisions κ K L)


variable (want : Marked S.ground κ → labels N → Prop)
  (allow : (L → labels N) → Prop)

def fulfills (p : Marked S.ground κ) :=
  ∀ t, p ≤ t → ∀ i, want t i →
    ∃ u k x, t ≤ u ∧ allow x ∧ (R k x i).holds u

def fails (t : Marked S.ground κ) :=
  (∃ k x i j, (R k x i).holds t ∧ (R k x j).holds t ∧ i ≠ j) ∨
    ∃ i, want t i ∧ ∀ u, t ≤ u → ∀ k x, allow x → ¬(R k x i).holds u

theorem dense (bad : ∀ a, R.functional a → ¬R.fulfills want allow a) (p : Marked S.ground κ) :
    DenseHere p (R.fails want allow) := by
  intro t _
  apply Classical.byContradiction
  intro no
  have a : R.functional t := by
    intro u e k x i j a b
    exact Classical.byContradiction
      (fun h => no ⟨u,e,.inl ⟨k,x,i,j,a,b,h⟩⟩)
  apply bad t a
  intro u v i e
  apply Classical.byContradiction
  intro h
  exact no ⟨u,v,.inr ⟨i,e,fun _ l _ _ g w => h ⟨_,_,_,l,g,w⟩⟩⟩

variable {d : Cone (Marked S.ground κ)}

def noCollision (R : S.Decisions κ K L) (d : Cone (Marked S.ground κ)) :=
  ∀ k x i j, Basis.reads d (R k x i) → Basis.reads d (R k x j) → i = j

def onto (R : S.Decisions κ K L) (want : Marked S.ground κ → labels N → Prop)
    (allow : (L → labels N) → Prop) (d : Cone (Marked S.ground κ)) :=
  ∀ t, d.seen t → ∀ i, want t i → ∃ k x, allow x ∧ Basis.reads d (R k x i)

theorem obstruction (h : ∃ t, d.seen t ∧ R.fails want allow t) :
    ¬(R.noCollision d ∧ R.onto want allow d) := by
  rintro ⟨f,r⟩
  obtain ⟨t,a,b|c⟩ := h
  · obtain ⟨k,x,i,j,u,v,w⟩ := b
    exact w (f k x i j ⟨t,a,u⟩ ⟨t,a,v⟩)
  obtain ⟨i,h,k⟩ := c
  obtain ⟨z,y,w,r,m,v⟩ := r t a i h
  obtain ⟨u,_,l,o⟩ := d.common _ _ a m
  exact k _ l z y w ((R z y i).stronger o v)

def gapTest :=
  R.fails (fun _ i => i.1 = false) (fun x => ∀ l, (x l).1 = true)

theorem gap_dense (supp : R.supported) (size : Size M L) (p : Marked S.ground κ) :
    DenseHere p R.gapTest :=
  R.dense _ _ (fun a h => R.cannotCover a supp h size) p

variable (P : S.Decisions κ K PEmpty.{2})

def parentTest := P.fails (fun _ i => i.1 = true) (fun _ => True)

theorem parent_dense (supp : P.supported) (p : Marked S.ground κ) :
    DenseHere p P.parentTest := by
  refine P.dense _ _ ?_ p
  intro a h z
  apply P.cannotList a supp h
  intro t l i k
  obtain ⟨r,v,x,y,_,u⟩ := z t l i k
  exact ⟨r,v,x,y,u⟩

def fibreTest (j : labels N) := P.fails (fun t i => t.dia.Edge i j) (fun _ => True)

theorem fibre_dense (supp : P.supported) (j : labels N) (k : j.1 = true)
    (p : Marked S.ground κ) : DenseHere p (P.fibreTest j) := by
  refine P.dense _ _ ?_ p
  intro a h z
  apply P.cannotListFibre a supp h j k
  intro t l i e
  obtain ⟨r,v,x,y,_,u⟩ := z t l i e
  exact ⟨r,v,x,y,u⟩

end Decisions
end Setup
end
end DiagramStage.Construction

open DiagramStage.Construction.Setup.Decisions
#print axioms gap_dense
#print axioms obstruction
