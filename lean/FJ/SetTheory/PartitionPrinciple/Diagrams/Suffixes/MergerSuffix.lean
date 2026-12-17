import FJ.SetTheory.PartitionPrinciple.Diagrams.Suffixes.Suffixes

/-! Preservation of right cancellation into the selected submonoid
by a finite merger. -/
namespace HorizontalSuffix
open LiftedProbe HorizontalProbe HorizontalWords
open Order (trans)
open Monoid (assoc oneMul mulOne cancel leIff)
noncomputable section

variable {T U V : Type 1} [Monoid T] [Monoid U] [Monoid V]

namespace Merger
open MergerWords Word
variable {I : Type 1} [Joins T] {L : Prescription I T}
  {C D : Part T} {x y : T} {z : L.Space}

def embed (L : Prescription I T) : Inclusion T (Word T L.Space) where
  emb := {
    run := old
    cmp := oldLE
    refine := by
      intro x y w h k
      obtain ⟨_,l,r,u,m⟩ := commonLevel h k rfl
      obtain ⟨_,rfl⟩ := rankZero m
      exact ⟨_,oldLE.mp l,oldLE.mp r,u⟩ }
  unit := rfl
  product _ _ := rfl

def generator (L : Prescription I T) (x : Word T L.Space) := ∃ i, x = L.first i

abbrev added (L : Prescription I T) (C : Part T) := C.add old (generator L)

/-- The two starts of each actual parent overlap are selected. -/
def Parameters (L : Prescription I T) (C : Part T) :=
  ∀ i j x y, L.atPoint i x = L.atPoint j y →
    ∃ a b v, C.mem a ∧ C.mem b ∧ x = a*v ∧ y = b*v

def allowed (C : Part T) (z : L.Space) := ∃ i x, C.mem x ∧ L.atPoint i x = z

def clean (L : Prescription I T) (C : Part T) : Word T L.Space → Prop
  | old x => C.mem x
  | step v z => clean L C v ∧ allowed (L := L) C z

omit [Joins T] in
theorem other (k : Closed C C) (p : Parameters L C) {i : I}
    (h : allowed (L := L) C (L.atPoint i x)) : C.mem x := by
  obtain ⟨j,y,b,f⟩ := h
  obtain ⟨_,_,v,t,r,rfl,rfl⟩ := p _ _ _ _ f
  exact C.mul r (k t b)

theorem appendOld {u : Word T L.Space} (a : clean L C u) (h : C.mem x) :
    clean L C (u*old x) := by
  cases u with
  | old y => exact C.mul a h
  | step u z =>
    obtain ⟨v,i,y,t,rfl⟩ := a
    exact ⟨v,i,y*x,C.mul t h,rfl⟩

theorem product {u v : Word T L.Space} (h : clean L C u) (k : clean L C v) :
    clean L C (u*v) := by
  induction v with
  | old x => exact appendOld h k
  | step v z ih => exact ⟨ih k.1,k.2⟩

theorem iffClean {u : Word T L.Space} : (added L C).mem u ↔ clean L C u := by
  constructor
  · intro h
    unfold added Part.add Part.span at h
    change Part.Words _ u at h
    induction h with
    | one => exact C.unit
    | letter h =>
      rcases h with ⟨x,h,rfl⟩|⟨i,rfl⟩
      · exact h
      exact ⟨C.unit,i,1,C.unit,rfl⟩
    | product _ _ h k => exact product h k
  induction u with
  | old x => exact fun h => Part.old (e := old) (C := C) h
  | step v z ih =>
    rintro ⟨h,i,x,k,rfl⟩
    have a : (added L C).mem (L.first i) := Part.new (s := generator L) ⟨i,rfl⟩
    have t := (added L C).mul (ih h) ((added L C).mul a (Part.old (e := old) (C := C) k))
    rw [L.placed,stepAct,show (old 1 : Word T L.Space) = 1 from rfl,mulOne] at t
    exact t


theorem all (x : Word T L.Space) : (added L (Part.total T)).mem x := by
  rw [iffClean]
  induction x with
  | old => trivial
  | step v z ih =>
    obtain ⟨i,x,e⟩ := L.layer.cover z
    exact ⟨ih,i,x,trivial,e⟩

theorem oldLeft (k : Pair C D) (d : D.mem x) {u : Word T L.Space}
    (t : clean L C (old x*u)) : clean L C u := by
  induction u with
  | old y => exact k.right d t
  | step v z ih => exact ⟨ih t.1,t.2⟩

theorem generatorLeft (k : Pair C D) (p : Parameters L C) {u : Word T L.Space} {i : I}
    (t : clean L C (L.first i * u)) : clean L C u := by
  induction u with
  | old y =>
    rw [L.placed] at t
    exact other (Part.relative k) p t.2
  | step v z ih => exact ⟨ih t.1,t.2⟩

theorem selected (k : Pair C D) (p : Parameters L C) :
    Pair (added L C) (added L D) := by
  refine ⟨Part.monotone k _ _,Part.left ?_⟩
  rintro _ _ (⟨x,h,rfl⟩|⟨i,rfl⟩) t
  · exact iffClean.mpr (oldLeft k h (iffClean.mp t))
  exact iffClean.mpr (generatorLeft k p (iffClean.mp t))

/-- At the distinguished omitted step, no new word can occur in
a factorization of an old element. -/
theorem atBirth (L : Prescription I T) :
    Pair ((embed L).send (Part.total T)) (Part.total _) := by
  refine ⟨fun _ => trivial,?_⟩
  rintro x y _ ⟨t,_,h⟩
  have q := congrArg rank h
  rw [rankProduct] at q
  change x.rank+y.rank = 0 at q
  obtain ⟨z,rfl⟩ := rankZero (u := y) (by omega)
  exact ⟨z,trivial,rfl⟩

end Merger
end
end HorizontalSuffix

#print axioms HorizontalSuffix.Merger.selected
#print axioms HorizontalSuffix.Merger.atBirth
