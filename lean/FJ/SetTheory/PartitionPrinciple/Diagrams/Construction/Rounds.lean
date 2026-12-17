import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Schedule
import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Pullback

/-! Executing finite pattern requests in a tower. Countably many labels
can also be handled when the index has uncountable cofinality. -/
namespace DiagramStage
open LiftedProbe HorizontalProbe HorizontalWords
open Order (trans)
open DiagramStage.System (endpt root fits)
noncomputable section


variable {I L R : Type 1} [Index I] {i j k : I}
open DiagramForcing (Builds)

def Bounded (I : Type 1) [Index I] (L : Type _) := ∀ f : L → I, ∃ i, ∀ l, f l ≤ i

theorem Bounded.twice (a : Bounded I L) (b : Bounded I R)
    (f : L → R → I) : ∃ i, ∀ l r, f l r ≤ i := by
  obtain ⟨i,h⟩ := a (fun l => (b (f l)).choose)
  exact ⟨i,fun l r => trans ((b (f l)).choose_spec r) (h l)⟩

theorem two : Bounded I DiagramForcing.Two := by
  intro f
  obtain ⟨i,u,v⟩ := Index.later (f .hi) (f .lo)
  exact ⟨i,fun b => by cases b <;> assumption⟩

theorem plusOne (a : Bounded I L) : Bounded I (Option L) := by
  intro f
  obtain ⟨i,h⟩ := a (fun l => f (some l))
  obtain ⟨j,u,v⟩ := Index.later (f none) i
  exact ⟨j,fun l => by cases l with
    | none => exact u
    | some l => exact trans (h l) v⟩

theorem countable (h : Tower.Long I) : Bounded I Nat := h

namespace Series

theorem many (S : Series I) (a : Bounded I L) (f : L → S.Limit) :
    ∃ i, ∀ j, i ≤ j → ∃ g : L → S.X j, ∀ l, S.inc j (g l) = f l := by
  obtain ⟨i,h⟩ := a (fun l => (S.represented (f l)).choose)
  refine ⟨i,fun j k => ⟨fun l => S.up (trans (h l) k) (S.represented (f l)).choose_spec.choose,
    fun l => (S.move _ _).trans (S.represented (f l)).choose_spec.choose_spec.symm⟩⟩

theorem matrix (S : Series I) (a : Bounded I L) (f : L → L → S.Limit) :
    ∃ i, ∀ j, i ≤ j → ∃ g : L → L → S.X j, ∀ l r, S.inc j (g l r) = f l r := by
  obtain ⟨i,h⟩ := a (fun l => (S.many a (f l)).choose)
  refine ⟨i,fun j k => ?_⟩
  have e := fun l => (S.many a (f l)).choose_spec j (trans (h l) k)
  exact ⟨fun l => (e l).choose,fun l => (e l).choose_spec⟩

end Series

namespace Tower
variable (D : Tower I)
theorem pattern (a : Bounded I L) (B : Pattern L D.A D.H) :
    ∃ i, ∃ C : Pattern L (D.P i) (D.T i), C.send (D.inclusion i) = B := by
  obtain ⟨i,p⟩ := D.bottom.many a B.start
  obtain ⟨j,q⟩ := D.bottom.matrix a B.first
  obtain ⟨k,r⟩ := D.bottom.matrix a B.second
  obtain ⟨l,s⟩ := D.top.matrix a B.left
  obtain ⟨m,t⟩ := D.top.matrix a B.right
  obtain ⟨x,b,c⟩ := Index.later i j
  obtain ⟨y,d,e⟩ := Index.later k l
  obtain ⟨z,v,w⟩ := Index.later x y
  obtain ⟨u,f,g⟩ := Index.later z m
  obtain ⟨p',hp⟩ := p u (trans b (trans v f))
  obtain ⟨q',hq⟩ := q u (trans c (trans v f))
  obtain ⟨r',hr⟩ := r u (trans d (trans w f))
  obtain ⟨s',hs⟩ := s u (trans e (trans w f))
  obtain ⟨t',ht⟩ := t u g
  refine ⟨u,⟨p',B.meet,q',r',B.joint,s',t'⟩,?_⟩
  change (⟨fun l => D.bottom.inc u (p' l), B.meet,
    fun l j => D.bottom.inc u (q' l j), fun l j => D.bottom.inc u (r' l j),
    B.joint, fun l j => D.top.inc u (s' l j), fun l j => D.top.inc u (t' l j)⟩ :
    Pattern L D.A D.H) = B
  simp only [hp,hq,hr,hs,ht]


/-- The pattern from the initial list is tested at j. For a valid test,
some subsequent step supplies its solution. -/
def Meets (D : Tower I) (L : Type 1) :=
  ∀ i, ∀ C : Pattern L (D.P i) (D.T i), ∃ (j : I) (a : i ≤ j),
    (C.send (D.next a)).Valid →
    ∃ (k : I) (b : j ≤ k), Nonempty (((C.send (D.next a)).send (D.next b)).Solution)

theorem builds (size : Bounded I L) (s : D.Meets L) : Builds D.A D.H L := by
  apply Pattern.builds
  intro B h
  obtain ⟨i,C,rfl⟩ := D.pattern size B
  obtain ⟨j,a,g⟩ := s i C
  rw [D.factor a] at h ⊢
  obtain ⟨k,b,⟨z⟩⟩ := g (Pattern.reflect (u := D.inclusion j) (B := C.send (D.next a)) h)
  rw [D.factor b]
  exact ⟨z.send (D.inclusion k)⟩

theorem both (a : D.Meets DiagramForcing.Two) (b : D.Meets (Option DiagramForcing.Two)) :
    Builds D.A D.H DiagramForcing.Two ∧ Builds D.A D.H (Option DiagramForcing.Two) :=
  ⟨D.builds two a,D.builds (plusOne two) b⟩

end Tower
end
end DiagramStage

#print axioms DiagramStage.Tower.builds
#print axioms DiagramStage.Tower.both
