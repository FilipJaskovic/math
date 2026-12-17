import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.AtomicTruth

/-! Compare atomic truth values even when a permutation changes
the indexing of a tree. Child matches need no coherent choice. -/
namespace SymmetricTree
open DiagramForcing DiagramSelection LocalClasses
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open Tree
noncomputable section

variable {P C G ι α : Type 1} [Order P]

namespace Basis
variable (R : Basis P C) {a : ι → Option C} {b : α → Option C}
  {x : ι → Name C} {y : α → Name C} {w z : Name C}
  {p q r : P} {A : P → Prop} {e : ι → α → Value P}

variable {d : Cone P} {on : C → Prop}

variable [Group G] [Action G C] [Action G P] [OrderedAction G P]
  {β γ : Type 1} {a' : β → Option C} {b' : γ → Option C} {x' : β → Name C}
  {y' : γ → Name C} {e' : β → γ → Value P} {g : G} {w' z' : Name C}

def covariance (R : Basis P C) (G : Type 1) [Group G] [Action G C] [Action G P] :=
  ∀ (g : G) p c, R.above (g • p) (g • c) ↔ R.above p c

omit [OrderedAction G P] in
theorem live_move (mov : R.covariance G) {s s' : Option C} (h : Option.map (g • ·) s = s') :
    R.live (g • p) s' ↔ R.live p s := by
  subst s'
  cases s
  · exact Iff.rfl
  exact mov _ _ _

def Match (R : Basis P C) (g : G) (a : ι → Option C) (a' : β → Option C)
    (L : ι → β → Prop) :=
  (∀ i, ∃ j, L i j) ∧ (∀ j, ∃ i, L i j) ∧
    ∀ i j, L i j → ∀ p, R.live (g • p) (a' j) ↔ R.live p (a i)

variable {L : ι → β → Prop} {K : α → γ → Prop}

omit [Action G C] [OrderedAction G P] in
theorem find_move (m : R.Match g b b' K) {v : α → Value P} {v' : γ → Value P}
    (k : ∀ i j, K i j → ∀ p, (v' j).holds (g • p) ↔ (v i).holds p) :
    R.find b' v' (g • p) ↔ R.find b v p := by
  constructor
  · rintro ⟨j,t,h⟩
    obtain ⟨i,l⟩ := m.2.1 j
    exact ⟨i,(m.2.2 i j l p).mp t,(k i j l p).mp h⟩
  rintro ⟨i,t,h⟩
  obtain ⟨j,l⟩ := m.1 i
  exact ⟨j,(m.2.2 i j l p).mpr t,(k i j l p).mpr h⟩

theorem forbid_move {A B : P → Prop} (k : ∀ p, B (g • p) ↔ A p) :
    forbidden B (g • p) ↔ forbidden A p := by
  constructor
  · exact fun h q l a => h _ (OrderedAction.mono g l) ((k q).mpr a)
  intro h t l e
  have u := OrderedAction.mono (Inv.inv g) l
  rw [cancelAct] at u
  exact h _ u ((k _).mp (by rwa [undoAct]))

omit [Action G C] in
theorem fault_move (l : R.Match g a a' L) (m : R.Match g b b' K)
    (k : ∀ i r, L i r → ∀ j s, K j s → ∀ p, (e' r s).holds (g • p) ↔ (e i j).holds p) :
    R.fault a' b' e' (g • p) ↔ R.fault a b e p := by
  constructor
  · rintro ⟨r,t,h⟩
    obtain ⟨i,u⟩ := l.2.1 r
    exact ⟨i,(l.2.2 i r u p).mp t,
      (forbid_move (g:=g) (fun _ => R.find_move m (k i r u))).mp h⟩
  rintro ⟨i,t,h⟩
  obtain ⟨r,u⟩ := l.1 i
  exact ⟨r,(l.2.2 i r u p).mpr t,
    (forbid_move (g:=g) (fun _ => R.find_move m (k i r u))).mpr h⟩

def Hit (g : G) (a : ι → Option C) (x : ι → Name C) (a' : β → Option C) (x' : β → Name C)
    (i : ι) (j : β) := Option.map (g • ·) (a i) = a' j ∧ Name.move g (x i) ≈ₜ x' j

omit [OrderedAction G P] in
theorem aligned (mov : R.covariance G)
    (h : Name.move g (node ι a x) ≈ₜ node β a' x') :
    R.Match g a a' (Hit g a x a' x') := by
  obtain ⟨u,v⟩ := matching.mp h
  exact ⟨u,v,fun _ _ k _ => R.live_move mov k.1⟩

end Basis
end
end SymmetricTree
#print axioms SymmetricTree.Basis.fault_move
