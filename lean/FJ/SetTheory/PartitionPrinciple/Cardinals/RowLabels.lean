import FJ.SetTheory.PartitionPrinciple.Cardinals.Grouping
import FJ.SetTheory.PartitionPrinciple.Cardinals.Recursion

/-! Uniform labels for families of wellorderable sets. On the seed the
labels come from a single relation, which need only be single-valued
when its outputs are restricted to one row. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V] [Base V]


variable {I A W l g : V} {F C : V → V}

/-- In each row the labels are distinct. The same label may be used
in arbitrarily many rows. -/
def Labels (I : V) (F : V → V) (W : V) (C : V → V) :=
  ∀ i, i ∈ I → ∀ x, x ∈ F i → C (pair i x) ∈ W ∧
    ∀ y, y ∈ F i → C (pair i x) = C (pair i y) → x = y

def LocalLabels (B W : V) :=
  ∀ F : V → V, Fn F → (∀ i, i ∈ B → sub (F i) B ∧ WO (F i)) →
    ∃ g, Labels B F W (ev g)

def Table (I : V) (F : V → V) (W g : V) :=
  ∀ i, i ∈ I → ∀ x, x ∈ F i →
    (∃ m, m ∈ W ∧ edge g (pair i m) x) ∧
    ∀ m, m ∈ W → edge g (pair i m) x → ∀ y, y ∈ F i → edge g (pair i m) y → x = y

theorem Labels.internal (k : Labels I F W C) (f : Fn F) (d : Fn C) : ∃ g, Labels I F W (ev g) := by
  obtain ⟨g,_,t⟩ := graphOf (total I F) d
  refine ⟨g,fun i m x a => ?_⟩
  have e := t _ ((tag f).mpr ⟨m,a⟩)
  rw [e]
  exact ⟨(k i m x a).1,fun y b w => (k i m x a).2 _ b
    (w.trans (t _ ((tag f).mpr ⟨m,b⟩)))⟩

theorem Table.labels (u : Table I F W g) (o : OrderOn W l) (d : Fn F) :
    ∃ r, Labels I F W (ev r) := by
  let R z m := edge g (pair (left z) m) (right z)
  have h : Pred₂ R := fun z m => (Expr.const _).edge (z.left.pair m) z.right
  let C := least W l R
  have key (i x : V) (a : i ∈ I) (b : x ∈ F i) :
      C (pair i x) ∈ W ∧ edge g (pair i (C (pair i x))) x := by
    have t := isLeast o h (pair i x) (by simpa [R] using (u i a x b).1)
    exact ⟨t.1,by simpa [R,C] using t.2.1⟩
  apply Labels.internal (C:=C) _ d (fnLeast o h)
  intro i a x b
  obtain ⟨w,e⟩ := key i x a b
  refine ⟨w,fun y c z => (u i a x b).2 _ w e y c ?_⟩
  rw [z]
  exact (key i y a c).2

end
end Material.Cardinals
