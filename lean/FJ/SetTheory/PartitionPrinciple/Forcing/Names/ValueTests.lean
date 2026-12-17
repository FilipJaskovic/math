import FJ.SetTheory.PartitionPrinciple.Forcing.Names.QuotientNames

/-! The small set of genericity tests used in the interpretation
of quotient classes. In particular, inequality of two ground names
can be certified by a single differing label. -/
namespace DiagramForcing
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open DiagramSelection LocalClasses
noncomputable section

variable {D I G κ : Type 1} [Order D] [Group G] [Action G I] [Action G D] [OrderedAction G D]
variable {J : Ground D I G} {q : D} {g : G} {F F' : I → κ → Bool}

section Test
variable {P : Type 1} [Order P] {p s : P} {A B : Code P I}

def Difference (A B : Code P I) (p : P) :=
  ∃ i, (A i).holds p ∧ ∀ s, p ≤ s → ¬ (B i).holds s

def Decided (A B : Code P I) (p : P) :=
  Equates p A B ∨ Difference A B p ∨ Difference B A p

theorem if_not_diff (e : ¬∃ r, p ≤ r ∧ Difference A B r) (le : p ≤ s) (i : I)
    (v : (A i).holds s) : (B i).holds s := by
  apply (B i).regular
  intro t h
  apply Classical.byContradiction
  intro k
  exact e ⟨t,trans le h,i,(A i).stronger h v,fun r w z => k ⟨r,w,z⟩⟩

theorem decidedDense (A B : Code P I) (p : P) : DenseHere p (Decided A B) := by
  intro s _
  by_cases a : ∃ r, s ≤ r ∧ Difference A B r
  · obtain ⟨r,v,h⟩ := a
    exact ⟨r,v,.inr (.inl h)⟩
  by_cases b : ∃ r, s ≤ r ∧ Difference B A r
  · obtain ⟨r,v,h⟩ := b
    exact ⟨r,v,.inr (.inr h)⟩
  exact ⟨s,Order.rfl,.inl fun _ u i => ⟨if_not_diff a u i,if_not_diff b u i⟩⟩

end Test

namespace Ground
variable {d : Cone (Above q)} {r : Above q} {A B : Table J κ}

/-- At least one live condition on a diagram in the filter. -/
def Hits (F : I → κ → Bool) (d : Cone (Above q)) (V : Value (Marked J κ)) :=
  ∃ r : Above q, d.seen r ∧ Sees F r.val V

def value (F : I → κ → Bool) (d : Cone (Above q)) (A : Table J κ) (i : I) :=
  Hits F d (A i)

def Meets (F : I → κ → Bool) (d : Cone (Above q)) (P : Marked J κ → Prop) :=
  Hits F d (Value.close P) → ∃ r : Above q, d.seen r ∧
    ∃ p : Marked J κ, p.dia = r.val ∧ p.Live F ∧ P p

theorem Hits.here {V : Value (Marked J κ)} (h : d.seen r)
    (v : Hits F d V) (k : Invariant r.val V) : Sees F r.val V := by
  obtain ⟨s,p,l⟩ := v
  obtain ⟨t,_,e,w⟩ := d.common r s h p
  exact (l.up w).down e k

theorem sameValue (h : d.seen r) (w : Same F r.val A B) :
    value F d A = value F d B := by
  have one : ∀ {a b : Table J κ} {i}, Same F r.val a b → value F d a i → value F d b i := by
    rintro a b i k ⟨s,x,y⟩
    obtain ⟨t,m,n,b⟩ := d.common r s h x
    exact ⟨t,m,(k.up n).label (y.up b)⟩
  exact funext fun _ => propext ⟨one w,one w.symm⟩

theorem diffValue (h : d.seen r) {p : Marked J κ} (u : p.dia = r.val)
    (l : p.Live F) (z : Difference A B p) : value F d A ≠ value F d B := by
  intro e
  obtain ⟨i,v,w⟩ := z
  have y : value F d A i := ⟨r,h,p,u,l,v⟩
  rw [e] at y
  obtain ⟨s,a,t,b,k,m⟩ := y
  obtain ⟨x,_,e,f⟩ := d.common r s h a
  obtain ⟨c,_,_,pc,tc⟩ := l.combine k (d:=x.val) (u.symm ▸ e) (b.symm ▸ f)
  exact w c pc ((B i).stronger tc m)


theorem valueSame (h : d.seen r) (m : Meets F d (Decided A B)) (a : Supports r.val A)
    (b : Supports r.val B) (e : value F d A = value F d B) : Same F r.val A B := by
  have z : Hits F d (Value.close (Decided A B)) := ⟨r,h,Marked.bare J κ r.val,rfl,
    fun _ _ _ t => t.elim,decidedDense _ _ _⟩
  obtain ⟨s,v,t,u,l,w⟩ := m z
  rcases w with n|k|k
  · exact Hits.here h (V:=equals A B) ⟨s,v,t,u,l,n⟩ ((Marked.space J κ).equalSupported a b)
  · exact (diffValue v u l k e).elim
  exact (diffValue v u l k e.symm).elim

/-- These are the only dense predicates needed in the next step.
For class and inequality tests, the names are restricted to the stock. -/
structure Tested (R : Rows J κ q) (F : I → κ → Bool) (d : Cone (Above q)) : Prop where
  comparisons : ∀ A B, R.stock.allows A → R.stock.allows B → Meets F d (Decided A B)
  witnesses : ∀ A, R.stock.allows A → Meets F d (R.Presents A)
  coverage : ∀ i, ∃ r : Above q, d.seen r ∧ J.has r.val i

end Ground
end
end DiagramForcing
#print axioms DiagramForcing.Ground.valueSame
