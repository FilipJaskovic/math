import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.BinaryTests

/-! Separating two rows of the binary array, and the three families
of dense predicates used to interpret the witness, comparison and
coverage clauses. They are specified before taking a generic. -/
namespace DiagramForcing
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open DiagramSelection LocalClasses
noncomputable section

variable {I κ : Type 1}

namespace Bits

def splits (i j : I) (c : Bits I κ) :=
  ∃ k, c.bit i k true ∧ c.bit j k false

private def pair {i j : I} (h : i ≠ j) (k : κ) : Bits I κ where
  bit l e b := k = e ∧ ((l = i ∧ b = true) ∨ (l = j ∧ b = false))
  clear := by
    rintro l e v w ⟨_,(⟨a,rfl⟩|⟨a,rfl⟩)⟩ ⟨_,(⟨b,rfl⟩|⟨b,rfl⟩)⟩
    · rfl
    · exact (h (a.symm.trans b)).elim
    · exact (h (b.symm.trans a)).elim
    · rfl
  thin := by
    refine ⟨Nat,DiagramStage.Construction.ShortIndex.nat,fun n => some (if n = 0 then i else j,k),?_⟩
    rintro l e b ⟨rfl,(⟨rfl,_⟩|⟨rfl,_⟩)⟩
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩

theorem canSplit (large : DiagramForcing.Ample κ κ) {i j : I}
    (h : i ≠ j) (c : Bits I κ) : c.Dense (splits i j) := by
  intro d _
  have fresh : ∃ k, ∀ l b, ¬ d.bit l k b := by
    apply Classical.byContradiction
    intro fail
    obtain ⟨_,s,f,w⟩ := d.thin
    have r : ∀ k, ∃ n, ∃ l, f n = some (l,k) := by
      intro k
      apply Classical.byContradiction
      intro n
      apply fail
      refine ⟨k,fun l b e => ?_⟩
      obtain ⟨t,u⟩ := w _ _ _ e
      exact n ⟨t,l,u⟩
    apply large s (fun k => Classical.choose (r k))
    intro k x e
    obtain ⟨l,a⟩ := Classical.choose_spec (r k)
    obtain ⟨m,b⟩ := Classical.choose_spec (r x)
    exact (Prod.mk.inj (Option.some.inj (a.symm.trans ((congrArg f e).trans b)))).2
  obtain ⟨k,e⟩ := fresh
  have w : d.Agree (pair h k) := by
    intro l x v u a b
    exact (e l v (b.1.symm ▸ a)).elim
  obtain ⟨t,a,b⟩ := combine w
  exact ⟨t,a,k,b _ _ _ ⟨rfl,.inl ⟨rfl,rfl⟩⟩,b _ _ _ ⟨rfl,.inr ⟨rfl,rfl⟩⟩⟩

theorem distinct (large : DiagramForcing.Ample κ κ)
    {F : I → κ → Bool} {c : Bits I κ} (l : c.Read F)
    (m : ∀ i j, i ≠ j → c.Meets F (splits i j)) :
    ∀ i j, i ≠ j → ∃ k, F i k ≠ F j k := by
  intro i j h
  obtain ⟨t,r,k,a,b⟩ := m i j h l (canSplit large h c)
  exact ⟨k,by rw [r _ _ _ a,r _ _ _ b]; decide⟩
end Bits


variable {D G : Type 1} [Order D] [Group G] [Action G I] [Action G D] [OrderedAction G D]
variable {J : Ground D I G} {q : D} {F : I → κ → Bool}

namespace Ground
variable {d : Cone (Above q)} {full : D → Prop}

def found (F : I → κ → Bool) (d : Cone (Above q)) (P : Marked J κ → Prop) :=
  ∃ r, d.seen r ∧ ∃ m, m.dia = r.val ∧ m.Live F ∧ P m

def settle (P : Marked J κ → Prop) (m : Marked J κ) :=
  P m ∨ ∀ t, m ≤ t → ¬P t

theorem settleDense (P : Marked J κ → Prop) (m : Marked J κ) : DenseHere m (settle P) := by
  intro t _
  by_cases e : ∃ b, t ≤ b ∧ P b
  · obtain ⟨b,a,h⟩ := e
    exact ⟨_,a,.inl h⟩
  exact ⟨t,Order.rfl,.inr fun b a h => e ⟨b,a,h⟩⟩

theorem settleHit {P : Marked J κ → Prop} (a : found F d (settle P)) : Meets F d P := by
  obtain ⟨r,h,m,e,l,i|z⟩ := a
  · exact fun _ => ⟨r,h,m,e,l,i⟩
  rintro ⟨s,k,t,u,v,w⟩
  obtain ⟨x,_,b,c⟩ := d.common r s h k
  obtain ⟨p,_,_,pm,pt⟩ := l.combine v (d:=x.val) (e.symm ▸ b) (u.symm ▸ c)
  obtain ⟨q,f,g⟩ := w p pt
  exact (z q (trans pm f) g).elim

namespace Rows
variable (R : Rows J κ q)

inductive FilterTest : (Marked J κ → Prop) → Prop where
  | compare {A B} : R.stock.allows A → R.stock.allows B → FilterTest (Decided A B)
  | present {A} : R.stock.allows A → FilterTest (settle (R.Presents A))
  | cover (i : I) : FilterTest (fun m => J.has m.dia i)

theorem denseFilter (wide : J.Wide κ full) {P : Marked J κ → Prop}
    (a : R.FilterTest P) (m : Marked J κ) : DenseHere m P := by
  cases a with
  | compare _ _ => exact decidedDense _ _ _
  | present _ => exact settleDense _ _
  | cover i =>
    intro t _
    obtain ⟨v,e,_,_,x⟩ := wide.cover t (c:=t.bits) (fun _ _ _ a => a) (some i)
    exact ⟨v,e,x i rfl⟩

def meetsFilter (F : I → κ → Bool) (d : Cone (Above q)) :=
  ∀ P, R.FilterTest P → found F d P

theorem tested (k : R.meetsFilter F d) : Tested R F d where
  comparisons _ _ h u _ := k _ (.compare h u)
  witnesses _ h := settleHit (k _ (.present h))
  coverage i := by
    obtain ⟨r,y,_,e,_,x⟩ := k _ (.cover i)
    exact ⟨r,y,e ▸ x⟩

end Rows
end Ground
end
end DiagramForcing
#print axioms DiagramForcing.Bits.canSplit
#print axioms DiagramForcing.Ground.Rows.denseFilter
#print axioms DiagramForcing.Ground.Rows.tested
