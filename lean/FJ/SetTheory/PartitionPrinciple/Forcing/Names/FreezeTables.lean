import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.ClassLanguage
import FJ.SetTheory.PartitionPrinciple.Forcing.CheckedCases

/-! Prepare the tests for the second forcing. The only extra tests
for the first forcing are projections of the dense sets deciding
equality of two old tables. -/
namespace DiagramForcing
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open DiagramSelection LocalClasses
noncomputable section

variable {D I G κ : Type 1} [Order D] [Group G] [Action G I] [Action G D] [OrderedAction G D]
variable {J : Ground D I G} {q : D} {g : G} {F F' : I → κ → Bool}

namespace Ground
variable {H Ω M V A : Type 1} {full : D → Prop} [Group H] [Action H Ω] [Action H I]
  [Action H (Above q)] [OrderedAction H (Above q)]
variable {p : D}


variable {r s : D} {X Y : Table J κ}

theorem Same.transfers (h : Same F r X Y) (i : I) (a : Sees F r (X i)) :
    Sees F r (Y i) := by
  obtain ⟨t,e,k,x⟩ := h
  obtain ⟨m,f,l,y⟩ := a
  obtain ⟨z,u,v,b,c⟩ := k.combine l (d:=r) (e.symm ▸ Order.rfl) (f.symm ▸ Order.rfl)
  exact ⟨z,u,v,(x z b i).mp ((X i).stronger c y)⟩

def distinguishes (r : D) (X Y : Table J κ) (c : Bits I κ) :=
  ∃ t : Marked J κ, r ≤ t.dia ∧ t.bits = c ∧ Decided X Y t

theorem comparisonDense (wide : J.Wide κ full) (r : D) (X Y : Table J κ)
    (a : Bits I κ) : a.Dense (distinguishes r X Y) := by
  intro b _
  obtain ⟨t,k,_,e,_⟩ := wide.cover (Marked.bare J κ r) (c:=b)
    (fun _ _ _ p => p.elim) none
  obtain ⟨m,h,y⟩ := decidedDense X Y t t Order.rfl
  refine ⟨_,?_,m,trans k.dia h.dia,rfl,y⟩
  rw [← e]
  exact fun _ _ _ w => h.data w

theorem diffAt {t : Marked J κ} (m : q ≤ t.dia)
    (l : t.Live F) (u : Difference X Y t) :
    unequalAt (fun v : Above q => fun A : Table J κ => fun i => Sees F v.val (A i))
      ⟨_,m⟩ X Y := by
  obtain ⟨i,w,k⟩ := u
  refine ⟨i,⟨t,rfl,l,w⟩,?_⟩
  rintro r h ⟨b,e,y,n⟩
  obtain ⟨z,_,_,a,c⟩ := l.combine y (d:=r.val) h (e.symm ▸ Order.rfl)
  exact k z a ((Y i).stronger c n)

namespace Rows
variable (R : Rows J κ q)

def checks (F : I → κ → Bool) :=
  ∀ r : Above q, ∀ X Y, R.stock.allows X → R.stock.allows Y →
    ∃ c, c.Read F ∧ distinguishes r.val X Y c

def language (wide : J.Wide κ full) (k : R.Resolves full F) (checks : R.checks F) :
    Language (Above q) I (Table J κ) where
  named := R.Local F
  same r X Y := Same F r.val X Y
  read r X i := Sees F r.val (X i)
  domain r i := J.has r.val i ∧ Sees F r.val (R.domain i)
  row := R.row
  up := fun h t => ⟨t.1,t.2.1.up h,t.2.2.up h⟩
  later := fun h v => v.up h
  canonical := by
    rintro r i ⟨x,t,e,l,u⟩
    exact ⟨R.admitted i,Window.supported x,t,e,l,R.canonical u⟩
  appear := by
    intro r X h
    obtain ⟨t,i,_,l,e,v,u,z⟩ := R.realize wide k (r:=r) ⟨X,h⟩
    exact ⟨⟨_,trans r.over e⟩,e,i,⟨v,t,rfl,l,u⟩,t,rfl,l,z⟩
  equal := fun e _ h i =>
    ⟨(e.up h).transfers i,(e.symm.up h).transfers i⟩
  decide := by
    intro r X Y a b
    by_cases h : Same F r.val X Y
    · exact .inl h
    refine .inr ⟨h,?_⟩
    intro u f
    obtain ⟨c,l,t,m,e,v⟩ := checks u X Y a.1 b.1
    have w : t.Live F := by rw [← e] at l; exact l
    have s := trans u.over m
    refine ⟨⟨_,s⟩,m,?_⟩
    rcases v with j|j|j
    · have y : Same F t.dia X Y := ⟨t,rfl,w,j⟩
      exact (h (y.down (trans f m) a.2.1 b.2.1)).elim
    · exact .inl (diffAt s w j)
    exact .inr (diffAt s w j)

end Rows
end Ground
end
end DiagramForcing
