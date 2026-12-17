import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.CodeAssignment

/-! Partial local readings suffice for an injection out of a quotient.
A class has a code when the specified records are available eventually
along its path. No records off the path are required. -/

namespace LocalClasses
open LiftedProbe (Order)
open DiagramSelection DiagramForcing
noncomputable section
variable {D G M : Type 1} [Order D] [Group G] [Action G D] [OrderedAction G D]
    {A B : Family D} {s r : D}

structure PartialReading (A : Family D) (M : Type 1) where
  showsAt : ∀ {s}, A.atD s → M → Prop
  same : ∀ {s} {x y : A.atD s} {m n}, showsAt x m → showsAt y n → (x = y ↔ m = n)

namespace PartialReading
variable (d : PartialReading A M) (e : Encoder M) (u : Routes D)

def shows (x : A.atD r) (s : D) (m : M) :=
  ∃ h : s ≤ r, ∃ y : A.atD s, A.inc h y = x ∧ d.showsAt y m

def spells (x : A.atD r) (m : M) :=
  ∃ f : Nat → Option M, e.run f = m ∧
    ∃ N, ∀ n ≥ N, ∃ a, f n = some a ∧ d.shows x (u.atV (A.support x) n) a

theorem later (h : s ≤ r) {x : A.atD s} {m} (k : d.spells e u x m) :
    d.spells e u (A.inc h x) m := by
  obtain ⟨f,rfl,N,z⟩ := k
  obtain ⟨j,t⟩ := u.change (A.inclusion h x).link
  refine ⟨f,rfl,max N j,fun n w => ?_⟩
  obtain ⟨p,q⟩ := Nat.max_le.mp w
  rw [← t n q]
  obtain ⟨a,b,g,y,i,l⟩ := z n p
  exact ⟨a,b,Order.trans g h,y,(A.compose g h y).symm.trans (congrArg (A.inc h) i),l⟩

theorem unique {x : A.atD r} {m m'}
    (k : d.spells e u x m) (l : d.spells e u x m') : m = m' := by
  obtain ⟨f,rfl,i,b⟩ := k
  obtain ⟨g,rfl,j,c⟩ := l
  refine (e.separates f g).mpr ⟨max i j,fun n h => ?_⟩
  obtain ⟨p,q⟩ := Nat.max_le.mp h
  obtain ⟨a,o,t,y,k,z⟩ := b n p
  obtain ⟨a',o',_,y',k',z'⟩ := c n q
  rw [o,o',(d.same z z').mp (A.mono t (k.trans k'.symm))]

theorem separates {x y : A.atD r} {m m'}
    (k : d.spells e u x m) (l : d.spells e u y m') (p : A.support x = A.support y)
    (h : m = m') : x = y := by
  obtain ⟨f,rfl,i,b⟩ := k
  obtain ⟨g,rfl,j,c⟩ := l
  obtain ⟨t,a⟩ := (e.separates _ _).mp h
  let n := max t (max i j)
  obtain ⟨o,q⟩ := Nat.max_le.mp (show max t (max i j) ≤ n from Nat.le_refl _)
  obtain ⟨v,w⟩ := Nat.max_le.mp q
  rw [← p] at c
  obtain ⟨b₁,u₁,z,x₁,k₁,h₁⟩ := b n v
  obtain ⟨b₂,u₂,_,x₂,k₂,h₂⟩ := c n w
  have l' := (d.same h₁ h₂).mpr (Option.some.inj (u₁.symm.trans ((a n o).trans u₂)))
  exact k₁.symm.trans ((congrArg (A.inc z) l').trans k₂)

theorem moved {v : Routes D} {g : G} (m : Rename g A B) (a : u.moves v g)
    (d' : PartialReading B M) (b : ∀ {s} (x : A.atD s) n, d.showsAt x n → d'.showsAt (m.atR x) n)
    {x : A.atD r} {n} (k : d.spells e u x n) : d'.spells e v (m.atR x) n := by
  obtain ⟨f,rfl,i,t⟩ := k
  obtain ⟨j,l⟩ := a (A.support x)
  refine ⟨f,rfl,max i j,fun n h => ?_⟩
  obtain ⟨p,q⟩ := Nat.max_le.mp h
  rw [m.support,l n q]
  obtain ⟨w,z,s,y,w',y'⟩ := t n p
  exact ⟨w,z,_,m.atR y,(m.go s y).trans (congrArg m.atR w'),b y w y'⟩

end PartialReading
end
end LocalClasses
