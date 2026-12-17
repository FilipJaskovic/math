import FJ.SetTheory.PartitionPrinciple.Models.Wide.PartialReading

/-! Match an eventual code to the corresponding occupied position in a
fixed target. Only the support of the individual source class needs to
have enough target positions. -/
namespace LocalClasses
open LiftedProbe (Order)
open DiagramSelection DiagramForcing
noncomputable section
variable {D G M : Type 1} [Order D] [Group G] [Action G D] [OrderedAction G D]
    {A B : Family D} {s r : D}

namespace PartialReading
variable (d : PartialReading A M) (e : Encoder M) (u : Routes D)


variable (b : Ids B M) (l : Slots M)

def maps (x : A.atD r) (y : B.atD r) :=
  B.support y = A.support x ∧ Large (b.used (A.support x)) ∧
  ∃ m, d.spells e u x m ∧ b.run y = l.next (b.used (A.support x)) m

theorem sameEdge {x x' : A.atD r} {y y' : B.atD r}
    (k : d.maps e u b l x y) (t : d.maps e u b l x' y') : x = x' ↔ y = y' := by
  obtain ⟨s,p,m,w,g⟩ := k
  obtain ⟨s',_,n,w',g'⟩ := t
  constructor
  · rintro rfl
    exact b.separates (s.trans s'.symm)
      (g.trans ((congrArg _ (d.unique e u w w')).trans g'.symm))
  rintro rfl
  have v := s.symm.trans s'
  rw [← v] at g'
  exact d.separates e u w w' v (l.inj p (g.symm.trans g'))

theorem extend (h : s ≤ r) {x : A.atD s} {y : B.atD s} (k : d.maps e u b l x y) :
    d.maps e u b l (A.inc h x) (B.inc h y) := by
  obtain ⟨j,p,m,w,z⟩ := k
  have v := B.inclusion h y
  rw [j] at v
  refine ⟨Family.uniqueAbove v (A.inclusion h x) rfl,?_,m,d.later e u h w,?_⟩
  · rwa [← b.stable (A.inclusion h x)]
  rwa [b.natural,← b.stable (A.inclusion h x)]

theorem translate {A' B' : Family D} {v : Routes D} {g : G} (m : Rename g A A')
    (p : Rename g B B') (a : u.moves v g)
    (d' : PartialReading A' M) (b' : Ids B' M)
    (h : ∀ {s} (x : A.atD s) n, d.showsAt x n → d'.showsAt (m.atR x) n)
    (j : ∀ {s} (y : B.atD s), b'.run (p.atR y) = b.run y)
    {x : A.atD r} {y : B.atD r} (k : d.maps e u b l x y) :
    d'.maps e v b' l (m.atR x) (p.atR y) := by
  unfold maps
  rw [m.support,p.support,b.moved p b' j,j]
  obtain ⟨w,t,n,i,o⟩ := k
  exact ⟨congrArg (g • ·) w,t,n,d.moved e u m a d' h i,o⟩

end PartialReading
end
end LocalClasses
