import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.GraphNames

/-! Evaluate the graph on a directed set of placements. The only
assertions about name interpretation used here are those in Realization,
and the Cohen truth lemma for the assignment formula. -/
namespace LocalClasses
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open DiagramSelection DiagramForcing
noncomputable section

variable {D G M Ω : Type 1} [Order D] [Group G] [Action G D] [OrderedAction G D]

variable [Action G Ω]

variable {P W Z A B : Type 1} [Action G P]
  {S L : Display G Ω D M} {F : Ω}

structure Cone (D : Type 1) [Order D] where
  seen : D → Prop
  common : ∀ r s, seen r → seen s → ∃ t, seen t ∧ r ≤ t ∧ s ≤ t

structure Realization (X : Names S W) (F : Ω) (d : Cone D) (A : Type 1) where
  carrier : A → Prop
  name : W → A
  val : ∀ r, d.seen r → (S.localAt F).atD r → A
  inside : ∀ r h x, carrier (val r h x)
  covers : ∀ a, carrier a → ∃ r h x, val r h x = a
  agrees : ∀ r h w x, X.means F r w x → val r h x = name w
  inj : ∀ r h, Function.Injective (val r h)
  later : ∀ r s p q (e : r ≤ s) x, val s q ((S.localAt F).inc e x) = val r p x

namespace Coding
variable (c : Coding G Ω D M) {X : Names S W} {Y : Names L Z} (U : Through G Ω P)
  {d : Cone D} (t : Realization X F d A) (u : Realization Y F d B)

/-- Literal evaluations of pairs entered in the name. -/
def evaluate (a : A) (b : B) :=
  ∃ p r w z, U.has F p ∧ d.seen r ∧ c.enter X Y U p r w z ∧ t.name w = a ∧ u.name z = b

def sample (a : A) (b : B) (r : D) :=
  ∃ h x y, c.graph S L F r x y ∧ t.val r h x = a ∧ u.val r h y = b

theorem active {a b} (h : c.evaluate U t u a b) : ∃ r, c.sample t u a b r := by
  obtain ⟨p,r,w,z,l,k,e,rfl,rfl⟩ := h
  obtain ⟨x,y,i,j,g⟩ := e F l
  exact ⟨r,k,x,y,g,t.agrees _ _ _ _ i,u.agrees _ _ _ _ j⟩

theorem entry (truth : c.Truth X Y U) {a b r} (h : c.sample t u a b r) :
    c.evaluate U t u a b := by
  obtain ⟨k,x,y,g,rfl,rfl⟩ := h
  obtain ⟨w,l⟩ := X.enough F r x
  obtain ⟨z,m⟩ := Y.enough F r y
  obtain ⟨p,j,e⟩ := truth F r w z ⟨x,y,l,m,g⟩
  exact ⟨p,r,w,z,j,k,e,(t.agrees _ _ _ _ l).symm,(u.agrees _ _ _ _ m).symm⟩

theorem stronger {a b r s} (h : c.sample t u a b r) (k : d.seen s) (l : r ≤ s) :
    c.sample t u a b s := by
  obtain ⟨i,x,y,e,rfl,rfl⟩ := h
  exact ⟨k,_,_,c.preserve _ _ F l e,t.later _ _ _ _ _ _,u.later _ _ _ _ _ _⟩

theorem meet {a b a' b'} (h : c.evaluate U t u a b) (k : c.evaluate U t u a' b') :
    ∃ r, c.sample t u a b r ∧ c.sample t u a' b' r := by
  obtain ⟨r,p⟩ := c.active U t u h
  obtain ⟨s,q⟩ := c.active U t u k
  obtain ⟨w,z,x,y⟩ := d.common r s p.choose q.choose
  exact ⟨w,c.stronger t u p z x,c.stronger t u q z y⟩


theorem injection (truth : c.Truth X Y U) (h : Enough S L) :
    Assemble.Injects t.carrier u.carrier (c.evaluate U t u) := by
  constructor
  · intro a
    constructor
    · intro p
      obtain ⟨r,v,x,rfl⟩ := t.covers a p
      obtain ⟨y,e⟩ := ((c.local_injection S L h F r).defined x).mp trivial
      exact ⟨_,c.entry U t u truth ⟨v,x,y,e,rfl,rfl⟩⟩
    rintro ⟨b,k⟩
    obtain ⟨r,v,x,_,_,rfl,_⟩ := c.active U t u k
    exact t.inside _ v x
  · intro a b k
    obtain ⟨r,v,_,y,_,_,rfl⟩ := c.active U t u k
    exact u.inside _ v y
  · intro a b b' k l
    obtain ⟨r,⟨v,x,y,e,rfl,rfl⟩,v',x',y',e',j,rfl⟩ := c.meet U t u k l
    have w := t.inj _ v j
    subst x'
    exact congrArg (u.val r v) ((c.local_injection S L h F r).function e e')
  · intro a a' b k l
    obtain ⟨r,⟨v,x,y,e,rfl,rfl⟩,v',x',y',e',rfl,j⟩ := c.meet U t u k l
    have w := u.inj _ v j
    subst y'
    exact congrArg (t.val r v) ((c.local_injection S L h F r).unique e e')

end Coding
end
end LocalClasses
#print axioms LocalClasses.Coding.injection
