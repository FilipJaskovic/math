import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.GroundGraph

/-!
Once the array is fixed, keep just relations on tokens and ground
placements. Correctness of those relations involves only bounded tests.
The second forcing need not preserve cardinals, the set of all ideals,
or any enumeration used to arrange the tokens.
-/
namespace LocalClasses
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open DiagramSelection DiagramForcing
noncomputable section

variable {D G M Ω : Type 1} [Order D] [Group G] [Action G D] [OrderedAction G D]

variable {W Z A B : Type 1}

/-- The last argument of 'same' is the placement at which the two
tokens from possibly different placements are compared. -/
structure Tokens (D W : Type 1) where
  live : D → W → Prop
  same : D → W → D → W → D → Prop

structure Checked (X : Tokens D W) (Y : Tokens D Z) (E : D → W → Z → Prop) : Prop where
  appears : ∀ r w, X.live r w → ∃ z, E r w z
  names : ∀ {r w z}, E r w z → X.live r w ∧ Y.live r z
  compare : ∀ {r s w z w' z' t}, E r w z → E s w' z' → r ≤ t → s ≤ t →
    (X.same r w s w' t ↔ Y.same r z s z' t)

/-- What a directed filter must ensure about the token values. -/
structure Interprets (X : Tokens D W) (d : Cone D) (A : Type 1) where
  carrier : A → Prop
  look : W → A
  sound : ∀ {r w}, d.seen r → X.live r w → carrier (look w)
  complete : ∀ a, carrier a → ∃ r w, d.seen r ∧ X.live r w ∧ look w = a
  equates : ∀ {r s w w' t}, d.seen r → d.seen s → d.seen t →
    X.live r w → X.live s w' → r ≤ t → s ≤ t →
    (X.same r w s w' t ↔ look w = look w')

namespace Checked
variable {X : Tokens D W} {Y : Tokens D Z} {d : Cone D}
  (E : D → W → Z → Prop) (x : Interprets X d A) (y : Interprets Y d B)

def value (a : A) (b : B) :=
  ∃ r w z, d.seen r ∧ E r w z ∧ x.look w = a ∧ y.look z = b

theorem align (p : Checked X Y E) {r s w z w' z'}
    (a : d.seen r) (b : d.seen s) (h : E r w z) (k : E s w' z') :
    x.look w = x.look w' ↔ y.look z = y.look z' := by
  obtain ⟨t,c,l,m⟩ := d.common _ _ a b
  rw [← x.equates a b c (p.names h).1 (p.names k).1 l m,
      ← y.equates a b c (p.names h).2 (p.names k).2 l m]
  exact p.compare h k l m

theorem injects (p : Checked X Y E) : Assemble.Injects x.carrier y.carrier (value E x y) := by
  constructor
  · intro a
    constructor
    · intro h
      obtain ⟨r,w,s,l,rfl⟩ := x.complete a h
      obtain ⟨z,k⟩ := p.appears _ _ l
      exact ⟨_,r,w,z,s,k,rfl,rfl⟩
    rintro ⟨_,r,w,z,s,k,rfl,_⟩
    exact x.sound s (p.names k).1
  · rintro _ _ ⟨_,_,_,s,k,_,rfl⟩
    exact y.sound s (p.names k).2
  · rintro _ _ _ ⟨_,_,_,s,k,rfl,rfl⟩ ⟨_,_,_,t,h,e,rfl⟩
    exact (align E x y p s t k h).mp e.symm
  · rintro _ _ _ ⟨_,_,_,s,k,rfl,rfl⟩ ⟨_,_,_,t,h,rfl,e⟩
    exact (align E x y p s t k h).mpr e.symm
end Checked


variable [Action G Ω] {S L : Display G Ω D M} {P : Type 1} [Action G P]
  {F : Ω} {d : Cone D}

namespace Names
variable (X : Names S W)

def tokens (F : Ω) : Tokens D W where
  live r w := ∃ x, X.means F r w x
  same r w s z t :=
    ∃ (l : r ≤ t) (m : s ≤ t), ∃ x y,
      X.means F r w x ∧ X.means F s z y ∧
      (S.localAt F).inc l x = (S.localAt F).inc m y

def Unambiguous :=
  ∀ {F r w x y}, X.means F r w x → X.means F r w y → x = y

theorem relates (h : X.Unambiguous) {r s t w z x y}
    (a : X.means F r w x) (b : X.means F s z y) (l : r ≤ t) (m : s ≤ t) :
    (X.tokens F).same r w s z t ↔ (S.localAt F).inc l x = (S.localAt F).inc m y := by
  constructor
  · rintro ⟨_,_,u,v,e,f,j⟩
    rwa [h e a,h f b] at j
  exact fun j => ⟨l,m,x,y,a,b,j⟩
end Names

namespace Coding

variable (c : Coding G Ω D M) (X : Names S W) (Y : Names L Z) (U : Through G Ω P)
    (R : Clauses P D W Z)

/-- Keep the entries whose binary condition is present. -/
def atArray (F : Ω) (r : D) (w : W) (z : Z) :=
  ∃ p, U.has F p ∧ hull X Y R p r w z

theorem atArray_iff (h : c.Reads X Y U R) (F r w z) :
    atArray X Y U R F r w z ↔ c.phi X Y F r w z := by
  constructor
  · rintro ⟨p,t,k⟩
    exact c.safe X Y U R h k _ t
  intro a
  obtain ⟨p,k,b⟩ := (h _ _ _ _).mp a
  exact ⟨p,k,.base b⟩

theorem checkPhi (a : X.Unambiguous) (b : Y.Unambiguous)
    (ok : Enough S L) (F : Ω) :
    Checked (X.tokens F) (Y.tokens F) (c.phi X Y F) := by
  constructor
  · rintro r w ⟨x,t⟩
    obtain ⟨y,j⟩ := ((c.local_injection S L ok F r).defined x).mp trivial
    obtain ⟨z,e⟩ := Y.enough F r y
    exact ⟨z,x,y,t,e,j⟩
  · intro r w z e
    obtain ⟨x,y,t,u,_⟩ := e
    exact ⟨⟨x,t⟩,⟨y,u⟩⟩
  intro r s w z w' z' t e f l m
  obtain ⟨x,y,tx,ty,g⟩ := e
  obtain ⟨u,v,tu,tv,k⟩ := f
  rw [X.relates a tx tu l m,Y.relates b ty tv l m]
  have h₁ := c.preserve S L F l g
  have h₂ := c.preserve S L F m k
  have j := c.local_injection S L ok F t
  constructor
  · intro eq
    rw [eq] at h₁
    exact j.function h₁ h₂
  intro eq
  rw [eq] at h₁
  exact j.unique h₁ h₂

theorem freeze (h : c.Reads X Y U R) (F : Ω)
    (a : Checked (X.tokens F) (Y.tokens F) (c.phi X Y F)) :
    Checked (X.tokens F) (Y.tokens F) (atArray X Y U R F) := by
  have e : atArray X Y U R F = c.phi X Y F :=
    funext fun r => funext fun w => funext fun z => propext (c.atArray_iff X Y U R h F r w z)
  rwa [e]

end Coding


def Realization.interpret {X : Names S W} (u : Realization X F d A) :
    Interprets (X.tokens F) d A where
  carrier := u.carrier
  look := u.name
  sound := by
    rintro r w h ⟨x,e⟩
    rw [← u.agrees _ h _ _ e]
    exact u.inside _ _ _
  complete := by
    intro a e
    obtain ⟨r,h,x,rfl⟩ := u.covers a e
    obtain ⟨w,k⟩ := X.enough F r x
    exact ⟨r,w,h,⟨x,k⟩,(u.agrees _ h _ _ k).symm⟩
  equates := by
    rintro r s w z t a b e ⟨x,g⟩ ⟨y,k⟩ l m
    constructor
    · rintro ⟨l',m',v,v',p,q,f⟩
      have same := congrArg (u.val t e) f
      rwa [u.later _ _ a e l',u.later _ _ b e m',
           u.agrees _ a _ _ p,u.agrees _ b _ _ q] at same
    intro same
    refine ⟨l,m,x,y,g,k,u.inj _ e ?_⟩
    rwa [u.later _ _ a e l,u.later _ _ b e m,
         u.agrees _ a _ _ g,u.agrees _ b _ _ k]

end
end LocalClasses
#print axioms LocalClasses.Checked.injects
#print axioms LocalClasses.Coding.checkPhi
#print axioms LocalClasses.Coding.freeze
#print axioms LocalClasses.Realization.interpret
