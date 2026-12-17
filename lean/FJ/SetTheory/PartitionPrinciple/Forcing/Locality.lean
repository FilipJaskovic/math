import FJ.SetTheory.PartitionPrinciple.Forcing.ForcingValues

/-!
A diagram condition consists of its placement and some binary entries.
We work on the dense suborder where all entries are on the placement.
A face of t contains the full restriction of t's entries to that face. The two
amalgamation axioms below are only for exact intersections, with matching entries.
-/
namespace DiagramForcing
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open DiagramSelection

variable {P I G : Type 1} [Order P] [Group G] [Action G I] [Action G P] [OrderedAction G P]

structure Sites (P I : Type 1) [Order P] where
  has : P → I → Prop
  mono : ∀ {p q}, p ≤ q → ∀ {i}, has p i → has q i

namespace Sites

omit [Action G P] [OrderedAction G P] in
section

variable (J : Sites P I)

def Fix (r : P) (g : G) := ∀ i, J.has r i → g • i = i
def Separated (r p q : P) := ∀ i, J.has p i → J.has q i → J.has r i

theorem Fix.id (r : P) : J.Fix r (1 : G) := fun _ _ => Action.ident _

variable {J} {r p q : P} {g h : G}

theorem Fix.under (k : J.Fix p g) (u : r ≤ p) : J.Fix r g :=
  fun i hi => k i (J.mono u hi)

theorem Fix.mul (k : J.Fix r g) (l : J.Fix r h) : J.Fix r (g*h) :=
  fun i hi => by rw [Action.compose,l i hi,k i hi]

theorem Fix.inv (k : J.Fix r g) : J.Fix r (Inv.inv g) :=
  fun i hi => by simpa only [k i hi] using cancelAct g i

theorem Separated.symm (h : J.Separated r p q) : J.Separated r q p :=
  fun i e d => h i d e

theorem Separated.shrink {p' q' : P} (h : J.Separated r p q) (le : p' ≤ p) (le' : q' ≤ q) :
    J.Separated r p' q' :=
  fun i e d => h i (J.mono le e) (J.mono le' d)

end
end Sites

/-- The fixed set is the union of two given placements. Thus even
in the first extension we only need to move ground diagrams over ground
parts. Patching concerns two diagrams disjoint off a common root. -/
def Sites.Spare (J : Sites P I) (G : Type 1) [Group G] [Action G P] [Action G I] :=
  ∀ t x y s r, (∀ i, J.has s i ∨ J.has r i → J.has t i) →
    ∃ g : G, (∀ i, J.has s i ∨ J.has r i → g • i = i) ∧
      ∀ i, J.has (g • t) i → (J.has x i ∨ J.has y i) → J.has s i ∨ J.has r i

def Sites.Patch (J : Sites P I) (G : Type 1) [Group G] [Action G P] [Action G I] :=
  ∀ {p s r : P} {a b : G}, J.Fix p a → J.Fix p b →
    J.Separated p s r → J.Separated p (a • s) (b • r) →
    ∃ g : G, (∀ i, J.has s i → g • i = a • i) ∧ (∀ i, J.has r i → g • i = b • i)

structure Space (P I G : Type 1) [Order P] [Group G] [Action G I] [Action G P]
    [OrderedAction G P] extends Sites P I where
  moved : ∀ g : G, ∀ p i, has (g • p) (g • i) ↔ has p i
  rigidity : ∀ g : G, ∀ p, toSites.Fix p g → g • p = p
  spare : toSites.Spare G
  patch : toSites.Patch G
  face : P → P → Prop
  face_le : ∀ {p t}, face p t → p ≤ t
  face_move : ∀ {p t}, face p t → ∀ g : G, face (g • p) (g • t)
  two : ∀ {p x y}, face p x → p ≤ y → toSites.Separated p x y →
    ∃ w, x ≤ w ∧ y ≤ w
  three : ∀ {x y z p s t}, face p y → p ≤ x → toSites.Separated p y x →
    face s z → s ≤ x → toSites.Separated s z x →
    face t y → t ≤ z → toSites.Separated t y z → ∃ w, x ≤ w ∧ y ≤ w ∧ z ≤ w
  cut : P → P → P
  cut_base : ∀ {p t}, p ≤ t → p ≤ cut t p
  cut_face : ∀ {p t}, p ≤ t → face (cut t p) t
  cut_chain : ∀ {p s t}, p ≤ s → s ≤ t → face (cut t p) (cut t s)
  cut_sites : ∀ {p t}, p ≤ t → ∀ i, has (cut t p) i → has p i

namespace Space

variable (S : Space P I G) {p q r s t x : P} {a b g : G}

def Supports (p : P) (A : Code P I) := ∀ g : G, S.Fix p g → send g A = A
def Invariant (p : P) (A : Value P) := ∀ g : G, S.Fix p g → ∀ t, A.holds t → A.holds (g • t)

theorem ontoSites (g : G) (t : P) {i : I} (h : S.has (g • t) i) :
    ∃ j, S.has t j ∧ g • j = i := by
  refine ⟨Inv.inv g • i,?_,undoAct g i⟩
  exact (S.moved g t _).mp (by rwa [undoAct])

theorem moveBy (e : ∀ i, S.has t i → a • i = b • i) : a • t = b • t := by
  have k : S.Fix t (Inv.inv b * a) := by
    intro i u
    rw [Action.compose,e i u,cancelAct]
  apply actInjective (Inv.inv b)
  rw [← Action.compose,S.rigidity _ _ k,cancelAct]

theorem moveCode {A : Code P I} (h : S.Supports t A)
    (e : ∀ i, S.has t i → a • i = b • i) : send a A = send b A := by
  have k : S.Fix t (Inv.inv b * a) := by
    intro i u
    rw [Action.compose,e i u,cancelAct]
  have u := congrArg (send b) (h _ k)
  rwa [← sendMul, shift] at u

theorem fresh (h : p ≤ t) (x : P) : ∃ g : G, S.Fix p g ∧ S.Separated p (g • t) x :=
  let ⟨g,k,e⟩ := S.spare t x x p p (fun _ w => S.mono h (w.elim id id))
  ⟨g,fun i l => k i (.inl l),fun i u v => (e i u (.inl v)).elim id id⟩

theorem copy (h : S.face p t) (le : p ≤ x) :
    ∃ (g : G) (w : P), S.Fix p g ∧ S.Separated p (g • t) x ∧ x ≤ w ∧ g • t ≤ w := by
  obtain ⟨g,k,e⟩ := S.fresh (S.face_le h) x
  have f := S.face_move h g
  rw [S.rigidity _ _ k] at f
  obtain ⟨w,u,v⟩ := S.two f le e
  exact ⟨g,w,k,e,v,u⟩

theorem decide {A : Value P} (u : p ≤ t) (supp : S.Invariant p A)
    (yes : A.holds t) : A.holds (S.cut t p) := by
  apply A.regular
  intro x h
  obtain ⟨g,w,k,_,xw,gw⟩ := S.copy (S.cut_face u) h
  exact ⟨w,xw,A.stronger gw (supp g (k.under (S.cut_base u)) _ yes)⟩

theorem equalSupported {A B : Code P I} (h : S.Supports p A) (k : S.Supports p B) :
    S.Invariant p (equals A B) := by
  intro g e t d
  have a := Equates.move g (a := A) (b := B) d
  rwa [h _ e,k _ e] at a

end Space
end DiagramForcing

#print axioms DiagramForcing.Space.decide
