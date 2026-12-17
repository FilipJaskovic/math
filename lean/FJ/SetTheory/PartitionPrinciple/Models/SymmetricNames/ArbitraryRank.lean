import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.InvariantLists

/-! A single hereditarily symmetric name for the list of partial
graphs covering a name of arbitrary rank. Each covering test is
dense in the diagram order. Neither injectivity of the binary array
nor meeting these tests is needed until interpretation. -/

namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable {M N κ : Type 1} [Index M] [Capacity M]


open SymmetricTree Tree
namespace Setup
variable {S : Setup M N} {C : Type 1} [Action (permutations N) C]

open SymmetricTree.Name ProductName Seed
variable {ι : Type 1} {x : ι → Name (S.Forcing κ)} (A : Dictionary)
  {F : labels N → κ → Bool} {d : Cone S.conditions}


def isChild (A : Dictionary) (F : labels N → κ → Bool) (b : Pure) :=
  ∃ i, i.1 = false ∧ b ≈ₜ A.pure (L κ) (reads F i)

structure PartialList (A : Dictionary) (E : Type 1)
    (X : Pure) (B : Pure → Prop) (s : Pure) : Prop where
  within : ∀ e : E, ∀ b z, SymmetricTree.hit A s e b z → B b
  function : ∀ e : E, ∀ b c y z, b ≈ₜ c → SymmetricTree.hit A s e b y →
    SymmetricTree.hit A s e c z → y ≈ₜ z
  covers : ∀ z, Tree.Member z X → ∃ (e : E) (b : Pure), SymmetricTree.hit A s e b z

namespace Page
variable (e : Page x)

omit [Capacity M] in
theorem within {b z : Pure} (h : SymmetricTree.hit A (val (on F d) (register A x)) e b z) :
    isChild A F b := by
  obtain ⟨g,_,k,_⟩ := (e.lookup A _ _).mp h
  exact ⟨_,(e.child g).1,k⟩

omit [Capacity M] in
theorem functional (fi : Function.Injective F) {b c y z : Pure} (bc : b ≈ₜ c)
    (h : SymmetricTree.hit A (val (on F d) (register A x)) e b y)
    (k : SymmetricTree.hit A (val (on F d) (register A x)) e c z) :
    y ≈ₜ z := by
  obtain ⟨g,r,u,v⟩ := (e.lookup A _ _).mp h
  obtain ⟨l,s,a,w⟩ := (e.lookup A _ _).mp k
  obtain ⟨t,_,p,q⟩ := d.common _ _ r s
  have j := ProductName.injective fi (A.faithful (L κ) (u.symm.trans (bc.trans a)))
  exact v.trans ((val_respects (e.same_output p q j)).trans w.symm)

def occurs (x : ι → Name (S.Forcing κ)) (i : ι) (p : S.conditions) :=
  ∃ e : Page x, e.member = i ∧ e.place = p

theorem dense (h : ∀ i, symmetric M (N:=N) (x i)) (i : ι) (p : S.conditions) :
    ∃ t, p ≤ t ∧ occurs x i t := by
  obtain ⟨U,s,k⟩ := fixed_of (h i)
  obtain ⟨t,v,u,c⟩ := S.extend p s
  obtain ⟨j,m,_⟩ := marked u
  exact ⟨t,v,⟨i,t,j,m,fun g a => k g (fun i b => a i (c i b))⟩,rfl,rfl⟩

omit [Capacity M] in
theorem evaluated (fi : Function.Injective F)
    (meets : ∀ i, ∃ p, d.seen p ∧ occurs x i p)
    (guards : ι → Option (S.Forcing κ)) :
    PartialList A (Page x) (val (on F d) (node ι guards x))
      (isChild A F) (val (on F d) (register A x)) where
  within e _ _ := e.within A
  function e _ _ _ _ := e.functional A fi
  covers := by
    rintro z ⟨⟨i,_⟩,k⟩
    obtain ⟨p,h,e,rfl,rfl⟩ := meets i
    refine ⟨e,_,(e.lookup A _ _).mpr ⟨1,?_,Eqv.refl _,?_⟩⟩
    · rwa [Action.ident]
    rw [move_one]
    exact k

end Page

theorem arbitrary (X : Name (S.Forcing κ)) (hs : symmetric M (N:=N) X) :
    ∃ (E U : Type 1) (n : Name (S.Forcing κ)) (test : U → S.conditions → Prop),
    symmetric M (N:=N) n ∧ (∀ i p, ∃ t, p ≤ t ∧ test i t) ∧
      ∀ (F : labels N → κ → Bool) (d : Cone S.conditions), Function.Injective F →
        (∀ i, ∃ p, d.seen p ∧ test i p) →
        PartialList A E (val (on F d) X) (isChild A F) (val (on F d) n) := by
  cases X with
  | node η guards children =>
    exact ⟨Page children,η,Page.register A children,Page.occurs children,
      Page.register_sym A hs.2,Page.dense hs.2,
      fun _ _ f v => Page.evaluated A f v guards⟩

end Setup
end
end DiagramStage.Construction

open DiagramStage.Construction.Setup
#print axioms Page.dense
#print axioms Page.evaluated
#print axioms arbitrary
