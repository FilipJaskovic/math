import FJ.SetTheory.PartitionPrinciple.Forcing.SeedInterpretation
import FJ.SetTheory.PartitionPrinciple.Forcing.CheckedCases

/-!
The label map is available in the ordinary extension. It need not
belong to the symmetric model. We describe the value of the graph name
by evaluating its entries, then check its injectivity on actual labels.
-/
namespace Assemble

variable {I B : Type 1} (v : I → B → Prop)

def decode (x : I → Prop) (b : B) := ∃ i, x i ∧ v i b

def labelsOf (x : I → Prop) (r : I → I → Prop) (X : B → Prop) (R : B → B → Prop) :=
  Injects x X (fun i b => x i ∧ v i b) ∧
    (∀ b, X b → ∃ i, x i ∧ v i b) ∧
      ∀ i b, x i → v i b → r i = fun k => ∃ c, R b c ∧ v k c

def interpreted (j : (I → Prop) → I → Prop) (a : B → Prop) (b : B) :=
  ∃ u i, j u i ∧ decode v u = a ∧ v i b

variable {x : I → Prop} {r : I → I → Prop} {X : B → Prop} {R : B → B → Prop}

theorem labelsOf.rows (e : labelsOf v x r X R) (s : single v)
    (mem : ∀ b c, R b c → X c) {i b} (p : x i) (q : v i b) :
    decode v (r i) = R b := by
  rw [e.2.2 i b p q]
  funext c
  apply propext
  constructor
  · rintro ⟨k,⟨a,t,u⟩,w⟩
    cases s u w
    exact t
  intro t
  obtain ⟨j,_,h⟩ := e.2.1 c (mem _ _ t)
  exact ⟨j,⟨c,t,h⟩,h⟩

theorem labelsOf.admitted (e : labelsOf v x r X R) (s : single v)
    (mem : ∀ b c, R b c → X c) {u : I → Prop} (h : image x r u) :
    image X R (decode v u) ∧ u = fun k => ∃ c, decode v u c ∧ v k c := by
  obtain ⟨i,p,rfl⟩ := h
  obtain ⟨b,_,q⟩ := (e.1.defined i).mp p
  rw [labelsOf.rows v e s mem p q]
  exact ⟨⟨b,e.1.within ⟨p,q⟩,rfl⟩,e.2.2 i b p q⟩

theorem interpretedInjection (e : labelsOf v x r X R) (s : single v)
    (mem : ∀ b c, R b c → X c) {j} (t : Injects (image x r) x j) :
    Injects (image X R) X (interpreted v j) := by
  have good {a i} (h : j a i) :=
    labelsOf.admitted v e s mem ((t.defined a).mpr ⟨i,h⟩)
  constructor
  · intro a
    constructor
    · rintro ⟨b,p,rfl⟩
      obtain ⟨i,u,k⟩ := e.2.1 _ p
      obtain ⟨l,h⟩ := (t.defined _).mp ⟨i,u,rfl⟩
      obtain ⟨c,_,m⟩ := (e.1.defined _).mp (t.within h)
      exact ⟨c,r i,l,h,labelsOf.rows v e s mem u k,m⟩
    rintro ⟨_,u,_,h,rfl,_⟩
    exact (good h).1
  · rintro _ _ ⟨_,_,h,_,p⟩
    exact e.1.within ⟨t.within h,p⟩
  · rintro _ _ _ ⟨u,i,h,rfl,p⟩ ⟨w,k,g,a,q⟩
    have o : w = u := by
      calc
        w = _ := (good g).2
        _ = u := by rw [a]; exact (good h).2.symm
    subst w
    cases t.function h g
    exact s p q
  rintro _ _ _ ⟨u,i,h,rfl,p⟩ ⟨w,k,g,rfl,q⟩
  cases e.1.unique ⟨t.within h,p⟩ ⟨t.within g,q⟩
  exact congrArg (decode v) (t.unique h g)

end Assemble


namespace Assemble
variable {I B A : Type 1} {X : B → Prop} {R : B → B → Prop}
  (label : I → A) (b : B → A)

def relation (i : I) (z : B) := label i = b z

theorem relation.single (h : Function.Injective b) : Assemble.single (relation label b) :=
  fun u v => h (u.symm.trans v)

theorem readsRows (l : Function.Injective label) (h : Function.Injective b)
    (covers : ∀ z, ∃ i, label i = b z) {x : I → Prop} {r : I → I → Prop}
    (domain : ∀ i, x i ↔ ∃ z, X z ∧ label i = b z)
    (classes : ∀ i z, x i → label i = b z → ∀ j, r i j ↔ ∃ t, R z t ∧ label j = b t) :
    labelsOf (relation label b) x r X R := by
  refine ⟨⟨?_,?_,fun u w => h (u.2.symm.trans w.2),
    fun u w => l (u.2.trans w.2.symm)⟩,?_,?_⟩
  · intro i
    constructor
    · intro e
      obtain ⟨z,_,k⟩ := (domain i).mp e
      exact ⟨z,e,k⟩
    exact fun ⟨_,e,_⟩ => e
  · rintro i z ⟨e,p⟩
    obtain ⟨y,v,u⟩ := (domain i).mp e
    exact h (u.symm.trans p) ▸ v
  · intro z v
    obtain ⟨i,g⟩ := covers z
    exact ⟨i,(domain i).mpr ⟨z,v,g⟩,g⟩
  exact fun i z e p => funext fun j => propext (classes i z e p j)

end Assemble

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

namespace Rows
open Assemble
variable {B A₀ : Type 1} (L : I → A₀) (incl : B → A₀)
  {d : Cone (Above q)} (R : Rows J κ q)
  {X : B → Prop} {equiv : B → B → Prop}

theorem onValues (lh : Function.Injective L) (h : Function.Injective incl)
    (all : ∀ z, ∃ i, L i = incl z)
    (dom : ∀ i, value F d R.domain i ↔ ∃ z, X z ∧ L i = incl z)
    (rel : ∀ i z, value F d R.domain i → L i = incl z →
      ∀ j, value F d (R.row i) j ↔ ∃ t, equiv z t ∧ L j = incl t)
    (mem : ∀ b c, equiv b c → X c) {j}
    (t : Injects (R.image F d) (value F d R.domain) j) :
    Injects (Assemble.image X equiv) X (interpreted (relation L incl) j) :=
  interpretedInjection (relation L incl)
    (readsRows L incl lh h all (r:=fun i => value F d (R.row i)) dom rel)
    (relation.single L incl h) mem t

end Rows
end Ground
end
end DiagramForcing

#print axioms DiagramForcing.Ground.Rows.onValues
