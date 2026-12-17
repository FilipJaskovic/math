import FJ.SetTheory.PartitionPrinciple.Forcing.ClassTables

/-! The dense Cohen sets needed to exhibit a member of a local class.
A test is the set of binary conditions carrying some witnessing diagram.
We prove density. Meeting the specified tests is a genericity hypothesis,
separate from all calculations of their forcing values. -/
namespace DiagramForcing
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open DiagramSelection

variable {D I G κ : Type 1} [Order D] [Group G] [Action G I] [Action G D] [OrderedAction G D]
variable {J : Ground D I G} {q : D}

structure Bits (I κ : Type 1) where
  bit : I → κ → Bool → Prop
  clear : ∀ {i k v w}, bit i k v → bit i k w → v = w
  thin : Thin bit

namespace Bits

def Extends (c d : Bits I κ) := ∀ i k b, c.bit i k b → d.bit i k b

def Read (F : I → κ → Bool) (c : Bits I κ) := ∀ i k b, c.bit i k b → F i k = b

def Dense (c : Bits I κ) (A : Bits I κ → Prop) :=
  ∀ d, c.Extends d → ∃ e, d.Extends e ∧ A e

def Meets (F : I → κ → Bool) (c : Bits I κ) (A : Bits I κ → Prop) :=
  c.Read F → c.Dense A → ∃ e, e.Read F ∧ A e

end Bits

namespace Marked

def bits (p : Marked J κ) : Bits I κ := ⟨p.bit,p.clear,p.thin⟩

end Marked

namespace Ground

def Wide (J : Ground D I G) (κ : Type 1) (full : D → Prop) :=
  ∀ (d : D) (c : Bits I κ) (i : Option I), ∃ t, d ≤ t ∧ full t ∧
    (∀ j k b, c.bit j k b → J.has t j) ∧ ∀ j, i = some j → J.has t j

variable {full : D → Prop}

theorem Wide.cover (a : Wide J κ full) (p : Marked J κ) {c : Bits I κ}
    (e : p.bits.Extends c) (i : Option I) :
    ∃ t : Marked J κ, p ≤ t ∧ full t.dia ∧ t.bits = c ∧ ∀ j, i = some j → J.has t.dia j := by
  obtain ⟨d,h,f,u,v⟩ := a p.dia c i
  let t : Marked J κ := ⟨d,c.bit,c.clear,fun k => u _ _ _ k,c.thin⟩
  exact ⟨t,⟨h,fun b => e _ _ _ b⟩,f,rfl,v⟩

namespace Rows

variable (R : Rows J κ q)

def Witness (d : D) (A : Table J κ) (t : Marked J κ) (i : I) :=
  d ≤ t.dia ∧ J.has t.dia i ∧ (R.domain i).holds t ∧ Equates t A (R.row i)

def Project (full : D → Prop) (p : Marked J κ) (A : Table J κ) (e : Bits I κ) :=
  ∃ t i, p ≤ t ∧ full t.dia ∧ t.bits = e ∧ R.Witness p.dia A t i

theorem projectsDensely (wide : Wide J κ full) {p : Marked J κ} {A : Table J κ}
    (h : (R.IsClass A).holds p) : p.bits.Dense (R.Project full p A) := by
  intro c pc
  obtain ⟨u,pu,_,uc,_⟩ := wide.cover p pc none
  obtain ⟨v,uv,i,l,e⟩ := h u pu
  obtain ⟨t,vt,f,tv,j⟩ := wide.cover v (c := v.bits) (fun _ _ _ a => a) (some i)
  have pt := trans pu (trans uv vt)
  refine ⟨t.bits,?_,t,i,pt,f,rfl,pt.dia,j i rfl,(R.domain i).stronger vt l,e.up vt⟩
  rw [tv,← uc]
  exact fun _ _ _ a => uv.data a

def Resolves (full : D → Prop) (F : I → κ → Bool) :=
  ∀ {A}, R.stock.allows A → ∀ p : Marked J κ, p.bits.Meets F (R.Project full p A)

theorem realize (wide : Wide J κ full) {F : I → κ → Bool} (generic : R.Resolves full F)
    {r : Above q} (a : R.Rep F r) :
    ∃ t i, full t.dia ∧ Marked.Live F t ∧ R.Witness r.val a.val t i := by
  obtain ⟨p,e,l,h⟩ := a.property.2.2
  obtain ⟨d,u,t,i,_,f,b,w⟩ := generic a.property.1 p l (R.projectsDensely wide h)
  rw [← b] at u
  exact ⟨t,i,f,u,e ▸ w⟩

end Rows
end Ground
end DiagramForcing

#print axioms DiagramForcing.Ground.Rows.projectsDensely
#print axioms DiagramForcing.Ground.Rows.realize
