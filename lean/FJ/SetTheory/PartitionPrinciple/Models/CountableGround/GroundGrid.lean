import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.ChooseFilters

/-! Original product indices. The basis uses only old marked
conditions and the bit conditions are listed by their own index K.
In particular K need not enumerate all partial functions in the
surrounding universe. -/
namespace CountableGround
open DiagramForcing LocalClasses
open LiftedProbe (Order)
open HorizontalSuffix (Thin)
noncomputable section
variable {D I κ P K : Type 1}

open ProductName SymmetricTree
variable [Order D] [Order P]

def fits (a b : Bits I κ) :=
  ∀ i j x y, a.bit i j x → b.bit i j y → x = y

structure Grid (D I κ P K : Type 1) [Order D] [Order P] where
  bit : K → Bits I κ
  mark : P → Node D I κ
  initialD : D
  initialK : K
  old : ∀ p, ∃ k, bit k = (mark p).bits
  order : ∀ {p q}, mark p ≤ mark q ↔ p ≤ q
  wide : ∀ k s, ∃ p, Node.mk (bit k) s ≤ mark p
  compatible : ∀ k l, fits (bit k) (bit l) → ∃ j, grows bit k j ∧ grows bit l j
  merge : ∀ p q t, (mark p).dia ≤ t → (mark q).dia ≤ t →
    fits (mark p).bits (mark q).bits →
    ∃ r, p ≤ r ∧ q ≤ r ∧ (mark r).dia = t ∧
      ∀ i j v, (mark r).bits.bit i j v → (mark p).bits.bit i j v ∨ (mark q).bits.bit i j v

namespace Grid
variable {Z : Grid D I κ P K} {d : Cone D} {F : I → κ → Bool}

def basis (Z : Grid D I κ P K) : Basis P (Node D I κ) where
  above p c := c ≤ Z.mark p
  mono h a := Order.trans a (Z.order.mpr h)

theorem agrees {a b : Bits I κ} (u : a.Read F) (v : b.Read F) : fits a b :=
  fun i j x y h k => (u i j x h).symm.trans (v i j y k)

def cone (Z : Grid D I κ P K) (F : I → κ → Bool) (d : Cone D) : Cone P where
  seen p := on F d (Z.mark p)
  common := by
    rintro p q ⟨u,h⟩ ⟨v,k⟩
    obtain ⟨t,s,a,b⟩ := d.common _ _ h k
    obtain ⟨r,l,w,e,m⟩ := Z.merge p q t a b (agrees u v)
    exact ⟨r,⟨fun i j x f => (m i j x f).elim (u i j x) (v i j x),e.symm ▸ s⟩,l,w⟩

def oldGuard (Z : Grid D I κ P K) (c : Node D I κ) := ∃ k, Z.bit k = c.bits

theorem joint {p : P} {c : Node D I κ} (a : Z.oldGuard c)
    (u : on F d c) (v : (Z.cone F d).seen p) :
    ∃ r, p ≤ r ∧ Z.basis.above r c := by
  obtain ⟨k,l⟩ := a
  obtain ⟨n,h⟩ := Z.old p
  obtain ⟨t,_,o,b⟩ := d.common _ _ u.2 v.2
  obtain ⟨s,e,f⟩ := Z.compatible k n (by rw [l,h]; exact agrees u.1 v.1)
  obtain ⟨r,y⟩ := Z.wide s t
  unfold grows at e f
  rw [l] at e
  rw [h] at f
  exact ⟨r,Z.order.mp ⟨f.next y.bits,Order.trans b y.dia⟩,e.next y.bits,Order.trans o y.dia⟩
end Grid
end
end CountableGround

#print axioms CountableGround.Grid.joint
