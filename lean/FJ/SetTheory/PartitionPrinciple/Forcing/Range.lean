import FJ.SetTheory.PartitionPrinciple.Forcing.GroundBits

/-! Range of a partial function with a fixed support. The inputs
have a fixed ground tag and a tuple of indices. Copy a decision
fixing its input and its support. Functionality forces the output
index to lie in any such common face. -/
namespace DiagramForcing
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open DiagramSelection

variable {D I G K L κ : Type 1} [Order D] [Group G] [Action G I] [Action G D]
    [OrderedAction G D] {J : Ground D I G} {p t : Marked J κ}

structure MapTable (p : Marked J κ) (K L : Type 1) where
  value : Marked J κ → K → (L → I) → I → Prop
  up : ∀ {q r k x i}, q ≤ r → value q k x i → value r k x i
  single : ∀ {q k x i j}, p ≤ q → value q k x i → value q k x j → i = j
  move : ∀ g : G, J.Fix p.dia g → ∀ {q k x i}, value q k x i →
    value (g • q) k (fun l => g • x l) (g • i)

namespace MapTable
variable (R : MapTable p K L) {x : L → I} {k : K} {i : I}

theorem fixes {s : D} (t0 : p ≤ t) (a : p.dia ≤ s) (b : s ≤ t.dia)
    (c : ∀ l, J.has s (x l)) (d : J.has t.dia i) (h : R.value t k x i) :
    J.has s i := by
  let s' := Marked.restrict t (Marked.bare J κ s)
  have e : p ≤ s' := ⟨a,fun u => ⟨J.mono a (p.covered u),t0.data u⟩⟩
  have m : Marked.Face s' t := Marked.restrict_face (p:=Marked.bare J κ s)
    ⟨b,fun h => h.elim⟩
  obtain ⟨g,w,f,z,u,v⟩ := (Marked.space J κ).copy (p:=s') (t:=t) m m.le
  have r := R.move g (f.under e) h
  have q : (fun l => g • x l) = x := funext fun l => f _ (c l)
  rw [q] at r
  have fixed := R.single (trans t0 u) (R.up u h) (R.up v r)
  have l := ((Marked.space J κ).moved g t i).mpr d
  rw [←fixed] at l
  exact z i l d

theorem noArgs (R : MapTable p K PEmpty.{2}) {x : PEmpty.{2} → I} (a : p ≤ t)
    (d : J.has t.dia i) (h : R.value t k x i) : J.has p.dia i :=
  R.fixes a Order.rfl a.dia (fun l => l.elim) d h

end MapTable
end DiagramForcing
#print axioms DiagramForcing.MapTable.fixes
