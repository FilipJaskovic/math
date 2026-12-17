import FJ.SetTheory.PartitionPrinciple.Forcing.LocalInjections
import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.RowTests

/-!
The data used for quotient reversal that can be fixed before Cohen
forcing. In particular "near" and "far" refer only to old placements
and the labels on them. The two tests relating them to the vertical
restriction require no families of new placements.
-/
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

structure Data (J : Ground D I G) (p q : D) (H κ M V A : Type 1) (full : D → Prop)
    [Group H] [Action H I] [Action H (Above q)] [OrderedAction H (Above q)] where
  over : p ≤ q
  pos : Positions J q H M
  chart : Chart J full V A
  natural : chart.Natural
  wide : J.Wide κ full
  pack : A × V × Bits V κ → M
  inj : Function.Injective pack
  paths : Routes.Fixed H (Above q) I
  encoder : Encoder M
  window : Window J q H
  parents : Parents window
  spread : Spread parents M
  near : D → I → Prop
  far : D → I → Prop
  lower : Choices J p M M window.flat near
  upper : Choices J p M M (fun v => ¬window.flat v) far
  above₁ : ∀ t i, near t i → p ≤ t
  above₂ : ∀ t i, far t i → p ≤ t
  retained : ∀ r : Above q, ∀ t i, r.val ≤ t → full t → J.has r.val i →
    ¬J.has (window.part r).val i → far t i
  classify : ∀ t i, q ≤ t → full t → J.has t i → ¬parents.parent i → ¬J.has p i →
    near t i ∨ far t i

namespace Data
variable (Z : Data J p q H κ M V A full)

def choice (c : Bits I κ) (X : Table J κ) :=
  (Avoids p X Z.far c ∧ Avoids p X Z.near c) ∨
  (Avoids p X Z.far c ∧ c.Dense (Witnessed X Z.near)) ∨
  c.Dense (Witnessed X Z.far)

theorem low {X : Table J κ} (h : ¬Example X Z.far F) :
    Z.window.low X F := by
  intro m i e l y w
  apply Classical.byContradiction
  intro no
  obtain ⟨v,k,u,t,_⟩ := Z.wide.cover m (c:=m.bits) (fun _ _ _ a => a) none
  have a : v.bits.Read F := t.symm ▸ (show m.bits.Read F from l)
  exact h ⟨v,i,Z.retained ⟨_,e⟩ _ i k.dia u y no,a,(X i).stronger k w⟩

def allChildren (X : Table J κ) :=
  ∀ i m, (X i).holds m → ¬ Z.parents.parent i

theorem inside {X : Table J κ} (c : Z.allChildren X) (h : ¬Example X Z.far F)
    (z : ¬Example X Z.near F) (d : Cone (Above q)) (i : I)
    (w : value F d X i) : J.has p i := by
  obtain ⟨r,_,m,e,l,a⟩ := w
  obtain ⟨t,v,k,u,y⟩ := Z.wide.cover m (c:=m.bits) (fun _ _ _ a => a) (some i)
  have qt : q ≤ t.dia := Order.trans r.over (e ▸ v.dia)
  have live : t.bits.Read F := u.symm ▸ (show m.bits.Read F from l)
  have x := (X i).stronger v a
  apply Classical.byContradiction
  intro n
  rcases Z.classify t.dia i qt k (y i rfl) (c i t x) n with e|e
  · exact z ⟨t,i,e,live,x⟩
  exact h ⟨t,i,e,live,x⟩

end Data
end Ground
end
end DiagramForcing
#print axioms DiagramForcing.Ground.Data.low
#print axioms DiagramForcing.Ground.Data.inside
