import FJ.SetTheory.PartitionPrinciple.Forcing.Names.ParentName

/-! Compare the parent labels directly with a fixed fibre. Neither
direction uses a wellordering of the global labels or selects a class
representative. Only the two assignment truth tests are used. -/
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

variable {Z : Data J p q H κ M V A full} {X : Table J κ}
  {u : Ω} {d : Cone (Above q)} {a : Marked J κ}

namespace Data
variable (Z : Data J p q H κ M V A full)
    (sig : Readout H Ω I κ) (x : Supports p X)

abbrev items := Single.subset Z.pos.fix sig (x.up Z.over)

theorem flatItems (e : ∀ u, Z.window.low X (sig.bit u)) :
    Limited ((Z.items sig x).view Z.pos) Z.window.flat := by
  rintro u v ⟨i⟩
  have h := ((Z.items sig x).profile Z.pos u v i.val).mp i.property
  apply (h _ (Z.window.below _)).mpr
  have inside : J.has v.root.val i.val.val := i.val.property.1
  obtain ⟨b,k,t,w⟩ := i.val.property.2
  have l : q ≤ b.dia := k.symm ▸ v.root.over
  have n := e u b _ l t (k.symm ▸ inside) w
  have eq : (⟨b.dia,l⟩ : Above q) = v.root := Above.ext k
  rwa [eq] at n

abbrev book := (Z.items sig x).labels Z.pos

variable (c : Coding H Ω (Above q) M) (start : a.dia = p)

theorem compareParents (many : DiagramForcing.Ample κ M)
    (none : Avoids p X Z.far a.bits) (yes : a.bits.Dense (Witnessed X Z.near))
    (live : ∀ u, a.Live (sig.bit u))
    (find : ∀ u, a.bits.Meets (sig.bit u) (Witnessed X Z.near))
    (tests : ∀ u, Z.lower.tests (sig.bit u))
    (cover : ∀ i, ∃ r, d.seen r ∧ J.has r.val i)
    (toX : c.Truth (Arrays.parents Z).names (Z.book sig x).names
      ((Z.basis start).through sig))
    (toP : c.Truth (Z.book sig x).names (Arrays.parents Z).names
      ((Z.basis start).through sig)) :
    Certified c ((Z.basis start).through sig) ((Arrays.parents Z).realization u d)
      ((Z.book sig x).realization u d) Z.parents.parent (value (sig.bit u) d X) ∧
    Certified c ((Z.basis start).through sig) ((Z.book sig x).realization u d)
      ((Arrays.parents Z).realization u d) (value (sig.bit u) d X) Z.parents.parent := by
  have a₀ := Z.parents.actual Z.pos.fix u cover
  have b₀ := Single.subset_value Z.pos.fix sig (x.up Z.over) u cover
  have sufficient := Z.lower.available (sig:=sig) many Z.pos.fix Z.over x yes live find tests
  refine ⟨certify c _ _ _ a₀ b₀ toX (Single.on_parents Z.parents Z.pos.fix sufficient),
    certify c _ _ _ b₀ a₀ toP ?_⟩
  exact fits_side (Z.flatItems sig x (fun u => Z.low (none.none Z.above₂ (live u))))
    (Z.spread.horizontal Z.pos.fix)
end Data
end Ground
end
end DiagramForcing

#print axioms DiagramForcing.Ground.Data.compareParents
