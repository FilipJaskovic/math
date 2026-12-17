import FJ.SetTheory.PartitionPrinciple.Forcing.Queries.ParentQueries
import FJ.SetTheory.PartitionPrinciple.Forcing.Queries.ShortTrials

/-! Code packets from the union of the parents and the exterior children
back into that union, with one binary program for all translated arrays. -/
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

open Arrays Rows.Presentation Language

variable {Z : Data J p q H κ M V A full} {R : Rows J κ q} {a : Marked J κ}

open ArrayOrbit LabelQuery
namespace Arrays

def combined (Z : Data J p q H κ M V A full) (r : Above q) (i : I) :=
  inParents Z r i ∨ inOuter Z r i

def together (Z : Data J p q H κ M V A full) : Single J q H Ω :=
  (Z.parents.singles Z.pos.fix).either (Z.window.outside Z.pos.fix)

theorem combined_mono {r s : Above q} (h : r ≤ s) {i : I} (t : combined Z r i) :
    combined Z s i :=
  ((together (Ω:=I) Z).agree (u:=i) h (t.elim And.left And.left)).mp t

end Arrays

namespace Rules
variable [Cuts κ] (k : Rules Z) (R : Rows J κ q)
  {K E : Type 1} (pack : K → (E → M) → M)
  (inj : ∀ {a b x y}, pack a x = pack b y → a = b ∧ x = y)
  (e : a.dia = p)

def combinedBook := k.recipe.assign (tagged pack Z.pos (combined Z)) (allBook Z)
def goBoth := Program.clauses (k.combinedBook pack) (Z.basis e)
def bothLines := Fixing.translateLabels H (k.goBoth pack e)

def bothTests (P : Bits I κ → Prop) :=
  ArrayTest Z R P ∨ Program.required (H:=H) (k.combinedBook pack) (fun _ _ => True) P

theorem bothDense {P} (h : k.bothTests R pack P) (c : Bits I κ) : c.Dense P :=
  h.elim (fun z => arrayDense Z R z c) (fun z => Program.dense _ _ z c)

open DiagramStage.Construction CountableGround.Closure
theorem bothBound [Capacity M] (h : TestBudget Z R) (d : Size M K) (v : Size Nat E) :
    Small M (k.bothTests R pack) :=
  h.array.either (h.fromLabel k (h.tagged d v) h.union (fun _ => trivial))

def bothPower (o : ArrayOrbit Z R a) := (k.route o).phi
    ((Arrays.together Z).tagged Z.pos pack inj).names (top Z.parents Z.pos).names

include inj in
theorem collectBoth
    (gen : ∀ P, k.bothTests R pack P → ∃ d, d.Read F ∧ P d) (live : a.bits.Read F)
    (length : DiagramForcing.Ample κ κ)
    (many : DiagramForcing.Ample κ M) :
    Checked (Tokens.simple (packets K E (combined Z))) (Tokens.simple (combined Z))
      ((k.bothLines pack e).slice (fun c => c.val.Read F)) := by
  obtain ⟨o,h⟩ := ArrayOrbit.present (Z:=Z) (R:=R) e live
    (fun _ m => gen _ (.inl m)) length many
  let u : o.Member := ⟨F,h⟩
  have t : evaluated (Z.basis e) (fun d : ArrayOrbit Z R a => k.bothPower R pack inj d)
      (k.goBoth pack e) (fun _ _ => True) F := by
    apply Program.evaluate (k.combinedBook pack) (Z.basis e) _ o h (o.live _ h)
      (fun _ m => gen _ (.inr m))
    exact fun v r w _ i => (k.recipe_correct o v).assign_iff
      (ofTagged pack inj Z.pos (combined Z) (Arrays.together Z) v fun _ _ => Iff.rfl) (ofBoth Z v) r w i
  exact Arrays.toBoth (o.arrays.via e) (k.route o) pack inj _ Z u (Arrays.together Z)
    (o.read _ _ _ _ _ rfl (atLabels _ _ _ h t))

end Rules
end Ground
end
end DiagramForcing
