import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.InventoryBinary

/-! If the outer window is empty, the first comparison needs only its two small graphs. -/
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


def LowCases {D I W : Type 1} [Order D] (L : Language D I W)
    (small : I → Prop) (P : D → I → Prop) (c : Four D I W) :=
  (∀ r i, L.domain r i → small i) ∨
  (Checked L.tokens (Tokens.simple P) c.lowOut ∧
    Checked (Tokens.simple P) (Tokens.simple L.domain) c.lowIn)

namespace Arrays
variable {P : Type 1} [Action H P] (g : Through H Ω P) (U : Arrays Z R a Ω)
  (T : R.Presentation U.sig M V A full)
  (c : Coding H Ω (Above q) M) (dbl : Double M)
  (s : Grounds P (Above q) (Table J κ) I)

theorem simple (faith : ∀ x y : G, (∀ i : I, x • i = y • i) → x = y)
    (u : Ω) (k : R.checks (U.bit u)) (h : Z.allChildren R.domain)
    (base : Supports p R.domain) (split : Z.choice a.bits R.domain)
    (empty : ∀ t i, ¬Z.far t i)
    (r : U.Readings g T c dbl s) :
    LowCases (R.language T.wide (T.resolves u) k) (J.has p) (inParents Z)
      (atFirst (T.group.orbitLists R.stock s) (g.has u)) := by
  rw [opened g U T dbl s faith]
  rcases split with ⟨x,y⟩|⟨x,y⟩|y
  · left
    intro t i m
    let d : Cone (Above q) := ⟨fun v => v = t,by
      rintro _ _ rfl rfl; exact ⟨_,rfl,Order.rfl,Order.rfl⟩⟩
    exact Z.inside h (x.none Z.above₂ (U.live u)) (y.none Z.above₁ (U.live u))
      d i ⟨t,rfl,m.2⟩
  · right
    have l := Z.spread.restricted Z.pos Z.pos.fix T
      (fun t => Z.low (x.none Z.above₂ (U.live t)))
    have w := Z.lower.available (sig:=U.sig.toReadout) U.many Z.pos.fix Z.over base y U.live
      U.findNear U.copyNear
    have a₁ := c.checkPhi _ _ T.unambiguous (parents Z).unambiguous l
    have a₂ := c.checkPhi _ _ (parents Z).unambiguous (domain Z.pos U.sig R).unambiguous
      (Single.on_parents Z.parents Z.pos.fix w)
    have b := U.permitted g c T dbl s r
    have p₁ := (parents (Ω:=Ω) Z).simpleTokens u
    exact ⟨(c.freeze _ _ g _ b.lowOut u (a₁ u)).change (T.rowTokens u k) p₁,
      (c.freeze _ _ g _ b.lowIn u (a₂ u)).change p₁ ((domain Z.pos U.sig R).simpleTokens u)⟩
  obtain ⟨_,_,_,_,w,_,_⟩ := y _ (Bits.Extends.self _)
  exact (empty _ _ w).elim

end Arrays

namespace Rules
variable [Cuts κ] (k : Rules Z)

def flatTests (R : Rows J κ q) (P : Bits I κ → Prop) :=
  BinaryTests.required Z R P ∨ k.mainTests R P

theorem flatDense {P} (x : k.flatTests R P) (c : Bits I κ) : c.Dense P :=
  x.elim (fun y => BinaryTests.dense y c) (fun y => k.main_dense R y c)

theorem lowResult (stable : R.stock.Stable) (e : a.dia = p)
    (gen : ∀ P, k.flatTests R P → ∃ c, c.Read F ∧ P c)
    (l : a.Live F) (length : DiagramForcing.Ample κ κ)
    (many : DiagramForcing.Ample κ M)
    (h : Z.allChildren R.domain) (base : Supports p R.domain)
    (split : Z.choice a.bits R.domain)
    (faith : ∀ x y : G, (∀ i : I, x • i = y • i) → x = y)
    (empty : ∀ t i, ¬Z.far t i) :
    ∃ (v : R.Resolves full F) (z : R.checks F),
      LowCases (R.language Z.wide v z) (J.has p) (inParents Z)
        (atFirst (Z.pos.fix.orbitLists R.stock (k.mainClauses R e))
          (fun b => b.val.Read F)) := by
  obtain ⟨⟨o,w⟩,z⟩ := BinaryTests.collect (Z:=Z) (R:=R)
    (fun _ u => gen _ (.inl u)) e l length many
  have d := k.main_read e stable o w (fun _ u => gen _ (.inr u))
  let s := k.mainClauses R e
  have r := k.read stable o e _ (k.evaluatedOn stable e s w d)
  refine ⟨o.arrays.resolves ⟨F,w⟩,z,?_⟩
  have u := o.arrays.simple (o.arrays.via e) (k.table stable o) (k.route o) k.twice _
    faith ⟨F,w⟩ z h base split empty r
  change LowCases _ _ _
    (atFirst (Z.pos.fix.orbitLists R.stock (gated (R:=R) s)) (fun b => b.val.Read F)) at u
  rw [trimLists] at u
  exact u

end Rules

end Ground
end
end DiagramForcing
