import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.GroundData

/-! Use just the old data and the specified genericity hypotheses.
The first two numerical hypotheses in the application are that the
row length and the family of copies both exceed the allowed supports.
The indexing ordinal remains an initial ordinal. -/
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

variable {Z : Data J p q H κ M V A full} {a : Marked J κ} {R : Rows J κ q}

structure Arrays (Z : Data J p q H κ M V A full) (R : Rows J κ q)
    (a : Marked J κ) (Ω : Type 1) [Action H Ω] where
  bit : Ω → I → κ → Bool
  covariant : ∀ g : H, ∀ u i x, bit (g • u) (g • i) x = bit u i x
  length : DiagramForcing.Ample κ κ
  many : DiagramForcing.Ample κ M
  live : ∀ u, a.Live (bit u)
  separates : ∀ u i j, i ≠ j → a.bits.Meets (bit u) (Bits.splits i j)
  resolves : ∀ u, R.Resolves full (bit u)
  findNear : ∀ u, a.bits.Meets (bit u) (Witnessed R.domain Z.near)
  findFar : ∀ u, a.bits.Meets (bit u) (Witnessed R.domain Z.far)
  copyNear : ∀ u, Z.lower.tests (bit u)
  copyFar : ∀ u, Z.upper.tests (bit u)

namespace Arrays
variable (U : Arrays Z R a Ω)

def sig : Signals H Ω I κ where
  bit := U.bit
  distinct u := Bits.distinct U.length (c:=a.bits) (U.live u) (U.separates u)
  covariant := U.covariant

def presentation (stable : R.stock.Stable) (pick : Test.Pick (A × V × Bits V κ)) :
    R.Presentation U.sig M V A full where
  group := Z.pos.fix
  chart := Z.chart
  natural := Z.natural
  stable := stable
  cap := Z.pos.cap
  wide := Z.wide
  resolves := U.resolves
  sel := pick
  pack := Z.pack
  inj := Z.inj

def coding [Cuts κ] (o : LocalClasses.Initial M)
    (pc : Test.Pick κ) (pp : Test.Pick (Pattern κ))
    (pg : ∀ v : Vertex (Above q), Test.Pick (v.stab H).Elem) :
    Coding H Ω (Above q) M :=
  let plan := Z.paths.evaluate U.sig pc pp pg
  ⟨Z.paths.read plan,Z.paths.moves plan,Z.encoder,o.slots⟩

def Inside := ∀ (u : Ω) (d : Cone (Above q)) i, value (U.bit u) d R.domain i → J.has p i

def Low :=
  (∀ u, Z.window.low R.domain (U.bit u)) ∧
    WideSide (Single.subset Z.pos.fix U.sig.toReadout R.fixed) M Z.window.flat

def High := WideSide (Single.subset Z.pos.fix U.sig.toReadout R.fixed) M (fun v => ¬Z.window.flat v)

theorem casesOf (h : Z.allChildren R.domain) (base : Supports p R.domain)
    (split : Z.choice a.bits R.domain) : U.Inside ∨ U.Low ∨ U.High := by
  rcases split with ⟨x,y⟩ | ⟨x,y⟩ | y
  · exact .inl fun u => Z.inside h (x.none Z.above₂ (U.live u)) (y.none Z.above₁ (U.live u))
  · exact .inr (.inl ⟨fun u => Z.low (x.none Z.above₂ (U.live u)),
      Z.lower.available (sig:=U.sig.toReadout) U.many Z.pos.fix Z.over base y U.live U.findNear U.copyNear⟩)
  · exact .inr (.inr (Z.upper.available (sig:=U.sig.toReadout) U.many Z.pos.fix Z.over base y
      U.live U.findFar U.copyFar))

end Arrays
end Ground
end
end DiagramForcing
#print axioms DiagramForcing.Ground.Arrays.presentation
#print axioms DiagramForcing.Ground.Arrays.coding
#print axioms DiagramForcing.Ground.Arrays.casesOf
