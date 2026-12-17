import FJ.SetTheory.PartitionPrinciple.Forcing.Names.FreezeTables

/-!
After the binary extension, replace the references to local classes
and their inclusions by predicates on fixed tokens. Only comparisons of
live tokens in a common extension of their two placements are relevant.
-/
namespace LocalClasses
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open DiagramSelection DiagramForcing
noncomputable section

variable {D I W Z : Type 1} [Order D]

namespace Tokens
structure Agrees (P Q : Tokens D W) : Prop where
  live : ∀ r w, P.live r w ↔ Q.live r w
  same : ∀ {r s w z t}, Q.live r w → Q.live s z → r ≤ t → s ≤ t →
    (P.same r w s z t ↔ Q.same r w s z t)

def simple (P : D → W → Prop) : Tokens D W where
  live := P
  same _ w _ z _ := w = z

def unionAt (d : Cone D) (P : D → W → Prop) (w : W) :=
  ∃ r, d.seen r ∧ P r w

def identity (P : D → W → Prop) (d : Cone D) : Interprets (simple P) d W where
  carrier := unionAt d P
  look w := w
  sound h t := ⟨_,h,t⟩
  complete := by rintro w ⟨r,h,t⟩; exact ⟨r,w,h,t,rfl⟩
  equates _ _ _ _ _ _ _ := Iff.rfl
end Tokens

theorem Checked.change {X X' : Tokens D W} {Y Y' : Tokens D Z}
    {E : D → W → Z → Prop} (p : Checked X Y E) (a : X.Agrees X') (b : Y.Agrees Y') :
    Checked X' Y' E := by
  have n : ∀ {r w z}, E r w z → X'.live r w ∧ Y'.live r z :=
    fun h => ⟨(a.live _ _).mp (p.names h).1,(b.live _ _).mp (p.names h).2⟩
  refine ⟨fun r w h => p.appears r w ((a.live _ _).mpr h),n,?_⟩
  intro r s w z w' z' t h k l m
  rw [← a.same (n h).1 (n k).1 l m, ← b.same (n h).2 (n k).2 l m]
  exact p.compare h k l m

end
end LocalClasses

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

namespace Labels

omit [Action H I] in
theorem simpleTokens {W : Type 1} [Action H W] (L : Labels J q H Ω W M) (u : Ω) :
    (L.names.tokens u).Agrees (Tokens.simple (L.items u).has) := by
  constructor
  · intro r w
    change (∃ x : {z // (L.items u).has r z}, w = x.val) ↔ (L.items u).has r w
    constructor
    · rintro ⟨x,rfl⟩; exact x.property
    exact fun t => ⟨⟨w,t⟩,rfl⟩
  intro r s w z t h k l m
  let x : {v // (L.items u).has r v} := ⟨w,h⟩
  let y : {v // (L.items u).has s v} := ⟨z,k⟩
  have a : L.names.means u r w x := rfl
  have b : L.names.means u s z y := rfl
  rw [L.names.relates L.unambiguous a b l m]
  exact ⟨fun e => congrArg Subtype.val e,fun e => Subtype.ext e⟩

end Labels

namespace Rows.Presentation
variable {R : Rows J κ q} {sig : Signals H Ω I κ}

theorem rowTokens (T : R.Presentation sig M V A full) (u : Ω)
    (checks : R.checks (sig.bit u)) :
    (T.names.tokens u).Agrees (R.language T.wide (T.resolves u) checks).tokens := by
  constructor
  · intro r w
    constructor
    · rintro ⟨x,y,rfl,_⟩; exact y.property
    exact fun h => ⟨_,⟨w,h⟩,rfl,rfl⟩
  intro r s w z t h k l m
  let x : R.Rep (sig.bit u) r := ⟨w,h⟩
  let y : R.Rep (sig.bit u) s := ⟨z,k⟩
  have a : T.names.means u r w (Quotient.mk _ x) := ⟨x,rfl,rfl⟩
  have b : T.names.means u s z (Quotient.mk _ y) := ⟨y,rfl,rfl⟩
  rw [T.names.relates T.unambiguous a b l m]
  change Quotient.mk _ (R.promote _ x l) = Quotient.mk _ (R.promote _ y m) ↔ _
  exact ⟨fun e => Quotient.exact e,fun e => Quotient.sound e⟩

end Rows.Presentation
end Ground
end
end DiagramForcing
