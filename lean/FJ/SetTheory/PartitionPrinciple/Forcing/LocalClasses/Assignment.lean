import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.OrdinalCodes
import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.Assemble

/-! A formula for the local graph with variable source and target.
No choice of injections or wellorders is made in the symmetric model. -/
namespace LocalClasses
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open DiagramSelection DiagramForcing
noncomputable section

variable {D G M Ω : Type 1} [Order D] [Group G] [Action G D] [OrderedAction G D]

variable [Action G Ω]

structure Display (G Ω D M : Type 1) [Order D] [Group G] [Action G D] [OrderedAction G D]
    [Action G Ω] where
  localAt : Ω → Family D
  read : ∀ F, Reading (localAt F) M
  act : ∀ (g : G) F, Rename g (localAt F) (localAt (g • F))
  keep : ∀ (g : G) F {r} (x : (localAt F).atD r),
    (read (g • F)).code ((act g F).atR x) = (read F).code x

structure Coding (G Ω D M : Type 1) [Order D] [Group G] [Action G D] [OrderedAction G D]
    [Action G Ω] where
  routes : Ω → Routes D
  move : ∀ (g : G) F, (routes F).moves (routes (g • F)) g
  encoder : Encoder M
  slots : Slots M

namespace Coding
variable (c : Coding G Ω D M) (S L : Display G Ω D M)

def code (F : Ω) := (S.read F).ids c.encoder (c.routes F)

theorem keep (g : G) {F : Ω} {r : D} (x : (S.localAt F).atD r) :
    (c.code S (g • F)).run ((S.act g F).atR x) = (c.code S F).run x :=
  (S.read F).covariant _ _ (S.act g F) (c.move g F) _ (S.keep g F) x

def graph (F : Ω) (r : D) := (c.code S F).maps (c.code L F) c.slots (r:=r)

def Enough (S L : Display G Ω D M) := ∀ F, Plenty (S.localAt F) (L.localAt F) M

theorem local_injection (h : Enough S L) (F : Ω) (r : D) :
    Assemble.Injects (fun _ => True) (fun _ => True) (c.graph S L F r) where
  defined x := ⟨fun _ => (c.code S F).existsImage _ _ (h F) x,fun _ => True.intro⟩
  within _ := True.intro
  function := (c.code S F).single _ _
  unique := (c.code S F).reverse _ _ (h F)

theorem preserve (F : Ω) {r s : D} (h : r ≤ s) {x : (S.localAt F).atD r}
    {y : (L.localAt F).atD r} (k : c.graph S L F r x y) :
    c.graph S L F s ((S.localAt F).inc h x) ((L.localAt F).inc h y) :=
  (c.code S F).extend _ _ h k

theorem equivariance (g : G) (F : Ω) {r : D} (x : (S.localAt F).atD r)
    (y : (L.localAt F).atD r) : c.graph S L (g • F) (g • r)
      ((S.act g F).atR x) ((L.act g F).atR y) ↔ c.graph S L F r x y :=
  (c.code S F).covariant _ _ (S.act g F) (L.act g F) _ _ (c.keep S g) (c.keep L g) x y

end Coding
end
end LocalClasses
#print axioms LocalClasses.Coding.local_injection
#print axioms LocalClasses.Coding.equivariance
