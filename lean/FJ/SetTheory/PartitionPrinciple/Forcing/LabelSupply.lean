import FJ.SetTheory.PartitionPrinciple.Forcing.WindowTests
import FJ.SetTheory.PartitionPrinciple.Forcing.Activation

/-! One ground family of copies over a witness. In the horizontal case
the copied diagram can be a proper restriction of that witness. The only
genericity hypothesis is for the selected ground families of copies. -/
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

variable {K : Type 1} {p t : D} {i : I} {v : Vertex (Above q)} {X : Table J κ}

structure Batch (J : Ground D I G) {q : D} (v : Vertex (Above q)) (p t : D)
    (i : I) (A : Type 1) where
  face : D
  le : face ≤ t
  copies : Copies J A p face
  new : J.has face i
  fresh : ¬ J.has p i
  whole : ∀ a, copies.perm a • face ≤ v.root.val
  profile : ∀ a, HasProfile J v (copies.perm a • i)

namespace Batch
variable {m : Marked J κ} (B : Batch J v p m.dia i (M × K))

def atFace (B : Batch J v p m.dia i A) := Marked.restrict m (Marked.bare J κ B.face)

def ready (F : I → κ → Bool) :=
  ∀ n, Copies.Activated (t:=B.atFace) (B.copies.subgroup n) F

omit [OrderedAction H (Above q)] in
theorem supply (large : DiagramForcing.Ample κ K)
    (sig : Readout H Ω I κ) (L : Fixing J q H) (base : p ≤ q) (h : Supports p X)
    {u : Ω} (yes : B.ready (sig.bit u)) (l : m.Live (sig.bit u)) (a : (X i).holds m) :
    (Single.subset L sig (h.up base)).Pool M u v := by
  have z : Marked.bare J κ B.face ≤ m := bareBelow B.le
  have e : (X i).holds B.atFace :=
    (Marked.space J κ).decide z (Single.anchored (h.up B.copies.root) B.new) a
  obtain ⟨f,k,r⟩ := Copies.many (t:=B.atFace) B.copies large yes
    (l.under (Marked.restrict_face z).le) B.new B.fresh B.whole h e
    (eligible:=HasProfile J v) B.profile
  exact ⟨f,k,fun x => ⟨(r x).2,(r x).1⟩⟩

end Batch


/-- The same selected old batch works for all Cohen arrays. Its indexed
tests are exactly those proved dense by Copies.dense. -/
def Prepared (J : Ground D I G) {q : D} (p : D) (A : Type 1)
    (need : Vertex (Above q) → Prop) (ok : D → I → Prop) :=
  ∀ v, need v → ∀ t i, ok t i → Nonempty (Batch J v p t i A)

def Selected (J : Ground D I G) {q : D} (p : D) (M K : Type 1)
    (need : Vertex (Above q) → Prop) (ok : D → I → Prop) (F : I → κ → Bool) :=
  ∀ v, need v → ∀ (m : Marked J κ) i, ok m.dia i →
    ∃ b : Batch J v p m.dia i (M × K), b.ready F

def Example (X : Table J κ) (ok : D → I → Prop) (F : I → κ → Bool) :=
  ∃ m : Marked J κ, ∃ i, ok m.dia i ∧ m.Live F ∧ (X i).holds m

omit [OrderedAction H (Above q)] in
theorem activatedPool (large : DiagramForcing.Ample κ K)
    {need : Vertex (Above q) → Prop} {ok : D → I → Prop}
    (sig : Readout H Ω I κ) (L : Fixing J q H) (base : p ≤ q) (h : Supports p X)
    {u : Ω} (present : Example X ok (sig.bit u))
    (ready : Selected J p M K need ok (sig.bit u)) (a : need v) :
    (Single.subset L sig (h.up base)).Pool M u v := by
  obtain ⟨m,i,w,y,z⟩ := present
  obtain ⟨b,l⟩ := ready v a m i w
  exact b.supply large sig L base h l y z

end Ground
end
end DiagramForcing
#print axioms DiagramForcing.Ground.activatedPool
