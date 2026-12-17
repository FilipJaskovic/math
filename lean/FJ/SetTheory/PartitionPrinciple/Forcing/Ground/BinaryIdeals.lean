import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.BinaryClosure
import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.BuiltSystem

/-!
Countably closed forcing cannot add a new ideal of the old arrows.
This proof works directly in the ground on a table of positive forcing
values. It needs no prior comparison of sets of vertices across models.
-/
namespace DiagramForcing.Bits
open LiftedProbe (Order Join)
open LiftedProbe.Order (trans)
open HorizontalProbe (Monoid)
open DiagramStage (System)
open DiagramStage.System (root endpt)
noncomputable section

variable {I κ P T : Type 1} [Monoid T] [Order P] {c : Bits I κ}
  {R : Bits I κ → P → Prop}

/-- Each row is the set of members forced by a single binary condition.
For an ideal, two forced members force their fixed join. -/
structure Directed (c : Bits I κ) (R : Bits I κ → P → Prop) : Prop where
  starts : ∃ x, R c x
  up : ∀ {d e x}, c.Extends d → d.Extends e → R d x → R e x
  pair : ∀ {d x y}, c.Extends d → R d x → R d y → ∃ z, R d z ∧ x ≤ z ∧ y ≤ z

namespace Directed
variable (h : Directed c R) (M : Gauge T) (π : P → T)

/-- The largest level attainable by any future positive decision. -/
def maximalAt (R : Bits I κ → P → Prop) (n : Nat) (x : P) (d : Bits I κ) :=
  R d x ∧ ∀ e, d.Extends e → ∀ y, R e y → M.level (π y) n ≤ M.level (π x) n

include h in
theorem chooseAt (n : Nat) : c.Dense (fun d => ∃ x, maximalAt M π R n x d) := by
  intro d cd
  let A := {u : Bits I κ × P // d.Extends u.1 ∧ R u.1 u.2}
  obtain ⟨x,b⟩ := h.starts
  have : Nonempty A := ⟨⟨(d,x),Extends.self d,h.up (Extends.self c) cd b⟩⟩
  obtain ⟨u,k⟩ := boundedMax (fun z : A => M.level (π z.val.2) n) n (fun _ => M.bound _ _)
  exact ⟨u.val.1,u.property.1,u.val.2,u.property.2,
    fun e le y a => k ⟨(e,y),u.property.1.next le,a⟩⟩

def dominates {X : Type 1} [Order X] (R : Bits I κ → P → Prop) (π : P → X) (d : Bits I κ) :=
  ∀ e, d.Extends e → ∀ y, R e y → ∃ x, R d x ∧ π y ≤ π x

include h M in
theorem dominant (mono : ∀ {x y}, x ≤ y → π x ≤ π y) :
    c.Dense (dominates R π) := by
  intro d cd
  let Q := fun n x (e : Bits I κ) => c.Extends e ∧ maximalAt M π R n x e
  have choose : ∀ n, c.Dense (fun e => ∃ x, Q n x e) := by
    intro n e ce
    obtain ⟨f,ef,x,b⟩ := h.chooseAt M π n e ce
    exact ⟨f,ef,x,ce.next ef,b⟩
  have keep : ∀ {n x e f}, Q n x e → e.Extends f → Q n x f := by
    rintro n x e f ⟨ce,v,a⟩ ef
    exact ⟨ce.next ef,h.up ce ef v,fun k fk => a k (ef.next fk)⟩
  obtain ⟨e,de,a,f⟩ := simultaneous choose keep d cd
  refine ⟨e,de,?_⟩
  intro b eb y u
  obtain ⟨n,t⟩ := M.strict (π y)
  obtain ⟨ce,r,m⟩ := f n
  obtain ⟨z,w,xz,yz⟩ := h.pair (ce.next eb) (h.up ce eb r) u
  exact ⟨a n,r,Classical.byContradiction fun no =>
    Nat.not_lt.mpr (m b eb z w) (t _ _ (mono xz) (mono yz) no)⟩



variable [Mul P] [System P T]

/- One positive test per horizontal precision, then one per active
precision, suffice. Deal with lifts that have equal horizontal
coordinates by using the vertical factor of the join. -/
include h M in
theorem cofinal : c.Dense (dominates R id) := by
  intro d cd
  obtain ⟨e,de,x⟩ := h.dominant M endpt System.hor d cd
  obtain ⟨f,ef,y⟩ := h.dominant M root System.active e (cd.next de)
  have ce := cd.next de
  have cf := ce.next ef
  refine ⟨f,de.next ef,?_⟩
  intro z fz a t
  obtain ⟨b,u,l⟩ := x z (ef.next fz) a t
  obtain ⟨r,v,ar,br⟩ := h.pair (cf.next fz) t (h.up ce (ef.next fz) u)
  obtain ⟨g,j,k⟩ := System.joins ⟨r,ar,br⟩
  obtain ⟨w,p,rw⟩ := y z fz r v
  obtain ⟨s,m,bs,ws⟩ := h.pair cf (h.up ce ef u) p
  have same := Order.antisymm (k.least l Order.rfl) k.right
  have grows := trans (System.active (j.least ar br)) (trans rw (System.active ws))
  exact ⟨s,m,trans j.left (System.vertical j.right bs same grows)⟩

end Directed

def fixedOn (R : Bits I κ → P → Prop) (d : Bits I κ) :=
  ∀ e, d.Extends e → ∀ x, R e x ↔ R d x

variable [Mul P] [System P T]

theorem fixedIdeal (M : Gauge T) (h : Directed c R)
    (a : T) (inside : ∀ d, c.Extends d → ∀ x, R d x → a ≤ root x)
    (lower : ∀ d, c.Extends d → ∀ x y, a ≤ root x → x ≤ y → R d y → R d x) :
    c.Dense (fixedOn R) := by
  intro d cd
  obtain ⟨e,de,u⟩ := h.cofinal M d cd
  have ce := cd.next de
  refine ⟨e,de,?_⟩
  intro f ef x
  refine ⟨?_,h.up ce ef⟩
  intro z
  obtain ⟨y,r,k⟩ := u f ef x z
  exact lower e ce x y (inside _ (ce.next ef) x z) k r

end
end DiagramForcing.Bits

open DiagramForcing.Bits
#print axioms Directed.cofinal
#print axioms fixedIdeal
