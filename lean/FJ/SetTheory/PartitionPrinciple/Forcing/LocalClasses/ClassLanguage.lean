import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.FrozenGraphs

/-! The information about the quotient that is kept after the binary
forcing. Quantifiers in the laws of a language range only over the
fixed sets of diagrams, tokens and indices. They therefore say nothing
about cardinal arithmetic after forcing with diagrams. -/
namespace LocalClasses
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open DiagramForcing

variable {D I W : Type 1} [Order D]

def unequalAt (read : D → W → I → Prop) (r : D) (w v : W) :=
  ∃ i, read r w i ∧ ∀ t, r ≤ t → ¬ read t v i

structure Language (D I W : Type 1) [Order D] where
  named : D → W → Prop
  same : D → W → W → Prop
  read : D → W → I → Prop
  domain : D → I → Prop
  row : I → W
  up : ∀ {r s w}, r ≤ s → named r w → named s w
  later : ∀ {r s w i}, r ≤ s → read r w i → read s w i
  canonical : ∀ {r i}, domain r i → named r (row i)
  appear : ∀ {r w}, named r w → ∃ s, r ≤ s ∧ ∃ i, domain s i ∧ same s w (row i)
  equal : ∀ {r w v}, same r w v → ∀ s, r ≤ s → ∀ i, read s w i ↔ read s v i
  decide : ∀ {r w v}, named r w → named r v → same r w v ∨
    ¬same r w v ∧ ∀ t, r ≤ t → ∃ s, t ≤ s ∧ (unequalAt read s w v ∨ unequalAt read s v w)

namespace Language
variable (L : Language D I W) {d : Cone D} {r t : D} {w v : W}

def tokens : Tokens D W where
  live := L.named
  same _ w _ v t := L.same t w v

def contains (d : Cone D) (w : W) (i : I) := ∃ r, d.seen r ∧ L.read r w i

def set (d : Cone D) (i : I) := ∃ r, d.seen r ∧ L.domain r i

def quotient (d : Cone D) := Assemble.image (L.set d) (fun i => L.contains d (L.row i))

def realizes (r : D) (w : W) := ∃ i, L.domain r i ∧ L.same r w (L.row i)

def separates (r : D) (w v : W) :=
  unequalAt L.read r w v ∨ unequalAt L.read r v w

def required (r : D) (P : D → Prop) :=
  (∃ w, L.named r w ∧ P = fun s => L.realizes s w) ∨
  (∃ w v, L.named r w ∧ L.named r v ∧ ¬ L.same r w v ∧ P = fun s => L.separates s w v)

theorem dense {P : D → Prop} (h : L.required r P) : DenseHere r P := by
  intro t e
  rcases h with ⟨w,a,rfl⟩|⟨w,v,a,b,c,rfl⟩
  · exact L.appear (L.up e a)
  exact ((L.decide a b).resolve_left c).2 t e

def meets (d : Cone D) := ∀ r, d.seen r → ∀ P, L.required r P → ∃ s, d.seen s ∧ P s

theorem agrees (h : d.seen r) (l : L.same r w v) : L.contains d w = L.contains d v := by
  funext i
  apply propext
  constructor
  · rintro ⟨s,a,p⟩
    obtain ⟨t,z,e,f⟩ := d.common _ _ h a
    exact ⟨t,z,(L.equal l _ e i).mp (L.later f p)⟩
  rintro ⟨s,a,p⟩
  obtain ⟨t,z,e,f⟩ := d.common _ _ h a
  exact ⟨t,z,(L.equal l _ e i).mpr (L.later f p)⟩

theorem differs (h : d.seen r) (l : unequalAt L.read r w v) :
    L.contains d w ≠ L.contains d v := by
  rintro eq
  obtain ⟨i,z,a⟩ := l
  have b : L.contains d v i := eq ▸ (show L.contains d w i from ⟨r,h,z⟩)
  obtain ⟨s,k,u⟩ := b
  obtain ⟨t,_,e,f⟩ := d.common _ _ h k
  exact a t e (L.later f u)

def interpretation (g : L.meets d) : Interprets L.tokens d (I → Prop) where
  carrier := L.quotient d
  look := L.contains d
  sound := by
    intro r w h k
    obtain ⟨s,a,i,b,c⟩ := g r h _ (.inl ⟨w,k,rfl⟩)
    exact ⟨i,⟨s,a,b⟩,(L.agrees a c).symm⟩
  complete := by
    rintro _ ⟨i,⟨r,h,k⟩,rfl⟩
    exact ⟨r,L.row i,h,L.canonical k,rfl⟩
  equates := by
    intro r s w v t _ _ h k l a b
    constructor
    · exact L.agrees h
    intro eq
    rcases L.decide (L.up a k) (L.up b l) with z|⟨n,_⟩
    · exact z
    obtain ⟨u,e,c|c⟩ := g t h _ (.inr ⟨w,v,L.up a k,L.up b l,n,rfl⟩)
    · exact (L.differs e c eq).elim
    exact (L.differs e c eq.symm).elim

end Language
end LocalClasses
#print axioms LocalClasses.Language.dense
#print axioms LocalClasses.Language.interpretation
