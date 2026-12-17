import FJ.SetTheory.PartitionPrinciple.Diagrams.Probe

/-!
One merger layer. The old horizontal positions form a poset H, and
old child positions form a poset P. Each copy of the old diagrams
embeds an upper subset into the quotient. In a prescribed overlap,
a continuation in one copy has the same suffix in the other.
No order or join structure on the quotient is assumed.
-/
namespace DiagramMerger
open LiftedProbe

variable {I P X H Y : Type 1} [Order P] [Order H]

/-- 'atPoint i a x' says that the local position a in copy i
represents x in the quotient. The domain can vary with i. -/
structure Layer (I P X : Type 1) [Order P] where
  atPoint : I → P → X → Prop
  cover : ∀ x, ∃ i a, atPoint i a x
  faithful : ∀ {i a b x}, atPoint i a x → atPoint i b x → a = b
  single : ∀ {i a x y}, atPoint i a x → atPoint i a y → x = y
  complete : ∀ {i a b x}, atPoint i a x → a ≤ b → ∃ y, atPoint i b y
  continueAcross : ∀ {i j a b c x y},
    atPoint i a x → atPoint j b x → atPoint i c y → a ≤ c →
    ∃ d, atPoint j d y ∧ b ≤ d

namespace Layer
variable (L : Layer I P X)

def inside (i : I) (x : X) : Prop := ∃ a, L.atPoint i a x

def below (x y : X) : Prop := ∃ i a b, L.atPoint i a x ∧ L.atPoint i b y ∧ a ≤ b

theorem reflect {i : I} {a : P} {x y : X}
    (r : L.atPoint i a x) (xy : L.below x y) :
    ∃ b, L.atPoint i b y ∧ a ≤ b := by
  obtain ⟨j,u,v,h,k,e⟩ := xy
  exact L.continueAcross h r k e

theorem within {i : I} {a b : P} {x y : X}
    (r : L.atPoint i a x) (s : L.atPoint i b y) :
    L.below x y ↔ a ≤ b := by
  constructor
  · intro xy
    obtain ⟨c,u,e⟩ := L.reflect r xy
    rwa [L.faithful u s] at e
  · exact fun h => ⟨i,a,b,r,s,h⟩

theorem upper {i : I} {x y : X} (ix : L.inside i x) (xy : L.below x y) :
    L.inside i y := by
  obtain ⟨a,r⟩ := ix
  obtain ⟨b,s,_⟩ := L.reflect r xy
  exact ⟨b,s⟩

theorem refl (x : X) : L.below x x := by
  obtain ⟨i,a,u⟩ := L.cover x
  exact ⟨i,a,a,u,u,Order.rfl⟩

theorem antisymm {x y : X} (xy : L.below x y) (yx : L.below y x) : x = y := by
  obtain ⟨_,_,_,r,s,e⟩ := xy
  cases Order.antisymm e ((L.within s r).mp yx)
  exact L.single r s

theorem trans {x y z : X} (xy : L.below x y) (yz : L.below y z) : L.below x z := by
  obtain ⟨_,_,_,r,s,e⟩ := xy
  obtain ⟨_,u,k⟩ := L.reflect s yz
  exact (L.within r u).mpr (Order.trans e k)

abbrev order : Order X where
  le := L.below
  rfl := L.refl _
  antisymm := L.antisymm
  trans := L.trans

structure Least (x y z : X) : Prop where
  left : L.below x z
  right : L.below y z
  least : ∀ {w}, L.below x w → L.below y w → L.below z w

theorem liftedJoin {i : I} {a b c : P} {x y z : X}
    (r : L.atPoint i a x) (s : L.atPoint i b y) (t : L.atPoint i c z)
    (h : Join a b c) : L.Least x y z := by
  refine ⟨(L.within r t).mpr h.left,(L.within s t).mpr h.right,?_⟩
  intro w xw yw
  obtain ⟨d,u,e⟩ := L.reflect r xw
  exact (L.within t u).mpr <| h.least e ((L.within s u).mp yw)

/-- The two prescribed overlaps have the same initial horizontal
position. For a child overlap, this allows activation later than the
first possible parent, while preserving the horizontal test. -/
structure Start (i j : I) (u : X) : Prop where
  one : L.inside i u
  two : L.inside j u
  first : ∀ {v}, L.inside i v → L.inside j v → L.below u v

theorem combine {i j : I} {x y a u v z : X} (ix : L.inside i x) (jy : L.inside j y)
    (h : L.Start i j a) (l : L.Least x a u) (r : L.Least y a v)
    (d : L.Least u v z) : L.Least x y z := by
  refine ⟨L.trans l.left d.left,L.trans r.left d.right,?_⟩
  intro w xw yw
  have aw := h.first (L.upper ix xw) (L.upper jy yw)
  exact d.least (l.least xw aw) (r.least yw aw)

end Layer

/-- Data from a valid prescription on the two sorts. The last
assumption says that the two overlap arrows start at a common
child position whose projection starts the parent overlap. -/
structure Projection (L : Layer I P X) (K : Layer I H Y) where
  old : P → H
  project : X → Y
  respects : ∀ {i a x}, L.atPoint i a x → K.atPoint i (old a) (project x)
  monotone : ∀ {a b}, a ≤ b → old a ≤ old b
  oldJoins : ∀ {a b}, Compatible a b → ∃ c, Join a b c ∧ Join (old a) (old b) (old c)
  starts : ∀ {i j w}, L.inside i w → L.inside j w →
    ∃ a, L.Start i j a ∧ K.Start i j (project a)

namespace Projection

variable {L : Layer I P X} {K : Layer I H Y} (π : Projection L K)

theorem inImage {i : I} {x : X} (h : L.inside i x) : K.inside i (π.project x) :=
  let ⟨_,r⟩ := h
  ⟨_,π.respects r⟩

theorem movesUp {x y : X} (xy : L.below x y) : K.below (π.project x) (π.project y) :=
  let ⟨_,_,_,r,s,e⟩ := xy
  (K.within (π.respects r) (π.respects s)).mpr (π.monotone e)

def solved (x y z : X) : Prop :=
  L.Least x y z ∧ K.Least (π.project x) (π.project y) (π.project z)

theorem oneCopy {i : I} {x y w : X} (ix : L.inside i x) (iy : L.inside i y)
    (xw : L.below x w) (yw : L.below y w) :
    ∃ z, π.solved x y z := by
  obtain ⟨a,r⟩ := ix
  obtain ⟨b,s⟩ := iy
  obtain ⟨u,v,e⟩ := L.reflect r xw
  obtain ⟨c,h,k⟩ := π.oldJoins ⟨u,e,(L.within s v).mp yw⟩
  obtain ⟨z,t⟩ := L.complete r h.left
  exact ⟨z,L.liftedJoin r s t h,K.liftedJoin (π.respects r) (π.respects s) (π.respects t) k⟩

/-- The three joins needed to pass from x and y to a joint solution
can all be computed inside individual copies. -/
theorem joined {x y w : X} (xw : L.below x w) (yw : L.below y w) :
    ∃ z, π.solved x y z := by
  obtain ⟨i,b,r⟩ := L.cover x
  obtain ⟨j,c,s⟩ := L.cover y
  have ix : L.inside i x := ⟨b,r⟩
  have jy : L.inside j y := ⟨c,s⟩
  have iw := L.upper ix xw
  have jw := L.upper jy yw
  obtain ⟨a,h,k⟩ := π.starts iw jw
  have aw := h.first iw jw
  obtain ⟨u,hu,ku⟩ := π.oneCopy ix h.one xw aw
  obtain ⟨v,hv,kv⟩ := π.oneCopy jy h.two yw aw
  have iu := L.upper h.one hu.right
  have iv := L.upper h.one hv.right
  obtain ⟨z,hz,kz⟩ := π.oneCopy iu iv (hu.least xw aw) (hv.least yw aw)
  exact ⟨z,L.combine ix jy h hu hv hz,K.combine (π.inImage ix) (π.inImage jy) k ku kv kz⟩

/-- In particular the join of the two initial copies is exactly the
prescribed common point, including its projection. -/
theorem exactOverlap {i j : I} {x y a : X} (ix : L.inside i x) (jy : L.inside j y)
    (fi : ∀ {u}, L.inside i u → L.below x u) (fj : ∀ {v}, L.inside j v → L.below y v)
    (a0 : L.Start i j a) (a1 : K.Start i j (π.project a)) : π.solved x y a := by
  refine ⟨⟨fi a0.one,fj a0.two,?_⟩,⟨π.movesUp (fi a0.one),π.movesUp (fj a0.two),?_⟩⟩
  · intro w xw yw
    exact a0.first (L.upper ix xw) (L.upper jy yw)
  · intro w xw yw
    exact a1.first (K.upper (π.inImage ix) xw) (K.upper (π.inImage jy) yw)

end Projection
end DiagramMerger

#print axioms DiagramMerger.Layer.order
#print axioms DiagramMerger.Projection.joined
#print axioms DiagramMerger.Projection.exactOverlap
