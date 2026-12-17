import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelCheckOrder
import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelSeed
import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.ArbitraryRank
import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.ReadMembership

/-! The invariant register is one name for a list of partial
graphs. Unpack it by two successive membership tests and build
the single graph on a subset of the product used by Material.pp. -/
namespace Material
open SymmetricTree
open Language Sets
universe u
variable {V : Type u} [Language V] [Sets V]

variable [Pairing V] {E : Type 1} {A : Dictionary} {i b y l r a z B : V}
  {e : E} {v w s : Pure}

omit [Sets V] in
theorem Read.right (h : Read s (pair b y)) : ∃ t, Read t y := by
  rw [Pairing.eq] at h
  obtain ⟨_,_,u⟩ := h.above (Pairing.mem.mpr (.inr rfl))
  obtain ⟨t,_,k⟩ := u.above (Pairing.mem.mpr (.inr rfl))
  exact ⟨t,k⟩

theorem Read.hit (h : Read s r) (t : Read ((A E).code e) i)
    (m : Read v b) (n : Read w y) :
    SymmetricTree.hit A s e v w ↔ ∃ f, edge r i f ∧ edge f b y := by
  constructor
  · rintro ⟨u,g,k⟩
    obtain ⟨_,f,p,z,d⟩ := h.getEdge g
    cases t.unique p
    exact ⟨f,d,(z.entry m n).mp k⟩
  rintro ⟨f,g,k⟩
  obtain ⟨_,_,o⟩ := h.above g
  obtain ⟨u,l⟩ := o.right
  exact ⟨u,(h.entry t l).mpr g,(l.entry m n).mpr k⟩

open DiagramStage.Construction DiagramStage.Construction.Setup
open DiagramForcing ProductName
variable {κ N : Type 1} {F : labels N → κ → Bool} {X : Pure}

theorem Indexing.cover (t : Indexing A E a l) (c : Displays A (L κ) (Atomic.child F) (el B))
    (h : Read s r) (u : Read X z) (v : PartialList A E X (isChild A F) s) :
    ∃ g, Cover B z a l g := by
  let P p y := ∃ i b, p = pair i b ∧ ∃ f, edge r i f ∧ edge f b y
  have defP : Defined₂ P := fun p y => .ex (.ex (.and
    (.eq p.prev.prev (.pair Term.last.prev .last)) (.ex (.and
      (.edge (.param _) Term.last.prev.prev .last)
      (.edge .last Term.last.prev y.prev.prev.prev)))))
  obtain ⟨g,_,k⟩ := formTable (prod a B) z defP
  refine ⟨g,t.order,?_,?_⟩
  · intro p y w x x'
    obtain ⟨m,sy,i,b,rfl,q⟩ := (k ..).mp x
    obtain ⟨_,sw,j,b',e,q'⟩ := (k ..).mp x'
    obtain ⟨rfl,rfl⟩ := pair_eq e
    obtain ⟨e,t'⟩ := t.only (product.mp m).1
    obtain ⟨_,_,l⟩ := c.only _ (product.mp m).2
    obtain ⟨_,_,r₁⟩ := u.above sy
    obtain ⟨_,_,r₂⟩ := u.above sw
    exact r₁.same r₂ (v.function e _ _ _ _ (Tree.Eqv.refl _)
      ((h.hit t' l r₁).mpr q) ((h.hit t' l r₂).mpr q'))
  intro y m
  obtain ⟨w,k',n⟩ := u.above m
  obtain ⟨e,x,q⟩ := v.covers w k'
  obtain ⟨j,p,g'⟩ := v.within e x w q
  obtain ⟨b,m',l⟩ := c.occurs _ ⟨j,p,rfl⟩
  obtain ⟨i,h',t'⟩ := t.occurs e
  exact ⟨i,b,h',m',(k ..).mpr ⟨product.mpr ⟨h',m'⟩,m,i,b,rfl,
    (h.hit t' (l.change g'.symm) n).mp q⟩⟩

end Material
#print axioms Material.Indexing.cover
