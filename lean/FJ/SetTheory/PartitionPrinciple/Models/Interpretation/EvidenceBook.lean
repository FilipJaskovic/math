import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.EvidenceLists

/-! A fixed register indexed by the ground set of pages and the
ground group. The interpretation uses no action of new permutations. -/
namespace Material
open SymmetricTree DiagramForcing ProductName LocalClasses
open DiagramStage.Construction.Setup
open LiftedProbe (Order)
open Language Sets
universe u
variable {V : Type u} [Language V] [Sets V] [Pairing V]
    {D N κ E : Type 1} [Order D] {B H r a l : V}
namespace Evidence

variable (A : Dictionary) (F : labels N → κ → Bool) (d : Cone D)


open Tree Name
variable {ι G : Type 1}
structure Book (D N κ E ι G : Type 1) [Order D] (x : ι → Point D N κ) where
  place : E → G → D
  key : E → G → labels N
  item : E → G → Point D N κ
  child : ∀ e g, (key e g).1 = false
  same : ∀ e g h t, place e g ≤ t → place e h ≤ t → key e g = key e h →
    Tree.Eqv (item e g) (item e h)

namespace Book
variable {x : ι → Point D N κ}
    (Y : Book D N κ E ι G x)

def graph (e : E) : Point D N κ :=
  node G (fun g => some ⟨emptyBits _ _,Y.place e g⟩)
    (fun g => Tree.pair none (A.name (L κ) (label (Y.key e g))) (Y.item e g))

def register := listName A (Y.graph A)

def reached (i : ι) (t : D) :=
  ∃ e g, Y.place e g = t ∧ Y.item e g ≈ₜ x i

theorem lookup (e : E) (b y : Pure) :
    SymmetricTree.hit A (value F d (Y.register A)) e b y ↔
      ∃ g : G, d.seen (Y.place e g) ∧
        b ≈ₜ A.pure (L κ) (reads F (Y.key e g)) ∧ y ≈ₜ value F d (Y.item e g) := by
  have pairAt (g : G) (l : d.seen (Y.place e g)) :
      value F d (Tree.pair none (A.name (L κ) (label (Y.key e g))) (Y.item e g)) ≈ₜ
      Tree.pair PUnit.unit (A.pure (L κ) (reads F (Y.key e g))) (value F d (Y.item e g)) := by
    have a := A.evaluate (on F d) (L κ) (label (Y.key e g))
    rw [label_eval ⟨_,l⟩] at a
    exact val_pair.trans (pair_match a (Eqv.refl _))
  unfold register value
  rw [entry_hit]
  constructor
  · rintro ⟨⟨g,h⟩,k⟩
    have l : d.seen (Y.place e g) := h.2
    exact ⟨g,l,Tree.pair_inj (k.trans (pairAt g l))⟩
  rintro ⟨g,h,u,v⟩
  exact ⟨⟨g,fun _ _ _ z => z.elim,h⟩,(pair_match u v).trans (pairAt g h).symm⟩

theorem evaluate (fi : Function.Injective F)
    (meets : ∀ i, ∃ p, d.seen p ∧ Y.reached i p)
    (guards : ι → Option (Node D (labels N) κ)) :
    PartialList A E (value F d (node ι guards x)) (isChild A F) (value F d (Y.register A)) where
  within := by
    intro e b z h
    obtain ⟨g,_,k,_⟩ := (Y.lookup A F d e _ _).mp h
    exact ⟨_,Y.child e g,k⟩
  function := by
    intro e b c y z bc h k
    obtain ⟨g,r,u,v⟩ := (Y.lookup A F d e _ _).mp h
    obtain ⟨l,s,a,w⟩ := (Y.lookup A F d e _ _).mp k
    obtain ⟨t,_,p,q⟩ := d.common _ _ r s
    have j := ProductName.injective fi (A.faithful (L κ) (u.symm.trans (bc.trans a)))
    exact v.trans ((val_respects (Y.same e g l t p q j)).trans w.symm)
  covers := by
    rintro z ⟨⟨i,_⟩,k⟩
    obtain ⟨p,h,e,g,rfl,t⟩ := meets i
    exact ⟨e,_,(Y.lookup A F d e _ _).mpr ⟨g,h,Eqv.refl _,k.trans (val_respects t.symm)⟩⟩

end Book
end Evidence
end Material

#print axioms Material.Evidence.Book.evaluate
