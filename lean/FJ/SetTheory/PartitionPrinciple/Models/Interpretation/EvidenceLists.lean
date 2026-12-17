import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelReadSelection
import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelReadCover

/-! Explicit input readings for partial covers and for the common
list meeting specified nonempty sections. The test for a list of
candidates is on one name for a transposed relation at a time. -/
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

abbrev Point (D N κ : Type 1) := Name (Node D (labels N) κ)

def value (x : Point D N κ) := Name.val (on F d) x


def incidence (w : Pure) (i : E) (b : Selection.children F) :=
  Tree.Member (Tree.pair PUnit.unit (A.pure (L κ) b.val) ((A E).code i)) w

def indexedBy (A : Dictionary) (E : Type 1) (a l : V) :=
  ∃ _o : Assemble.WellOrdered E, Read (checkSet A E) a ∧ Read (checkOrder A E) l

def ordered (A : Dictionary) (V : Type u) [Language V] (E : Type 1) :=
  ∃ a l : V, indexedBy A E a l

def pool (V : Type u) [Language V] (E : Type 1) (w : Pure) :=
  ∃ (U : Type 1) (t : (Many PUnit.{2} U κ).Val) (n : Point D N κ),
    ordered A V U ∧ Internal V (value F d n) ∧
    Tree.Eqv (value F d n) (A.pure (Many PUnit.{2} U κ) t) ∧
    ∀ i : E, ∃ j b, t.data j = b.val ∧ incidence A F w i b

def requests (V : Type u) [Language V] (E : Type 1) :=
  ∀ w : V, ∃ x : Point D N κ, Read (value F d x) w ∧
    ((∀ k : E, ∃ b, incidence A F (value F d x) k b) → pool A F d V E (value F d x))

def lists (B : V) :=
  ∀ z : V, ∃ (A : Dictionary) (E : Type 1) (x t : Point D N κ),
    Displays A (L κ) (Atomic.child F) (el B) ∧
    Read (value F d x) z ∧ Internal V (value F d t) ∧ ordered A V E ∧
      PartialList A E (value F d x) (isChild A F) (value F d t) ∧ requests A F d V E

variable {A F d}

theorem order (h : indexedBy A E a l) : Indexing A E a l := by
  obtain ⟨o,x,y⟩ := h
  exact Indexing.read x y


theorem candidates (h : Displays A (L κ) (Atomic.child F) (el B))
    (given : requests A F d V E) (m : Indexing A E a l) : Candidates B a := by
  intro r t k
  obtain ⟨w,flip⟩ := transpose t
  obtain ⟨x,v,b⟩ := given w
  have all : ∀ j : E, ∃ y, incidence A F (value F d x) j y := by
    intro j
    obtain ⟨i,u,z⟩ := m.occurs j
    obtain ⟨p,f⟩ := k i u
    obtain ⟨y,g,c⟩ := h.only p (product.mp (t _ f)).2
    exact ⟨⟨y,g⟩,(v.entry c z).mpr ((flip ..).mpr f)⟩
  obtain ⟨U,t,n,⟨s,q,o'⟩,⟨y,u⟩,e,c⟩ := b all
  have o := order o'
  have present : Internal V (A.pure (Many PUnit.{2} U κ) t) := ⟨y,u.change e⟩
  obtain ⟨p,j⟩ := present.list
  refine ⟨s,q,p,o.order,j.functional,?_⟩
  intro i hi
  obtain ⟨a₀,z⟩ := m.only hi
  obtain ⟨b₀,u₀,e',w⟩ := c a₀
  obtain ⟨a',g,v'⟩ := o.occurs b₀
  obtain ⟨a'',y',v'',y₀,ep⟩ := j.listed b₀
  cases v'.unique v''
  rw [e'] at y₀
  exact ⟨a',y',g,ep,(flip ..).mp ((v.entry y₀ z).mp w)⟩

theorem seed (s : lists F d B) : Seed B := by
  intro z
  obtain ⟨A,E,x,t,h,m,⟨g,y⟩,⟨a,l,o⟩,c,r⟩ := s z
  obtain ⟨u,k⟩ := (order o).cover h y m c
  exact ⟨a,l,u,k,candidates h r (order o)⟩

end Evidence
end Material

#print axioms Material.Evidence.seed
