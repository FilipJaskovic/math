import FJ.SetTheory.PartitionPrinciple.Cardinals.Powers
import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelPP
import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelQuotient

/-! The local quotient criterion in §2, with surjections from wellordered
multiples of the seed. No choice on the fibres of a quotient is required. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V] [Base V]


variable {S B X I l r : V}

def SVC (S : V) := Inh S ∧ ∀ X, Inh X → ∃ I, WO I ∧ surjects (I ⊗ S) X

omit [Base V] in
theorem candidates (ac : ChoiceWO V) (o : OrderOn I l) (B : V) : Candidates B I := by
  intro f b m
  obtain ⟨p,k,w⟩ := ac I l o B (edge f) (fun x y => .edge (.param _) x y)
    (fun x v => by
      obtain ⟨y,u⟩ := m x v
      exact ⟨_,(product.mp (b _ u)).2,u⟩)
  refine ⟨I,l,p,o,k.unique,fun i v => ?_⟩
  obtain ⟨y,t⟩ := k.apply v
  exact ⟨i,y,v,t,w _ _ t⟩

theorem SVC.seed (t : SVC S) (ac : ChoiceWO V) : Seed S := by
  intro Z
  by_cases a : Inh Z
  · obtain ⟨I,⟨l,o⟩,g,b,m,u⟩ := t.2 Z a
    refine ⟨I,l,g,⟨o,m.unique,?_⟩,candidates ac o _⟩
    intro y v
    obtain ⟨z,k⟩ := u _ v
    obtain ⟨i,x,h,w,rfl⟩ := prod_mem.mp (m.src k)
    exact ⟨_,_,h,w,k⟩
  obtain ⟨l,o⟩ := wo_nil (V:=V)
  exact ⟨nil,l,nil,⟨o,fun _ _ _ v _ => (not_nil _ v).elim,
    fun y m => (a ⟨y,m⟩).elim⟩,candidates ac o _⟩

theorem moveSeed (s : Seed S) (e : B ≈ₛ S) : Seed B := by
  obtain ⟨g,_,k,b⟩ := e.bij
  intro Z
  obtain ⟨I,l,r,c,_⟩ := s Z
  let F z := ev r (pair (left z) (ev g (right z)))
  have d : Fn F := fun z => fnEv r (z.left.pair (fnEv g z.right))
  obtain ⟨j,⟨_,_,m⟩,a⟩ := toGraph (I ⊗ B) d
  refine ⟨I,l,j,⟨c.order,m.unique,?_⟩,candidates s.choiceWO c.order _⟩
  intro z v
  obtain ⟨i,x,y,u,t⟩ := c.hits z v
  obtain ⟨w,q⟩ := b _ u
  refine ⟨i,w,y,k.src q,(a ..).mpr ⟨product.mpr ⟨y,k.src q⟩,?_⟩⟩
  simp only [F,left_pair,right_pair,value k.unique q,value c.one t]

/-- The quotient is an ordinary material set of classes. -/
def quotient (D E : V) := cut (power D) (rows D E)

theorem classMem {D E z : V} (p : Partition D E) :
    z ∈ quotient D E ↔ rows D E z := by
  have w : Pred (rows D E) := fun t =>
    .ex (.and (Expr.last.mem (.const D)) (.all (.iff (Expr.last.mem t.prev.prev)
      ((Expr.const E).edge Expr.last.prev Expr.last))))
  exact (mem_cut w).trans ⟨And.right,fun h => ⟨p.typed h,h⟩⟩

theorem quotientMap {D E : V} (p : Partition D E) : surjects D (quotient D E) := by
  obtain ⟨f,s,u⟩ := formTable D (quotient D E) (defined_classAt E)
  refine ⟨f,s,⟨?_,fun _ _ k => ((u ..).mp k).2.1,?_⟩,?_⟩
  · intro x
    refine ⟨fun m => ?_,fun ⟨_,t⟩ => ((u ..).mp t).1⟩
    obtain ⟨y,w⟩ := p.row x
    exact ⟨_,(u ..).mpr ⟨m,(classMem p).mpr ⟨x,m,w⟩,w⟩⟩
  · intro _ _ _ a b
    exact Sets.ext fun z => (((u ..).mp a).2.2 z).trans (((u ..).mp b).2.2 z).symm
  intro y m
  obtain ⟨x,h,k⟩ := (classMem p).mp m
  exact ⟨_,(u ..).mpr ⟨h,m,k⟩⟩

theorem criterion (s : Seed S) :
    PP V ↔ ∀ D E, sub D S → Partition D E → quotient D E ≼ D := by
  refine ⟨fun g _ _ _ p => g _ _ (quotientMap p),fun g => Material.pp s ?_⟩
  intro D E h p
  obtain ⟨r,_,m⟩ := g _ _ h p
  have k : el (quotient D E) = rows D E := funext fun _ => propext (classMem p)
  rw [k] at m
  exact p.byRows m

/-- Lemma 2.1. -/
theorem localQuotients (ac : ChoiceWO V) (s : SVC S) :
    PP V ↔ ∀ D E, sub D S → Partition D E → quotient D E ≼ D :=
  criterion (s.seed ac)

end
end Material.Cardinals
