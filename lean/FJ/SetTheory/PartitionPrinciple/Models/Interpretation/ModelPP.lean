import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelSlices

/-! The unrestricted Partition Principle with set variables only.
In particular the second cover uses the model's own power set. -/
namespace Material
universe u
variable {V : Type u} [Language V] [Sets V]
open Language Sets

namespace Slices
variable (s : Slices V)

theorem assemble (seed : Seed s.B) (c : Candidates s.B s.a) (loc : Local s.B) :
    embeds s.Y s.Z := by
  obtain ⟨r,v,w⟩ := seed.choice c (power (prod s.Y s.Z))
    (fun i j => Injection (s.assigned i) (s.piece i) j)
    (defined_inj s.assignedDef s.pieceDef) (fun i _ => s.reverse loc i)
  let P y z := ∃ i j, edge r i j ∧ edge j y z
  have h : Defined₂ P := fun y z => .ex (.ex
    (.and (.edge (.param _) Term.last.prev .last) (.edge .last y.prev.prev z.prev.prev)))
  obtain ⟨l,q,t⟩ := graph s.Y s.Z h (by
    rintro _ _ ⟨_,_,e,f⟩
    exact ⟨s.within ((w _ _ e).src f),s.inside ((w _ _ e).dst f)⟩)
  refine ⟨l,q,⟨⟨?_,?_,?_⟩,?_⟩⟩
  · intro y
    constructor
    · intro g
      obtain ⟨i,k⟩ := s.all g
      obtain ⟨j,u⟩ := v.apply k.1
      obtain ⟨z,e⟩ := (w _ _ u).apply k
      exact ⟨z,(t ..).mpr ⟨i,j,u,e⟩⟩
    rintro ⟨z,e⟩
    obtain ⟨_,_,a,b⟩ := (t ..).mp e
    exact s.within ((w _ _ a).src b)
  · intro _ _ e
    obtain ⟨_,_,a,b⟩ := (t ..).mp e
    exact s.inside ((w _ _ a).dst b)
  · intro _ _ _ a b
    obtain ⟨_,_,e,f⟩ := (t ..).mp a
    obtain ⟨_,_,g,i⟩ := (t ..).mp b
    cases s.unique ((w _ _ e).src f) ((w _ _ g).src i)
    cases v.val e g
    exact (w _ _ e).val f i
  intro _ _ _ a b
  obtain ⟨_,_,e,f⟩ := (t ..).mp a
  obtain ⟨_,_,g,i⟩ := (t ..).mp b
  cases s.disjoint ((w _ _ e).dst f) ((w _ _ g).dst i)
  cases v.val e g
  exact (w _ _ e).inj f i

end Slices

theorem pp {B : V} (s : Seed B) (l : Local B) : PP V := by
  rintro Z Y ⟨f,_,k,h⟩
  obtain ⟨a,o,t,v,c⟩ := s Z
  exact (Slices.mk B Z Y a o t f v h k).assemble s c l

end Material
#print axioms Material.pp
