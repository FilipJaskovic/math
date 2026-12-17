import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelPartial
import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelChoice

/-! Internal quotient rows. A row is an actual set in V, and
least representatives are used only when the domain embeds in a
wellordered set. In the other cases the code may leave the row. -/
namespace Material
universe u
variable {V : Type u} [Language V] [Sets V]
open Language Sets

def classAt (e x t : V) := ∀ y, y ∈ t ↔ edge e x y
def rows (d e t : V) := ∃ x, x ∈ d ∧ classAt e x t

variable {d e x y t u a l r : V}
omit [Sets V] in
theorem defined_classAt (e : V) : Defined₂ (classAt e) :=
  fun x t => .all (.iff (.mem .last t.prev) (.edge (.param _) x.prev .last))

namespace Partition
variable (p : Partition d e)
include p

theorem row (x : V) : ∃ t, classAt e x t := by
  obtain ⟨t,k⟩ := formSet d (p:=edge e x) (fun z => .edge (.param _) (.param _) z)
  exact ⟨t,fun _ => (k _).trans ⟨And.right, fun m =>
    ⟨(p.atDomain m).2,m⟩⟩⟩

theorem typed (h : rows d e t) : t ∈ power d := by
  obtain ⟨x,_,k⟩ := h
  exact power_mem.mpr (fun _ z => (p.atDomain ((k _).mp z)).2)

theorem same (h : x ∈ d) (a : classAt e x t) (b : classAt e y u) :
    edge e x y ↔ t = u := by
  constructor
  · intro m
    exact Sets.ext fun z => (a z).trans (Iff.trans
      ⟨p.trans _ _ _ (p.symm _ _ m),p.trans _ _ _ m⟩ (b z).symm)
  rintro rfl
  exact p.symm _ _ ((b _).mp ((a _).mpr (p.refl _ h)))

theorem byRows (i : Injection (rows d e) (el d) r) : ∃ j, Codes d e j := by
  let P x z := x ∈ d ∧ ∃ t, classAt e x t ∧ edge r t z
  have defP : Defined₂ P := fun x z => .and (.mem x (.param _))
    (.ex (.and (defined_classAt e x.prev .last) (.edge (.param _) .last z.prev)))
  obtain ⟨j,_,k⟩ := graph d d defP (by
    rintro _ _ ⟨h,_,_,v⟩
    exact ⟨h,i.dst v⟩)
  refine ⟨j,⟨⟨?_,?_,?_⟩,?_⟩⟩
  · intro x
    constructor
    · intro m
      obtain ⟨t,g⟩ := p.row x
      obtain ⟨z,v⟩ := i.apply ⟨x,m,g⟩
      exact ⟨z,(k ..).mpr ⟨m,t,g,v⟩⟩
    rintro ⟨_,h⟩
    exact ((k ..).mp h).1
  · intro _ _ h
    obtain ⟨_,_,_,v⟩ := (k ..).mp h
    exact i.dst v
  · intro _ _ _ h h'
    obtain ⟨m,_,a,g⟩ := (k ..).mp h
    obtain ⟨_,_,b,v⟩ := (k ..).mp h'
    cases (p.same m a b).mp (p.refl _ m)
    exact i.val g v
  intro _ _ _ _ h h'
  obtain ⟨m,_,a,g⟩ := (k ..).mp h
  obtain ⟨_,_,b,v⟩ := (k ..).mp h'
  rw [p.same m a b]
  constructor
  · rintro rfl
    exact i.val g v
  rintro rfl
  exact i.inj g v

theorem ordered (b : sub d a) (o : OrderOn a l) : ∃ j, Codes d e j := by
  have defP : Defined₂ (fun x => first a l (edge e x)) :=
    defined_first a l (p:=edge e) (fun x y => .edge (.param _) x y)
  obtain ⟨j,_,k⟩ := graph d d (p:=fun x => first a l (edge e x)) defP (fun _ _ h => p.atDomain h.2.1)
  refine ⟨j,⟨⟨?_,?_,?_⟩,?_⟩⟩
  · intro x
    constructor
    · intro m
      obtain ⟨y,h⟩ := o.find (p:=edge e x) (fun z => .edge (.param _) (.param _) z)
        ⟨x,b x m,p.refl x m⟩
      exact ⟨y,(k ..).mpr h⟩
    rintro ⟨_,h⟩
    exact (p.atDomain ((k ..).mp h).2.1).1
  · exact fun _ _ h => (p.atDomain ((k ..).mp h).2.1).2
  · exact fun _ _ _ h h' => o.one ((k ..).mp h) ((k ..).mp h')
  intro x y i z g v
  obtain ⟨m,n,h⟩ := (k ..).mp g
  obtain ⟨s,t,w⟩ := (k ..).mp v
  constructor
  · exact fun e' => o.antisymm _ _ m s (h _ s (p.trans _ _ _ e' t))
      (w _ m (p.trans _ _ _ (p.symm _ _ e') n))
  rintro rfl
  exact p.trans _ _ _ n (p.symm _ _ t)

end Partition
end Material
#print axioms Material.Partition.byRows
#print axioms Material.Partition.ordered
