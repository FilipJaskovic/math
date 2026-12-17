import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelMaps

/-! Quotient codes and reversals inside the model. A quotient code
assigns one point of the domain to each class, without requiring that
the point belong to that class. -/
namespace Material
universe u
variable {V : Type u} [Language V] [Sets V]
open Language Sets

def dom (r x : V) := ∃ y, edge r x y
def ran (r y : V) := ∃ x, edge r x y

def kernel (r a b : V) := ∃ z, edge r a z ∧ edge r b z

structure Partition (d e : V) : Prop where
  bounded : sub e (prod d d)
  refl : ∀ x, x ∈ d → edge e x x
  symm : ∀ x y, edge e x y → edge e y x
  trans : ∀ x y z, edge e x y → edge e y z → edge e x z

structure Codes (d e j : V) : Prop extends Maps (el d) (el d) j where
  detects : ∀ x y a b, edge j x a → edge j y b → (edge e x y ↔ a = b)

def Local (B : V) :=
  ∀ d e, sub d B → Partition d e → ∃ j, Codes d e j

variable {B d e a b x y f r z : V}

omit [Sets V] in
theorem defined_dom (f : V) : Defined (dom f) :=
  fun x => .ex (.edge (.param f) x.prev .last)

omit [Sets V] in
theorem defined_ran (f : V) : Defined (ran f) :=
  fun y => .ex (.edge (.param f) .last y.prev)

omit [Sets V] in
theorem defined_kernel (f : V) : Defined₂ (kernel f) :=
  fun x y => .ex (.and (.edge (.param f) x.prev .last) (.edge (.param f) y.prev .last))

theorem Partition.atDomain (p : Partition d e) (m : edge e x y) : x ∈ d ∧ y ∈ d :=
  product.mp (p.bounded _ m)

theorem kernel_partition (l : single r) (d : V) (m : ∀ x, x ∈ d ↔ dom r x) :
    ∃ e : V, Partition d e ∧ ∀ x y, edge e x y ↔ kernel r x y := by
  obtain ⟨e,b,k⟩ := graph d d (defined_kernel r) (by
    rintro a c ⟨z,u,v⟩
    exact ⟨(m _).mpr ⟨z,u⟩,(m _).mpr ⟨z,v⟩⟩)
  refine ⟨e,⟨b,?_,?_,?_⟩,k⟩
  · intro a h
    obtain ⟨z,o⟩ := (m _).mp h
    exact (k ..).mpr ⟨z,o,o⟩
  · intro _ _ h
    obtain ⟨z,u,v⟩ := (k ..).mp h
    exact (k ..).mpr ⟨z,v,u⟩
  intro _ _ _ h t
  obtain ⟨z,u,v⟩ := (k ..).mp h
  obtain ⟨w,g,p⟩ := (k ..).mp t
  cases l _ _ _ v g
  exact (k ..).mpr ⟨z,u,p⟩

theorem Local.partial (h : Local B) (l : single r)
    (u : ∀ x y, edge r x y → x ∈ B ∧ y ∈ z) :
    ∃ j, Injection (ran r) (dom r) j := by
  obtain ⟨d,k⟩ := formSet B (defined_dom r)
  have m : ∀ x, x ∈ d ↔ dom r x := fun x =>
    (k x).trans ⟨And.right,fun ⟨y,v⟩ => ⟨(u _ _ v).1,y,v⟩⟩
  obtain ⟨e,p,i⟩ := kernel_partition l d m
  obtain ⟨a,g⟩ := h d e (fun _ s => ((k _).mp s).1) p
  let P y b := ∃ x, edge r x y ∧ edge a x b
  have defP : Defined₂ P := fun v w => .ex (.and (.edge (.param _) .last v.prev)
    (.edge (.param _) .last w.prev))
  obtain ⟨j,_,t⟩ := graph z d defP (by
    rintro _ _ ⟨_,q,s⟩
    exact ⟨(u _ _ q).2,g.dst s⟩)
  refine ⟨j,⟨⟨?_,?_,?_⟩,?_⟩⟩
  · intro y
    constructor
    · rintro ⟨x,v⟩
      obtain ⟨b,w⟩ := g.apply ((m _).mpr ⟨_,v⟩)
      exact ⟨b,(t ..).mpr ⟨_,v,w⟩⟩
    rintro ⟨b,w⟩
    obtain ⟨x,v,_⟩ := (t ..).mp w
    exact ⟨x,v⟩
  · intro _ _ w
    obtain ⟨_,_,s⟩ := (t ..).mp w
    exact (m _).mp (g.dst s)
  · intro _ _ _ v w
    obtain ⟨_,r₁,a₁⟩ := (t ..).mp v
    obtain ⟨_,r₂,a₂⟩ := (t ..).mp w
    exact (g.detects _ _ _ _ a₁ a₂).mp ((i ..).mpr ⟨_,r₁,r₂⟩)
  intro _ _ _ v w
  obtain ⟨_,r₁,a₁⟩ := (t ..).mp v
  obtain ⟨_,r₂,a₂⟩ := (t ..).mp w
  obtain ⟨_,x,y⟩ := (i ..).mp ((g.detects _ _ _ _ a₁ a₂).mpr rfl)
  exact (l _ _ _ r₁ x).trans (l _ _ _ y r₂)

end Material
#print axioms Material.Local.partial
