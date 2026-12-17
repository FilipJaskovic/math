import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelCheckOrder
import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelQuotient

/-! In the small alternative the data are a wellordered list of
labels covering the input, possibly with repetitions. -/
namespace Material
open SymmetricTree
open Language Sets
universe u
variable {V : Type u} [Language V] [Sets V]

open DiagramForcing

variable {a l r d e : V}
theorem Partition.listed (p : Partition d e) (o : OrderOn a l) (s : single r)
    (k : ∀ x, x ∈ d → ∃ i, i ∈ a ∧ edge r i x) : ∃ j, Codes d e j := by
  let Q x i := ∃ y, edge r i y ∧ edge e x y
  have dq : Defined₂ Q := fun x i => .ex (.and (.edge (.param _) i.prev .last)
    (.edge (.param _) x.prev .last))
  let P x y := ∃ i, first a l (Q x) i ∧ edge r i y
  have dp : Defined₂ P := fun x y => .ex (.and
    (defined_first a l dq x.prev .last) (.edge (.param _) .last y.prev))
  have related : ∀ x y, P x y → edge e x y := by
    rintro x y ⟨i,⟨_,⟨v,g,w⟩,_⟩,u⟩
    cases s _ _ _ g u
    exact w
  obtain ⟨j,_,b⟩ := graph d d dp (fun _ _ h => p.atDomain (related _ _ h))
  refine ⟨j,⟨⟨?_,?_,?_⟩,?_⟩⟩
  · intro x
    constructor
    · intro m
      obtain ⟨i,h,z⟩ := k _ m
      obtain ⟨v,t⟩ := o.find (p:=Q x) (fun u => dq (.param x) u)
        ⟨i,h,x,z,p.refl _ m⟩
      obtain ⟨y,u,_⟩ := t.2.1
      exact ⟨y,(b ..).mpr ⟨v,t,u⟩⟩
    rintro ⟨_,h⟩
    exact (p.atDomain (related _ _ ((b ..).mp h))).1
  · exact fun _ _ h => (p.atDomain (related _ _ ((b ..).mp h))).2
  · intro _ _ _ h w
    obtain ⟨_,u,y⟩ := (b ..).mp h
    obtain ⟨_,v,z⟩ := (b ..).mp w
    cases o.one u v
    exact s _ _ _ y z
  intro x y v w h m
  have f := related _ _ ((b ..).mp h)
  have g := related _ _ ((b ..).mp m)
  constructor
  · intro n
    obtain ⟨i,u,r₁⟩ := (b ..).mp h
    obtain ⟨t,z,r₂⟩ := (b ..).mp m
    have eq : i = t := o.antisymm _ _ u.1 z.1
      (u.2.2 _ z.1 ⟨_,r₂,p.trans _ _ _ n g⟩)
      (z.2.2 _ u.1 ⟨_,r₁,p.trans _ _ _ (p.symm _ _ n) f⟩)
    cases eq
    exact s _ _ _ r₁ r₂
  rintro rfl
  exact p.trans _ _ _ f (p.symm _ _ g)

variable [Pairing V] {A : Dictionary} {E : Type 1} {u : Form} {P : u.Val → Prop}
    {f : E → u.Val}

theorem Displays.old (h : Displays A u P (el d)) (p : Partition d e)
    (i : Indexing A E a l) (z : Read (enumerate A u f) r)
    (k : ∀ v, P v → ∃ j, f j = v) : ∃ j, Codes d e j := by
  apply p.listed i.order z.functional
  intro x m
  obtain ⟨v,t,c⟩ := h.only _ m
  obtain ⟨j,rfl⟩ := k _ t
  obtain ⟨y,n,w⟩ := i.occurs j
  obtain ⟨_,_,b,g,e⟩ := z.listed j
  cases c.unique g
  cases w.unique b
  exact ⟨y,n,e⟩

end Material
#print axioms Material.Displays.old
