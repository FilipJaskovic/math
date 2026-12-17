import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelPartial

/-! A partial image of the seed inherits the reversal property. Every
auxiliary graph is obtained using Separation on a named product. -/
namespace Material
universe u
variable {V : Type u} [Language V] [Sets V]
open Language Sets

def applies (r f y : V) := ∃ z, ran r z ∧ edge f z y

variable {B Y Z f r : V}

theorem Local.transfer (h : Local B)
    (l : single r) (u : ∀ x y, edge r x y → x ∈ B ∧ y ∈ Z)
    (s : Maps (el Z) (el Y) f) :
    ∃ j, sub j (prod Y Z) ∧ Injection (applies r f) (ran r) j := by
  obtain ⟨a,k⟩ := h.partial l u
  have range : ∀ z, ran r z → z ∈ Z := fun _ ⟨_,e⟩ => (u _ _ e).2
  have base : ∀ i, dom r i → i ∈ B := fun _ ⟨_,e⟩ => (u _ _ e).1
  let P i y := ∃ z, edge a z i ∧ edge f z y
  have defP : Defined₂ P := fun x y => .ex (.and (.edge (.param _) .last x.prev)
    (.edge (.param _) .last y.prev))
  obtain ⟨c,_,v⟩ := graph B Y defP (by
    rintro _ _ ⟨_,x,y⟩
    exact ⟨base _ (k.dst x),s.dst y⟩)
  have one : single c := by
    intro _ _ _ i j
    obtain ⟨_,x,y⟩ := (v ..).mp i
    obtain ⟨_,a,b⟩ := (v ..).mp j
    cases k.inj x a
    exact s.val y b
  have inside : ∀ x y, edge c x y → x ∈ B ∧ y ∈ Y := by
    intro _ _ e
    obtain ⟨_,x,y⟩ := (v ..).mp e
    exact ⟨base _ (k.dst x),s.dst y⟩
  obtain ⟨w,o⟩ := h.partial one inside
  have forward : ∀ y, applies r f y ↔ ran c y := by
    intro y
    constructor
    · rintro ⟨z,h,e⟩
      obtain ⟨i,b⟩ := k.apply h
      exact ⟨i,(v ..).mpr ⟨_,b,e⟩⟩
    rintro ⟨i,b⟩
    obtain ⟨z,d,g⟩ := (v ..).mp b
    exact ⟨z,k.src d,g⟩
  let T y z := ∃ i, edge w y i ∧ edge a z i
  have defT : Defined₂ T := fun x y => .ex (.and (.edge (.param _) x.prev .last)
    (.edge (.param _) y.prev .last))
  obtain ⟨j,b,t⟩ := graph Y Z defT (by
    rintro _ _ ⟨_,x,y⟩
    obtain ⟨_,e⟩ := o.src x
    exact ⟨(inside _ _ e).2,range _ (k.src y)⟩)
  refine ⟨j,b,⟨⟨?_,?_,?_⟩,?_⟩⟩
  · intro y
    rw [forward]
    constructor
    · intro e
      obtain ⟨i,m⟩ := o.apply e
      obtain ⟨_,g⟩ := o.dst m
      obtain ⟨z,a,_⟩ := (v ..).mp g
      exact ⟨z,(t ..).mpr ⟨i,m,a⟩⟩
    rintro ⟨_,e⟩
    obtain ⟨_,x,_⟩ := (t ..).mp e
    exact o.src x
  · intro _ _ e
    obtain ⟨_,_,q⟩ := (t ..).mp e
    exact k.src q
  · intro _ _ _ i j
    obtain ⟨_,x,y⟩ := (t ..).mp i
    obtain ⟨_,a,b⟩ := (t ..).mp j
    cases o.val x a
    exact k.inj y b
  intro _ _ _ i j
  obtain ⟨_,x,y⟩ := (t ..).mp i
  obtain ⟨_,a,b⟩ := (t ..).mp j
  cases k.val y b
  exact o.inj x a

end Material
#print axioms Material.Local.transfer
