import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelConclusion

/-! State the obstruction using the projection itself and its actual
fibres. The graph forgetting the tag is one-to-one since each child
has a unique parent. -/
namespace Material
open Language Sets
universe u
variable {V : Type u} [Language V] [Sets V]

def BadPartition (B H : V) := bijects (prod H H) H ∧
  (∃ r, sub r (prod B H) ∧ Maps (el B) (el H) r ∧ Onto (el H) r ∧
    ∀ i, i ∈ H → ∃ U, children r i U ∧ bijects U H) ∧
  ¬embeds B (prod H H)

variable {B H r : V}

theorem diagonal (H : V) : embeds H (prod H H) := by
  let p (x y : V) := x ∈ H ∧ y = pair x x
  have a : Defined₂ p := fun x y => .and (.mem x (.param _)) (.eq y (.pair x x))
  obtain ⟨f,t,k⟩ := graph H (prod H H) a (by
    rintro _ _ ⟨u,rfl⟩
    exact ⟨u,product.mpr ⟨u,u⟩⟩)
  refine ⟨f,t,⟨⟨?_,fun _ _ h => (product.mp (t _ h)).2,?_⟩,?_⟩⟩
  · intro x
    exact ⟨fun v => ⟨_,(k ..).mpr ⟨v,rfl⟩⟩,fun ⟨_,h⟩ => ((k ..).mp h).1⟩
  · exact fun _ _ _ v w => ((k ..).mp v).2.trans ((k ..).mp w).2.symm
  exact fun _ _ _ v w => (pair_eq (((k ..).mp v).2.symm.trans ((k ..).mp w).2)).1

theorem untag (m : Maps (el B) (el H) r) :
    ∃ f, Injection (tagged H r) (el B) f := by
  let p (z x : V) := ∃ i, edge r x i ∧ z = pair i x
  have a : Defined₂ p := fun z x => .ex (.and (.edge (.param _) x.prev .last)
    (.eq z.prev (.pair .last x.prev)))
  obtain ⟨f,t,k⟩ := graph (prod H B) B a (by
    rintro _ _ ⟨i,h,rfl⟩
    exact ⟨product.mpr ⟨m.dst h,m.src h⟩,m.src h⟩)
  refine ⟨f,⟨⟨?_,fun _ _ h => (product.mp (t _ h)).2,?_⟩,?_⟩⟩
  · intro z
    constructor
    · rintro ⟨i,b,_,h,w⟩
      exact ⟨b,(k ..).mpr ⟨i,h,w⟩⟩
    rintro ⟨b,h⟩
    obtain ⟨i,u,v⟩ := (k ..).mp h
    exact ⟨i,b,m.dst u,u,v⟩
  · intro z x y u v
    obtain ⟨_,_,b⟩ := (k ..).mp u
    obtain ⟨_,_,c⟩ := (k ..).mp v
    exact (pair_eq (b.symm.trans c)).2
  intro _ _ _ u v
  obtain ⟨_,w,rfl⟩ := (k ..).mp u
  obtain ⟨_,l,rfl⟩ := (k ..).mp v
  rw [m.val w l]

theorem untagGap (m : Maps (el B) (el H) r) (g : Gap H r) :
    ¬embeds B (prod H H) := by
  rintro ⟨_,_,h⟩
  obtain ⟨f,t⟩ := untag m
  have bound : ∀ x, tagged H r x → x ∈ prod H B := by
    rintro _ ⟨_,_,i,b,rfl⟩
    exact product.mpr ⟨i,m.src b⟩
  obtain ⟨j,_,v⟩ := t.compose h (b:=prod H H) bound (fun _ k => k)
  exact g j v

theorem badPartition (m : Maps (el B) (el H) r)
    (a : FibreTest H r) (g : Gap H r) (q : embeds (prod H H) H) (z : ∃ x, x ∈ H) :
    BadPartition B H := by
  have em : Bivalent V := fun _ _ => Classical.em _
  refine ⟨cantorBernstein em q (diagonal H),?_,?_⟩
  · obtain ⟨u,s,t⟩ := graph B H (p:=edge r) (fun x y => .edge (.param _) x y)
      (fun _ _ h => ⟨m.src h,m.dst h⟩)
    refine ⟨u,s,m.move (fun _ _ => (t ..).symm),?_,?_⟩
    · intro i b
      obtain ⟨_,_,d,_⟩ := a i b
      obtain ⟨x,y⟩ := z
      obtain ⟨w,v⟩ := d.apply (x:=x) y
      exact ⟨w,(t ..).mpr (d.dst v)⟩
    intro i b
    obtain ⟨f,h,d,l⟩ := a i b
    obtain ⟨U,k⟩ := formSet B (p:=fun x => edge r x i)
      (fun x => .edge (.param _) x (.param _))
    have w (x) : x ∈ U ↔ edge r x i :=
      (k _).trans ⟨And.right,fun v => ⟨m.src v,v⟩⟩
    have e : el U = fun x => edge r x i := funext (fun x => propext (w x))
    rw [← e] at d l
    exact ⟨U,fun x => (w x).trans (t x i).symm,Bernstein.bijection em l d⟩
  exact untagGap m g

end Material
#print axioms Material.badPartition
