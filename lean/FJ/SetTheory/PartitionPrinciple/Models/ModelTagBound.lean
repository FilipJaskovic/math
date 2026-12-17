import FJ.SetTheory.PartitionPrinciple.Models.ModelOccupied

/-! Compress the occupied wellordered coordinates of a putative
embedding. No reverse injection is assumed to respect a fibre. -/
namespace Material
universe u
variable {V : Type u} [Language V] [Sets V]
open Language Sets

namespace Width
variable {W l B H X Y r s f : V}

theorem occupied (i : Injection (el B) (el (prod W H)) f) :
    ∃ X, sub X W ∧ surjects B X ∧ ∀ x w y, edge f x (pair w y) → w ∈ X := by
  let P x w := ∃ y, edge f x (pair w y)
  have dp : Defined₂ P := fun x w => .ex (.edge (.param _) x.prev (.pair w.prev .last))
  obtain ⟨X,d⟩ := formSet W (p:=fun w => ∃ x, P x w) (fun w => .ex (dp .last w.prev))
  have all : ∀ x w, P x w → x ∈ B ∧ w ∈ X := by
    rintro x w ⟨y,k⟩
    exact ⟨i.src k,(d _).mpr ⟨(product.mp (i.dst k)).1,x,y,k⟩⟩
  obtain ⟨t,h,e⟩ := graph B X dp all
  refine ⟨X,fun _ u => ((d _).mp u).1,⟨t,h,⟨?_,fun _ _ a =>
    (all _ _ ((e ..).mp a)).2,?_⟩,?_⟩,fun x w y k => (all x w ⟨y,k⟩).2⟩
  · intro x
    constructor
    · intro a
      obtain ⟨z,b⟩ := i.apply a
      obtain ⟨w,y,_,_,rfl⟩ := prod_mem.mp (i.dst b)
      exact ⟨w,(e ..).mpr ⟨y,b⟩⟩
    rintro ⟨_,g⟩
    exact (all _ _ ((e ..).mp g)).1
  · intro _ _ _ a b
    obtain ⟨_,u⟩ := (e ..).mp a
    obtain ⟨_,v⟩ := (e ..).mp b
    exact (pair_eq (i.val u v)).1
  intro w a
  obtain ⟨_,x,b⟩ := (d _).mp a
  exact ⟨x,(e ..).mpr b⟩

theorem recode (i : Injection (el B) (el (prod W H)) f)
    (bound : ∀ x w y, edge f x (pair w y) → w ∈ X)
    (j : Injection (el X) (el H) s) : embeds B (prod H H) := by
  let P x z := ∃ w y a, edge f x (pair w y) ∧ edge s w a ∧ z = pair a y
  have d : Defined₂ P := fun x z => .ex (.ex (.ex
    (.and (.edge (.param _) x.prev.prev.prev (.pair Term.last.prev.prev Term.last.prev))
      (.and (.edge (.param _) Term.last.prev.prev .last)
        (.eq z.prev.prev.prev (.pair .last Term.last.prev))))))
  obtain ⟨q,h,e⟩ := graph B (prod H H) d (by
    rintro _ _ ⟨_,_,_,u,v,rfl⟩
    exact ⟨i.src u,product.mpr ⟨j.dst v,(product.mp (i.dst u)).2⟩⟩)
  refine ⟨q,h,⟨⟨?_,fun _ _ z => (product.mp (h _ z)).2,?_⟩,?_⟩⟩
  · intro x
    constructor
    · intro a
      obtain ⟨z,b⟩ := i.apply a
      obtain ⟨w,y,_,_,rfl⟩ := prod_mem.mp (i.dst b)
      obtain ⟨c,v⟩ := j.apply (x:=w) (bound _ _ _ b)
      exact ⟨_,(e ..).mpr ⟨w,y,c,b,v,rfl⟩⟩
    rintro ⟨_,v⟩
    exact (product.mp (h _ v)).1
  · intro _ _ _ a b
    obtain ⟨_,_,_,k,l,rfl⟩ := (e ..).mp a
    obtain ⟨_,_,_,k',l',rfl⟩ := (e ..).mp b
    obtain ⟨rfl,rfl⟩ := pair_eq (i.val k k')
    rw [j.val l l']
  intro _ _ _ a b
  obtain ⟨_,_,_,k,l,rfl⟩ := (e ..).mp a
  obtain ⟨_,_,_,k',l',t⟩ := (e ..).mp b
  obtain ⟨rfl,rfl⟩ := pair_eq t
  cases j.inj l l'
  exact i.inj k k'

end Width

theorem BadPartition.noTags {B H W l : V} (h : BadPartition B H) (pp : PP V)
    (ac : ChoiceWO V) (o : OrderOn W l) : ¬embeds B (prod W H) := by
  rintro ⟨f,_,i⟩
  obtain ⟨⟨_,_,sq,_⟩,⟨r,_,p,_,rows⟩,no⟩ := h
  obtain ⟨X,a,b,c⟩ := Width.occupied i
  have ord : OrderOn X l := ⟨fun _ _ u v => o.antisymm _ _ (a _ u) (a _ v),
    fun _ d => o.least _ (fun _ u => a _ (d _ u))⟩
  have small : Width.smallRows B H r := by
    intro y v
    obtain ⟨U,k,g,t,j,_⟩ := rows y v
    have eu : el U = fun z => edge r z y := funext fun z => propext (k z)
    rw [eu] at j
    refine ⟨g,power_mem.mpr ?_,j⟩
    intro z hz
    obtain ⟨x,w,hx,hw,rfl⟩ := prod_mem.mp (t z hz)
    exact product.mpr ⟨p.src ((k x).mp hx),hw⟩
  obtain ⟨_,_,e⟩ := pp _ _ b
  obtain ⟨_,_,j⟩ := Width.project pp ac ord e p small
  obtain ⟨_,_,u⟩ := j.compose sq (a:=X) (b:=H) (fun _ z => z) (fun _ z => z)
  exact no (Width.recode i c u)

end Material
#print axioms Material.BadPartition.noTags
