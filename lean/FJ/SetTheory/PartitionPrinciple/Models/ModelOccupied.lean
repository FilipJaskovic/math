import FJ.SetTheory.PartitionPrinciple.Models.ModelWellorderedChoice
import FJ.SetTheory.PartitionPrinciple.Models.ModelPartitionGap

/-! Every wellordered subset of the larger total injects into H².
First reverse the map onto the occupied parents. This puts that
family of fibre injections under wellordered choice. -/
namespace Material
universe u
variable {V : Type u} [Language V] [Sets V]
open Language Sets

namespace Width
variable {W l B H X Y r s f : V}

def smallRows (B H r : V) := ∀ i, i ∈ H →
  ∃ g, g ∈ power (prod B H) ∧ Injection (fun z => edge r z i) (el H) g

theorem parentImage (i : Injection (el X) (el B) s)
    (p : Maps (el B) (el H) r) :
    ∃ Y, sub Y H ∧ surjects X Y ∧
      ∀ x b y, edge s x b → edge r b y → y ∈ Y := by
  let P x y := ∃ b, edge s x b ∧ edge r b y
  have d : Defined₂ P := fun x y => .ex
    (.and (.edge (.param _) x.prev .last) (.edge (.param _) .last y.prev))
  obtain ⟨Y,t⟩ := formSet H (p:=fun y => ∃ x, P x y) (fun y => .ex (d .last y.prev))
  have all : ∀ x y, P x y → x ∈ X ∧ y ∈ Y := by
    rintro x y ⟨b,k,h⟩
    exact ⟨i.src k,(t _).mpr ⟨p.dst h,x,b,k,h⟩⟩
  obtain ⟨f,h,g⟩ := graph X Y d all
  refine ⟨Y,fun _ u => ((t _).mp u).1,⟨f,h,⟨?_,fun _ _ a =>
    (all _ _ ((g ..).mp a)).2,?_⟩,?_⟩,fun x b y a c => (all x y ⟨b,a,c⟩).2⟩
  · intro x
    constructor
    · intro k
      obtain ⟨b,u⟩ := i.apply k
      obtain ⟨y,v⟩ := p.apply (i.dst u)
      exact ⟨y,(g ..).mpr ⟨b,u,v⟩⟩
    rintro ⟨_,k⟩
    exact (all _ _ ((g ..).mp k)).1
  · intro _ _ _ u v
    obtain ⟨_,a,b⟩ := (g ..).mp u
    obtain ⟨_,c,d⟩ := (g ..).mp v
    cases i.val a c
    exact p.val b d
  intro y k
  obtain ⟨_,x,e⟩ := (t _).mp k
  exact ⟨x,(g ..).mpr e⟩

theorem project (pp : PP V) (ac : ChoiceWO V) (o : OrderOn X l)
    (i : Injection (el X) (el B) s) (p : Maps (el B) (el H) r)
    (small : smallRows B H r) : embeds X (prod H H) := by
  obtain ⟨Y,b,u,v⟩ := parentImage i p
  have a := Selects.pull (ac X l o (power (prod B H))) (pp _ _ u)
  let row y x := edge r x y
  have d : Defined₂ row := fun y x => .edge (.param _) x y
  have t : Defined₂ (fun _ z => z ∈ H) := fun _ z => .mem z (.param _)
  obtain ⟨g,h,k⟩ := a _ (defined_inj (p:=row) (q:=fun _ => el H) d t) (fun y j => small _ (b y j))
  let P x z := ∃ w y j c, edge s x w ∧ edge r w y ∧ edge g y j ∧ edge j w c ∧ z = pair y c
  have dp : Defined₂ P := fun x z => .ex (.ex (.ex (.ex
    (.and (.edge (.param _) x.prev.prev.prev.prev Term.last.prev.prev.prev)
      (.and (.edge (.param _) Term.last.prev.prev.prev Term.last.prev.prev)
        (.and (.edge (.param _) Term.last.prev.prev Term.last.prev)
          (.and (.edge Term.last.prev Term.last.prev.prev.prev .last)
            (.eq z.prev.prev.prev.prev (.pair Term.last.prev.prev .last)))))))))
  obtain ⟨q,hq,w⟩ := graph X (prod H H) dp (by
    rintro _ _ ⟨_,_,_,_,a,c,e,f,rfl⟩
    exact ⟨i.src a,product.mpr ⟨p.dst c,(k _ _ e).dst f⟩⟩)
  refine ⟨q,hq,⟨⟨?_,fun _ _ z => (product.mp (hq _ z)).2,?_⟩,?_⟩⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨c,l⟩ := i.apply hx
      obtain ⟨y,m⟩ := p.apply (i.dst l)
      obtain ⟨j,n⟩ := h.apply (x:=y) (v x c y l m)
      obtain ⟨z,e⟩ := (k _ _ n).apply (x:=c) m
      exact ⟨_,(w ..).mpr ⟨c,y,j,z,l,m,n,e,rfl⟩⟩
    rintro ⟨_,a⟩
    exact (product.mp (hq _ a)).1
  · intro _ _ _ a b
    obtain ⟨_,_,_,_,m,n,l,r,rfl⟩ := (w ..).mp a
    obtain ⟨_,_,_,_,m',n',l',r',rfl⟩ := (w ..).mp b
    cases i.val m m'
    cases p.val n n'
    cases h.val l l'
    rw [(k _ _ l).val r r']
  intro _ _ _ a b
  obtain ⟨_,_,_,_,m,_,l,r,rfl⟩ := (w ..).mp a
  obtain ⟨_,_,_,_,m',_,l',r',e⟩ := (w ..).mp b
  obtain ⟨rfl,rfl⟩ := pair_eq e
  cases h.val l l'
  cases (k _ _ l).inj r r'
  exact i.inj m m'

end Width
end Material
#print axioms Material.Width.project
