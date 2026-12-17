import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelChoice

/-! Extending choice from subsets of the seed to any internal set.
The initial covering maps can be partial. -/
namespace Material
universe u
variable {V : Type u} [Language V] [Sets V]
open Language Sets

structure Cover (B z a l t : V) : Prop where
  order : OrderOn a l
  one : single t
  hits : ∀ x, x ∈ z → ∃ i b, i ∈ a ∧ b ∈ B ∧ edge t (pair i b) x

/-- Only the wellordered index of the particular cover must
admit the indicated lists of candidates. -/
def Seed (B : V) := ∀ z : V, ∃ a l t, Cover B z a l t ∧ Candidates B a

variable {B Y z a l t : V}

omit [Sets V] in
theorem defined_piece {p : V → V → Prop} (A Z r : V) (d : Defined₂ p) :
    Defined₂ (fun x i => ∃ b y, b ∈ A ∧ y ∈ Z ∧ edge r (pair i b) y ∧ p x y) :=
  fun x i => .ex (.ex (.and (.mem Term.last.prev (.param _))
    (.and (.mem .last (.param _))
      (.and (.edge (.param _) (.pair i.prev.prev Term.last.prev) .last)
        (d x.prev.prev .last)))))

theorem Seed.choice (q : Seed B) (c : Candidates B a) (Y : V) :
    Selects a Y := by
  intro P d h
  obtain ⟨s,m,v,u,_⟩ := q Y
  let good x i := ∃ b y, b ∈ B ∧ y ∈ Y ∧ edge v (pair i b) y ∧ P x y
  have dg : Defined₂ good := defined_piece _ _ _ d
  let firstAt x := first s m (good x)
  have df : Defined₂ firstAt := defined_first s m dg
  let hit x b := ∃ i y, firstAt x i ∧ y ∈ Y ∧ edge v (pair i b) y ∧ P x y
  have dh : Defined₂ hit := fun x b => .ex (.ex (.and (df x.prev.prev Term.last.prev)
    (.and (.mem .last (.param _))
      (.and (.edge (.param _) (.pair Term.last.prev b.prev.prev) .last)
        (d x.prev.prev .last)))))
  have all : ∀ x, x ∈ a → ∃ b, b ∈ B ∧ hit x b := by
    intro x e
    obtain ⟨y,g,k⟩ := h x e
    obtain ⟨i,b,f,n,r⟩ := u.hits _ g
    obtain ⟨i',z⟩ := u.order.find (p:=good x) (fun j => dg (.param x) j)
      ⟨i,f,b,y,n,g,r,k⟩
    obtain ⟨b',y',h,j,r',k'⟩ := z.2.1
    exact ⟨b',h,_,y',z,j,r',k'⟩
  obtain ⟨p,w,k⟩ := c.select hit dh all
  let R x y := ∃ i b, firstAt x i ∧ edge p x b ∧ edge v (pair i b) y
  have dr : Defined₂ R := fun x y => .ex (.ex (.and (df x.prev.prev Term.last.prev)
    (.and (.edge (.param _) x.prev.prev .last)
      (.edge (.param _) (.pair Term.last.prev .last) y.prev.prev))))
  obtain ⟨r,_,b⟩ := formTable a Y dr
  refine ⟨r,⟨?_,fun _ _ g => ((b ..).mp g).2.1,?_⟩,?_⟩
  · intro x
    constructor
    · intro g
      obtain ⟨z,i⟩ := w.apply g
      obtain ⟨_,y,l,j,v,_⟩ := k x z i
      exact ⟨y,(b ..).mpr ⟨g,j,_,_,l,i,v⟩⟩
    rintro ⟨_,l⟩
    exact ((b ..).mp l).1
  · intro _ _ _ g j
    obtain ⟨_,_,_,_,f,x,e⟩ := (b ..).mp g
    obtain ⟨_,_,_,_,n,y,t⟩ := (b ..).mp j
    cases u.order.one f n
    cases w.val x y
    exact u.one _ _ _ e t
  intro x y g
  obtain ⟨_,_,_,_,f,i,e⟩ := (b ..).mp g
  obtain ⟨_,_,n,_,p,l⟩ := k _ _ i
  cases u.order.one f n
  cases u.one _ _ _ e p
  exact l

end Material
#print axioms Material.Seed.choice
