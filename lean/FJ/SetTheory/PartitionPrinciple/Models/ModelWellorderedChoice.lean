import FJ.SetTheory.PartitionPrinciple.Models.ModelComparison

/-! The lists in the seed axiom suffice for choice along every
wellordered index W. A list used to cover P(W × B) cannot inject
into W, by diagonalization on the partial covering map. -/
namespace Material
universe u
variable {V : Type u} [Language V] [Sets V]
open Language Sets
variable {B W l A m r : V}

def ChoiceWO (V : Type u) [Language V] :=
  ∀ W l : V, OrderOn W l → ∀ Y : V, Selects W Y

theorem Cover.large (c : Cover B (power (prod W B)) A m r) : ¬embeds A W := by
  rintro ⟨f,_,i⟩
  let P z := ∃ a b w y, edge f a w ∧ z = pair w b ∧ edge r (pair a b) y ∧ z ∉ y
  have d : Defined P := fun z => .ex (.ex (.ex (.ex
    (.and (.edge (.param _) Term.last.prev.prev.prev Term.last.prev)
      (.and (.eq z.prev.prev.prev.prev (.pair Term.last.prev Term.last.prev.prev))
        (.and (.edge (.param _) (.pair Term.last.prev.prev.prev Term.last.prev.prev) .last)
          (.neg (.mem z.prev.prev.prev.prev .last))))))))
  obtain ⟨D,h⟩ := formSet (prod W B) d
  have hd : D ∈ power (prod W B) := power_mem.mpr (fun _ u => ((h _).mp u).1)
  obtain ⟨a,b,e,t,j⟩ := c.hits D hd
  obtain ⟨w,k⟩ := i.apply e
  have n : pair w b ∉ D := by
    intro z
    obtain ⟨_,a',b',w',y,k',v,j',s⟩ := (h _).mp z
    obtain ⟨rfl,rfl⟩ := pair_eq v
    cases i.inj k k'
    cases c.one _ _ _ j j'
    exact s z
  exact n ((h ..).mpr ⟨product.mpr ⟨i.dst k,t⟩,a,b,w,D,k,rfl,j,n⟩)

theorem Selects.pull {Y : V} (s : Selects A Y) (e : embeds W A) : Selects W Y := by
  intro P d h
  obtain ⟨f,_,i⟩ := e
  rcases Classical.em (∃ x, x ∈ W) with ⟨x,b⟩|b
  · obtain ⟨y,m,_⟩ := h x b
    let Q a z := ∀ v, edge f v a → P v z
    have u : Defined₂ Q := fun a z =>
      .all (.imp (.edge (.param _) .last a.prev) (d .last z.prev))
    have all : ∀ a, a ∈ A → ∃ z, z ∈ Y ∧ Q a z := by
      intro a _
      rcases Classical.em (∃ w, edge f w a) with ⟨w,k⟩|k
      · obtain ⟨z,t,v⟩ := h w (i.src k)
        exact ⟨z,t,fun _ g => i.inj k g ▸ v⟩
      exact ⟨y,m,fun _ g => False.elim (k ⟨_,g⟩)⟩
    obtain ⟨g,v,t⟩ := s Q u all
    let R w z := ∃ a, edge f w a ∧ edge g a z
    have dr : Defined₂ R := fun w z =>
      .ex (.and (.edge (.param _) w.prev .last) (.edge (.param _) .last z.prev))
    obtain ⟨j,_,dv⟩ := graph W Y dr (by
      rintro _ _ ⟨_,k,l⟩
      exact ⟨i.src k,v.dst l⟩)
    refine ⟨j,⟨?_,?_,?_⟩,?_⟩
    · intro w
      constructor
      · intro u
        obtain ⟨a,k⟩ := i.apply u
        obtain ⟨z,l⟩ := v.apply (i.dst k)
        exact ⟨z,(dv ..).mpr ⟨a,k,l⟩⟩
      rintro ⟨_,q⟩
      obtain ⟨_,k,_⟩ := (dv ..).mp q
      exact i.src k
    · intro _ _ q
      obtain ⟨_,_,l⟩ := (dv ..).mp q
      exact v.dst l
    · intro _ _ _ q q'
      obtain ⟨_,k,l⟩ := (dv ..).mp q
      obtain ⟨_,k',l'⟩ := (dv ..).mp q'
      cases i.val k k'
      exact v.val l l'
    intro _ _ q
    obtain ⟨_,k,l⟩ := (dv ..).mp q
    exact t _ _ l _ k
  obtain ⟨r,_,j⟩ := formTable W Y d
  have n : ∀ x y, edge r x y → False := fun _ _ k => b ⟨_,((j ..).mp k).1⟩
  exact ⟨r,⟨fun _ => ⟨fun v => False.elim (b ⟨_,v⟩),fun ⟨_,q⟩ => False.elim (n _ _ q)⟩,
    fun _ _ q => False.elim (n _ _ q),fun _ _ _ q _ => False.elim (n _ _ q)⟩,
    fun _ _ q => False.elim (n _ _ q)⟩

theorem Seed.choiceWO (s : Seed B) : ChoiceWO V := by
  intro W l o Y
  obtain ⟨A,m,r,c,d⟩ := s (power (prod W B))
  exact Selects.pull (s.choice d Y) ((o.compare c.order).resolve_right c.large)

end Material
#print axioms Material.Seed.choiceWO
