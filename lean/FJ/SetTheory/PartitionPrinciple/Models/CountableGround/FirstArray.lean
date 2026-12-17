import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.ArraySize
import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.IndexedModel

/-! At the first reduction there can be uncountably many binary
tests. Proper initial segments of the row length and the domains
of individual binary conditions are small in the same sense. -/
namespace CountableGround
open DiagramForcing LocalClasses
open DiagramStage.Construction
open HorizontalSuffix (Thin lt)
open LiftedProbe (Order)
noncomputable section
variable {D I κ P K A : Type 1}
namespace First

def agrees (v : A → Bits I κ) :=
  ∀ a b, (v a).Extends (v b) ∨ (v b).Extends (v a)

theorem equalBit (v : A → Bits I κ) (h : agrees v) {a b : A} {i j r t}
    (u : (v a).bit i j r) (w : (v b).bit i j t) : r = t := by
  rcases h a b with x|x
  · exact (v b).clear (x _ _ _ u) w
  exact (v a).clear u (x _ _ _ w)

theorem jointly (s : ShortDomain κ A) (v : A → Bits I κ) (h : agrees v) :
    ∃ c, ∀ i, (v i).Extends c := by
  refine ⟨⟨fun i j r => ∃ a, (v a).bit i j r,?_,?_⟩,fun a _ _ _ e => ⟨a,e⟩⟩
  · rintro i j r t ⟨a,u⟩ ⟨b,w⟩
    exact equalBit v h u w
  exact Bits.unionSmall s v

theorem read (v : A → Bits I κ) (h : agrees v) :
    ∃ F, ∀ i, (v i).Read F := by
  classical
  refine ⟨fun i j => if ∃ a, (v a).bit i j true then true else false,?_⟩
  intro a i j b t
  dsimp only
  split
  · rename_i w
    obtain ⟨e,u⟩ := w
    exact equalBit v h u t
  rename_i w
  cases b
  · rfl
  exact (w ⟨a,t⟩).elim

variable [ArraySize]
abbrev Below (i : ArraySize.K) := {j // lt j i}

variable {b : K → Bits I ArraySize.K}
def total (b : K → Bits I κ) := ∀ c, ∃ k, b k = c
variable (s : Schedule K (grows b)) (base : Bits I ArraySize.K)

def meetsAt (e : Subtype s.tested → ArraySize.K) (i : ArraySize.K)
    (v : Below i → K) (p : K) :=
  (∀ j, grows b (v j) p) ∧ base.Extends (b p) ∧ ∀ r, e r = i → r.val p

theorem can (h : total b) {e : Subtype s.tested → ArraySize.K}
    (a : Function.Injective e) (i : ArraySize.K) (v : Below i → K)
    (l : agrees (b ∘ v)) (a₀ : ∀ j, base.Extends (b (v j))) :
    ∃ p, meetsAt s base e i v p := by
  have rooted : ∃ c, (∀ j, (b (v j)).Extends c) ∧ base.Extends c := by
    by_cases w : Nonempty (Below i)
    · obtain ⟨c,z⟩ := jointly (ArraySize.short i) _ l
      obtain ⟨j⟩ := w
      exact ⟨c,z,(a₀ j).next (z j)⟩
    exact ⟨base,fun j => (w ⟨j⟩).elim,Bits.Extends.self _⟩
  obtain ⟨c,z,b₀⟩ := rooted
  obtain ⟨p,rfl⟩ := h c
  by_cases t : ∃ r, e r = i
  · obtain ⟨r,o⟩ := t
    obtain ⟨q,j,d⟩ := s.dense _ r.property p
    refine ⟨q,fun k => (z k).next j,b₀.next j,?_⟩
    intro m w
    rwa [a (w.trans o.symm)]
  exact ⟨p,z,b₀,fun r k => (t ⟨r,k⟩).elim⟩


theorem between (v : ArraySize.K → K) : ∀ i j, (∀ m, lt m i → grows b (v m) (v i)) →
    (∀ m, lt m j → grows b (v m) (v j)) →
    grows b (v i) (v j) ∨ grows b (v j) (v i) := by
  intro i j a d
  rcases ArraySize.total i j with z|e|z
  · exact .inl (d i z)
  · subst j
    exact .inl (Bits.Extends.self _)
  exact .inr (a j z)

theorem array (h : total b) (k : Size ArraySize.K (Subtype s.tested)) :
    ∃ F, base.Read F ∧ s.met (compatible b F) := by
  classical
  obtain ⟨e,a⟩ := k
  obtain ⟨p,_⟩ := h (ProductName.emptyBits I ArraySize.K)
  let f (i : ArraySize.K) (v : ∀ j, lt j i → K) :=
    if w : ∃ q, meetsAt s base e i (fun j => v j.val j.property) q
      then Classical.choose w else p
  let z := ArraySize.calendar.wf
  let v := z.fix (C:=fun _ => K) f
  have ok (i : ArraySize.K) : meetsAt s base e i (fun j => v j.val) (v i) := by
    induction i using z.induction with
    | h i ih =>
      have m (j : Below i) (t : ArraySize.K) (u : lt t j.val) :
          grows b (v t) (v j.val) := (ih j.val j.property).1 ⟨t,u⟩
      have l : agrees (b ∘ (fun j : Below i => v j.val)) :=
        fun j t => between v _ _ (m j) (m t)
      have w := can s base h a i (fun j => v j.val) l
        (fun j => (ih j.val j.property).2.1)
      have r : v i = f i (fun j _ => v j) := WellFounded.fix_eq z f i
      rw [r]
      dsimp only [f]
      rw [dif_pos w]
      exact Classical.choose_spec w
  have l : agrees (b ∘ v) :=
    fun i j => between v i j (fun m u => (ok i).1 ⟨m,u⟩) (fun m u => (ok j).1 ⟨m,u⟩)
  obtain ⟨F,y⟩ := read _ l
  let i : ArraySize.K := DiagramStage.Index.first
  refine ⟨F,fun a k r t => y i a k r ((ok i).2.1 a k r t),?_⟩
  intro A w
  let r := e ⟨A,w⟩
  exact ⟨v r,y r,(ok r).2.2 ⟨A,w⟩ rfl⟩
end First
end
end CountableGround
#print axioms CountableGround.First.array
