import FJ.SetTheory.PartitionPrinciple.Models.Wide.Realize
import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.FirstArray

/-! A ground chain of refinements of length κ may be chosen, even
though there need not be a single condition extending the whole chain.
Every increasing chain of vertices of this length attains its union. -/
namespace DiagramForcing
open DiagramStage.Construction DiagramSelection LocalClasses
open LiftedProbe (Order)
noncomputable section
variable [ArraySize] {I G Ω : Type 1} [Group G] [Action G I] [Action G Ω]
local notation "K" => ArraySize.K


open CountableGround
open HorizontalSuffix (lt)
namespace Bits

theorem iterate {A : Type 1} (c : Bits I K) (p u : A → Bits I K)
    (inc : ∀ i, (p i).Extends (u i))
    (above : ∀ i, c.Extends (u i))
    (step : ∀ d, c.Extends d → ∃ a, d.Extends (p a)) :
    ∃ f : K → A, ∀ i j, lt i j → (u (f i)).Extends (p (f j)) := by
  classical
  obtain ⟨a,_⟩ := step c (Extends.self _)
  let ok (i : K) (v : ∀ j, lt j i → A) (b : A) :=
    ∀ j h, (u (v j h)).Extends (p b)
  let next (i : K) (v : ∀ j, lt j i → A) :=
    if e : ∃ b, ok i v b then Classical.choose e else a
  let z := ArraySize.calendar.wf
  let f := z.fix (C:=fun _ => A) next
  have h (i : K) : ok i (fun j _ => f j) (f i) := by
    induction i using z.induction with
    | h i ih =>
      let b (j : First.Below i) := u (f j.val)
      have p : First.agrees b := by
        intro x y
        rcases ArraySize.total x.val y.val with w|w|w
        · exact .inl ((ih y.val y.property _ w).next (inc _))
        · dsimp [b]; rw [w]; exact .inl (Extends.self _)
        exact .inr ((ih x.val x.property _ w).next (inc _))
      obtain ⟨d,e⟩ := First.jointly (ArraySize.short i) b p
      have ex : ∃ t, ok i (fun j _ => f j) t := by
        by_cases l : Nonempty (First.Below i)
        · obtain ⟨j⟩ := l
          obtain ⟨t,v⟩ := step d ((above _).next (e j))
          exact ⟨t,fun j h => (e ⟨j,h⟩).next v⟩
        exact ⟨a,fun j h => (l ⟨⟨j,h⟩⟩).elim⟩
      have r : f i = next i (fun j _ => f j) := WellFounded.fix_eq z next i
      rw [r]
      dsimp only [next]
      rw [dif_pos ex]
      exact Classical.choose_spec ex
  exact ⟨f,fun i j e => h j i e⟩

end Bits

theorem vertexStop {D : Type 1} [Order D] (spine : ∀ v : Vertex D, Spine v)
    (r : D) (f : K → Vertex D) (root : ∀ i, (f i).root = r)
    (up : ∀ i j, i ≤ j → ∀ s, (f i).has s → (f j).has s) :
    ∃ i, ∀ j s, (f j).has s → (f i).has s := by
  let v : Vertex D := {
    root := r
    has s := ∃ i, (f i).has s
    top := ⟨ArraySize.cuts.start,by rw [← root ArraySize.cuts.start]; exact (f _).top⟩
    inside := by rintro _ ⟨i,h⟩; rw [← root i]; exact (f i).inside h
    up := by rintro _ _ ⟨i,h⟩ a b; exact ⟨i,(f i).up h a (by rwa [root])⟩
    pair := by
      rintro s t ⟨i,h⟩ ⟨j,e⟩
      rcases ArraySize.calendar.line i j with l|l
      · obtain ⟨w,a,b,c⟩ := (f j).pair (up i j l s h) e
        exact ⟨w,⟨j,a⟩,b,c⟩
      obtain ⟨w,a,b,c⟩ := (f i).pair h (up j i l t e)
      exact ⟨w,⟨i,a⟩,b,c⟩ }
  let P := spine v
  have h (n) : ∃ i, (f i).has (P.step n).root := (P.here n).covers
  obtain ⟨i,l⟩ := ArraySize.calendar.long (fun n => Classical.choose (h n))
  refine ⟨i,fun j s a => ?_⟩
  obtain ⟨n,b⟩ := P.covers s ⟨j,a⟩
  exact (f i).up (up _ _ (l n) _ (Classical.choose_spec (h n))) b
    (by rw [root,← root j]; exact (f j).inside a)

end
end DiagramForcing
