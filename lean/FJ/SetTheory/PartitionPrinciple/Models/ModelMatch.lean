import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelSeed

/-! Compare two internal wellorders. A position is matched to another
if each predecessor on either side is matched to a predecessor on the
other side. The relation is obtained by Separation. -/
namespace Material
universe u
variable {V : Type u} [Language V] [Sets V]
open Language Sets

namespace Compare
variable {A l B m t x y z : V}

def before (A l x y : V) := x ∈ A ∧ x ≠ y ∧ ¬edge l y x

omit [Sets V] in
theorem beforeDef (A l : V) : Defined₂ (before A l) :=
  fun x y => .and (.mem x (.param _)) (.and (.neg (.eq x y)) (.neg (.edge (.param _) y x)))

omit [Sets V] in
theorem other (o : OrderOn A l) (a : x ∈ A) (b : y ∈ A) (c : x ≠ y)
    (hn : ¬before A l x y) : before A l y x := by
  refine ⟨b,Ne.symm c,fun h => hn ⟨a,c,fun k => c (o.antisymm _ _ a b h k)⟩⟩

def step (A l B m t x y : V) :=
  x ∈ A ∧ y ∈ B ∧
  (∀ u, before A l u x → ∃ v, before B m v y ∧ edge t u v) ∧
  (∀ v, before B m v y → ∃ u, before A l u x ∧ edge t u v)

omit [Sets V] in
theorem stepDef (A l B m : V) {Γ : Type u} {ρ : Vars V Γ} {r i j : Γ → V}
    (t : Term ρ r) (x : Term ρ i) (y : Term ρ j) :
    Formula ρ (fun z => step A l B m (r z) (i z) (j z)) :=
  .and (.mem x (.param _)) (.and (.mem y (.param _)) (.and
    (.all (.imp (beforeDef A l .last x.prev)
      (.ex (.and (beforeDef B m .last y.prev.prev)
        (.edge t.prev.prev Term.last.prev .last)))))
    (.all (.imp (beforeDef B m .last y.prev)
      (.ex (.and (beforeDef A l .last x.prev.prev)
        (.edge t.prev.prev .last Term.last.prev)))))))

omit [Sets V] in
theorem mono {s : V} (a : ∀ u v, edge t u v → edge s u v) (h : step A l B m t x y) :
    step A l B m s x y := by
  refine ⟨h.1,h.2.1,?_,?_⟩
  · intro u b
    obtain ⟨v,c,d⟩ := h.2.2.1 u b
    exact ⟨v,c,a _ _ d⟩
  intro v b
  obtain ⟨u,c,d⟩ := h.2.2.2 v b
  exact ⟨u,c,a _ _ d⟩

def closed (A l B m t : V) := ∀ x y, step A l B m t x y → edge t x y

def Fixed (A l B m t : V) := ∀ x y, edge t x y ↔ step A l B m t x y

theorem existsFixed (A l B m : V) : ∃ t, Fixed A l B m t := by
  have cl : Defined (closed A l B m) := fun r => .all (.all
    (.imp (stepDef A l B m r.prev.prev Term.last.prev .last)
      (.edge r.prev.prev Term.last.prev .last)))
  let P x y := ∀ r, closed A l B m r → edge r x y
  have d : Defined₂ P := fun x y => .all (.imp (cl .last) (.edge .last x.prev y.prev))
  obtain ⟨t,_,g⟩ := formTable A B d
  have low : ∀ r, closed A l B m r → ∀ x y, edge t x y → edge r x y :=
    fun _ w _ _ e => ((g ..).mp e).2.2 _ w
  have ct : closed A l B m t := by
    intro x y h
    exact (g ..).mpr ⟨h.1,h.2.1,fun r a => a _ _ (mono (low r a) h)⟩
  have ds : Defined₂ (step A l B m t) := fun x y => stepDef A l B m (.param t) x y
  obtain ⟨s,_,f⟩ := graph A B ds (fun _ _ w => ⟨w.1,w.2.1⟩)
  have st : ∀ x y, edge s x y → edge t x y := fun _ _ e => ct _ _ ((f ..).mp e)
  have cs : closed A l B m s := fun _ _ h => (f ..).mpr (mono st h)
  exact ⟨t,fun x y => ⟨fun h => (f ..).mp (low s cs x y h),ct x y⟩⟩

end Compare
end Material
