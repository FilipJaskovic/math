import FJ.SetTheory.PartitionPrinciple.Models.Wide.Realize

/-! A choice of colours in the ground. Each of at most μ sets of possible
codes has size greater than a bound for binary antichains. Taking μ
to be the successor of that bound gives every set every colour. -/
namespace DiagramStage.Construction
noncomputable section
variable [ArraySize] {M T : Type 1}
local notation "K" => ArraySize.K

class WideColumns (M : Type 1) [ArraySize] : Prop where
  gap : ∃ L : Type 1, Capacity L ∧ Size L ArraySize.K ∧ ¬Size L M ∧ Size (AboveSize L) M

/-- An interval of sizes from the binary row up to, but excluding, M. -/
def SmallColour (M X : Type 1) [ArraySize] :=
  ∃ L : Type 1, Capacity L ∧ Size L ArraySize.K ∧ ¬Size L M ∧ Size L X

namespace WideColumns
variable [WideColumns M]

theorem disjoint (z : Size M T) (p : T → M → Prop)
    (h : ∀ t, ¬SmallColour M (Subtype (p t))) :
    ∃ f : T → M, Function.Injective f ∧ ∀ t, p t (f t) := by
  obtain ⟨L,cap,len,more,size⟩ := gap (M:=M)
  obtain ⟨a,b⟩ := size.under z
  let r := fun x y => AboveSize.prior (a x) (a y)
  have w : WellFounded r := InvImage.wf a AboveSize.wfPrior
  have small (t) : Size L (Prior r t) := (AboveSize.before (a t)).via
    (fun x => ⟨a x.val,x.property⟩) (fun _ _ e => Subtype.ext (b (congrArg Subtype.val e)))
  have fresh (t) (u : ∀ y, r y t → M) :
      ∃ m, p t m ∧ ∀ y e, u y e ≠ m := by
    apply Classical.byContradiction
    intro n
    have covered (m : Subtype (p t)) : ∃ j : Prior r t, u j.val j.property = m.val :=
      Classical.byContradiction fun l => n ⟨m.val,m.property,fun y e k => l ⟨⟨y,e⟩,k⟩⟩
    apply h t
    refine ⟨L,cap,len,more,?_⟩
    refine (small t).via (fun m => Classical.choose (covered m)) ?_
    intro i j e
    exact Subtype.ext ((Classical.choose_spec (covered i)).symm.trans
      ((congrArg (fun d : Prior r t => u d.val d.property) e).trans
        (Classical.choose_spec (covered j))))
  let step := fun t u => Classical.choose (fresh t u)
  let f := w.fix (C:=fun _ => M) step
  have ok (t) : p t (f t) ∧ ∀ y, r y t → f y ≠ f t := by
    have e : f t = step t (fun y _ => f y) := WellFounded.fix_eq w step t
    rw [e]
    exact Classical.choose_spec (fresh t (fun y _ => f y))
  refine ⟨f,?_,fun t => (ok t).1⟩
  intro i j l
  rcases AboveSize.total (a i) (a j) with x|x|x
  · exact ((ok j).2 i x l).elim
  · exact b x
  exact ((ok i).2 j x l.symm).elim

theorem spread [Capacity M] (z : Size M T) (p : T → M → Prop)
    (h : ∀ t, ¬SmallColour M (Subtype (p t))) :
    ∃ f : M → M, ∀ t m, ∃ n, p t n ∧ f n = m := by
  classical
  obtain ⟨g,i,e⟩ := disjoint (z.prod (Size.same _)) (fun x => p x.1) (fun x => h x.1)
  refine ⟨fun x => if a : ∃ y, g y = x then (Classical.choose a).2 else x,fun t m =>
    ⟨g (t,m),e (t,m),?_⟩⟩
  have a : ∃ y, g y = g (t,m) := ⟨_,rfl⟩
  dsimp only
  rw [dif_pos a,i (Classical.choose_spec a)]

end WideColumns

end
end DiagramStage.Construction
