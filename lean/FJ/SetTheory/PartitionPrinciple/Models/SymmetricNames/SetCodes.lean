import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.SetNames
import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.ChoiceOrder

/-! Interpret each ground alphabet by distinct pure sets.
An ordinal coding exists in the choice ground. The interpretation
theorems work for any fixed such codings, using only the finitely
many alphabets in the type of the name. -/
namespace SymmetricTree
open DiagramSelection
noncomputable section

open DiagramForcing Tree

namespace Tree

def NoLoop {C : Type 1} : Tree C → Prop
  | .node ι c u => ∀ i, ¬node ι c u ≈ₜ u i

theorem noLoop {C : Type 1} (x : Tree C) : NoLoop x := by
  induction x with
  | node ι a u ih =>
    intro i h
    have e := ih i
    generalize jh : u i = y at h e
    cases y with
    | node α b v =>
      obtain ⟨j,_,k⟩ := (matching.mp h).1 i
      rw [jh] at k
      exact e j k

end Tree

structure Atoms (K : Type 1) where
  code : K → Pure
  sep : ∀ {x y}, code x ≈ₜ code y → x = y

open DiagramStage.Construction.Zermelo in
def elements {K : Type 1} (a : K) : Pure :=
  wf.fix (C:=fun _ : K => Pure)
    (fun x rec => node {i // earlier i x} (fun _ => PUnit.unit) (fun i => rec i.val i.property)) a

open DiagramStage.Construction.Zermelo in
theorem unroll {K : Type 1} (a : K) :
    elements a = node {i // earlier i a} (fun _ => PUnit.unit) (fun i => elements i.val) := by
  unfold elements
  rw [WellFounded.fix_eq]

open DiagramStage.Construction.Zermelo in
theorem prior {K : Type 1} {a b : K} (h : earlier a b) : ¬elements b ≈ₜ elements a := by
  intro e
  have k := noLoop (elements b)
  rw [unroll b] at k e
  exact k ⟨a,h⟩ e

abbrev Dictionary := (K : Type 1) → Atoms K

open DiagramStage.Construction.Zermelo in
def standard : Dictionary := fun _ =>
  ⟨elements,by
    intro x y h
    rcases line x y with k|k|k
    · exact (prior k h.symm).elim
    · exact k
    exact (prior k h).elim⟩

namespace Dictionary
variable (A : Dictionary)

def pure : (u : Form) → u.Val → Pure
  | .check K, x => (A K).code x
  | .pair u v, x => pair PUnit.unit (pure u x.1) (pure v x.2)
  | .packet K E u, x => pair PUnit.unit ((A K).code x.tag)
    (node E (fun _ => PUnit.unit) (fun i => pair PUnit.unit ((A E).code i) (pure u (x.data i))))
  | .set u, X => node (Subtype X) (fun _ => PUnit.unit) (fun v => pure u v.val)

theorem faithful (u : Form) {x y : u.Val} (e : A.pure u x ≈ₜ A.pure u y) : x = y := by
  induction u with
  | check K => exact (A K).sep e
  | pair u v a b =>
    obtain ⟨h,k⟩ := pair_inj e
    exact Prod.ext (a h) (b k)
  | packet K E u a =>
    obtain ⟨h,k⟩ := pair_inj e
    refine Ground.Packet.ext ((A K).sep h) ?_
    intro i
    obtain ⟨j,_,l⟩ := (matching.mp k).1 i
    have m := pair_inj l
    have d : i = j := (A E).sep m.1
    subst j
    exact a m.2
  | set u a =>
    funext v
    apply propext
    obtain ⟨h,k⟩ := matching.mp e
    constructor
    · intro p
      obtain ⟨j,_,l⟩ := h ⟨v,p⟩
      have d : v = j.val := a l
      exact d.symm ▸ j.property
    intro p
    obtain ⟨i,_,l⟩ := k ⟨v,p⟩
    have d : i.val = v := a l
    exact d ▸ i.property

end Dictionary
end
end SymmetricTree

#print axioms SymmetricTree.standard
#print axioms SymmetricTree.Dictionary.faithful
