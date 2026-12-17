import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.SetCodes

/-! Expand the typed names into actual trees of conditions and names.
Equality of the interpreted sets reflects equality in each type. -/
namespace SymmetricTree
open DiagramSelection
noncomputable section

open DiagramForcing Tree

open Name
namespace Dictionary
variable (A : Dictionary) {C G D : Type 1} [Group G] [Action G C]


def name : (u : Form) → u.Raw C → Name C
  | .check K, x => constant ((A K).code x)
  | .pair u v, x => pair none (name u x.1) (name v x.2)
  | .packet K E u, x => pair none (constant ((A K).code x.tag))
    (Name.all (fun i => pair none (constant ((A E).code i)) (name u (x.data i))))
  | .set u, T => node {a : C × u.Raw C // T a.1 a.2} (fun a => some a.val.1)
    (fun a => name u a.val.2)

theorem evaluate (on : C → Prop) (u : Form) (x : u.Raw C) :
    val on (A.name u x) ≈ₜ A.pure u (u.eval on x) := by
  induction u with
  | check K => exact val_constant _
  | pair u v a b => exact val_pair.trans (pair_match (a _) (b _))
  | packet K E u a =>
    refine val_pair.trans (pair_match (val_constant _) (val_all ?_))
    intro i
    exact val_pair.trans (pair_match (val_constant _) (a _))
  | set u a =>
    apply matching.mpr
    constructor
    · rintro ⟨⟨⟨p,z⟩,e⟩,h⟩
      exact ⟨⟨_,p,z,h,e,rfl⟩,rfl,a z⟩
    rintro ⟨_,p,z,h,e,rfl⟩
    exact ⟨⟨⟨(p,z),e⟩,h⟩,rfl,a z⟩

theorem reflect (on : C → Prop) (u : Form) {x y : u.Raw C} :
    val on (A.name u x) ≈ₜ val on (A.name u y) ↔ u.eval on x = u.eval on y := by
  have i := A.evaluate on u x
  have j := A.evaluate on u y
  constructor
  · exact fun e => A.faithful u (i.symm.trans (e.trans j))
  intro h
  rw [h] at i
  exact i.trans j.symm

theorem moves (g : G) (u : Form) (x : u.Raw C) :
    move g (A.name u x) ≈ₜ A.name u (u.shift g x) := by
  induction u with
  | check K => exact move_constant _ _
  | pair u v a b =>
    rw [name,move_pair]
    exact pair_match (a _) (b _)
  | packet K E u a =>
    rw [name,move_pair]
    refine pair_match (move_constant _ _) (Tree.same ?_)
    intro i
    have f (z : u.Raw C) : move g (pair none (constant ((A E).code i)) (A.name u z)) ≈ₜ
        pair none (constant ((A E).code i)) (A.name u (u.shift g z)) := by
      rw [move_pair]
      exact pair_match (move_constant _ _) (a z)
    exact f (x.data i)
  | set u a =>
    apply matching.mpr
    constructor
    · rintro ⟨⟨p,z⟩,e⟩
      have k : x (Inv.inv g • (g • p)) (u.shift (Inv.inv g) (u.shift g z)) := by
        rwa [cancelAct,Form.cancel]
      exact ⟨⟨(g • p,u.shift g z),k⟩,rfl,a z⟩
    rintro ⟨⟨p,z⟩,e⟩
    have w := a (u.shift (Inv.inv g) z)
    rw [Form.undo] at w
    exact ⟨⟨(Inv.inv g • p,u.shift (Inv.inv g) z),e⟩,congrArg some (undoAct g p),w⟩

theorem supported (Fix : D → G → Prop) (u : Form) {x : u.Raw C} (h : u.HS Fix x) :
    Name.Supported Fix (A.name u x) := by
  obtain ⟨L,k⟩ := u.hs_finite Fix x h
  refine ⟨L,?_⟩
  intro g e
  have l := A.moves g u x
  rwa [k g e] at l

theorem inherits (Fix : D → G → Prop) (u : Form) {x : u.Raw C} (h : u.HS Fix x) :
    Name.HS Fix (A.name u x) := by
  induction u with
  | check K => exact HS_constant _ _
  | pair u v a b => exact HS_pair _ (a h.1) (b h.2)
  | packet K E u a =>
    have f := A.supported Fix _ h
    have k : Name.Supported Fix (Name.all (fun i =>
        pair none (constant ((A E).code i)) (A.name u (x.data i)))) := by
      obtain ⟨S,w⟩ := f
      refine ⟨S,fun g l => ?_⟩
      have m := w g l
      rw [name,move_pair] at m
      exact (pair_inj m).2
    exact HS_pair _ (HS_constant _ _) ⟨k,fun i => HS_pair _ (HS_constant _ _) (a (h.2 i))⟩
  | set u a =>
    exact ⟨A.supported Fix _ h,fun i => a (h.2 _ _ i.property)⟩

end Dictionary
end
end SymmetricTree

open SymmetricTree.Dictionary
#print axioms evaluate
#print axioms reflect
#print axioms moves
#print axioms inherits
