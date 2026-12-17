import FJ.SetTheory.PartitionPrinciple.Cardinals.Seed
import FJ.SetTheory.PartitionPrinciple.Cardinals.Basis

/-! A seed all of whose nonwellorderable images have its cardinality.
We first obtain the local quotient criterion and the two-term presentation. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V] [Base V]


variable {S A B X I J : V} {F G : V → V}

def ImageLaw (S : V) := ∀ X, surjects S X → ¬ WO X → X ≈ₛ S

theorem redirect (d : sub A S) (h : surjects A X) (a : Inh X) : surjects S X := by
  classical
  obtain ⟨z,m⟩ := a
  obtain ⟨f,_,l,t⟩ := h
  let F x := if x ∈ A then ev f x else z
  have k : Fn F := fun x => Expr.branch (x.mem (.const _)) (fnEv f x) (.const _)
  apply onto (f:=F) k
  · intro x _
    by_cases e : x ∈ A
    · simpa only [F,if_pos e,el] using at_val l e
    simpa only [F,if_neg e] using m
  intro y b
  obtain ⟨x,g⟩ := t y b
  have n : x ∈ A := l.src g
  exact ⟨x,d _ n,by simp only [F,if_pos n,value l.unique g]⟩

theorem ImageLaw.subset (p : ImageLaw S) (d : sub A S) (a : ¬WO A) : A ≈ₛ S := by
  obtain ⟨_,s,g,t⟩ := (Same.refl A).bij
  exact p A (redirect d ⟨_,s,g.toMaps,t⟩ (nonempty a)) a

theorem reverseWO (ac : ChoiceWO V) (o : WO X) (m : surjects A X) : X ≼ A := by
  obtain ⟨r,_,b,u⟩ := m
  obtain ⟨f,d⟩ := o.choose ac (p:=fun x y => edge r y x)
    (fun x y => (Expr.const r).edge y x) u
  exact embed (fnEv f) (fun t => b.src (d _ t)) fun a e k =>
    b.val (d _ a) (k.symm ▸ d _ e)

theorem ImageLaw.pp (p : ImageLaw S) (s : Seed S) : PP V := by
  apply (criterion s).mpr
  intro D E h b
  have m := quotientMap b
  by_cases w : WO (quotient D E)
  · exact reverseWO s.choiceWO w m
  have z : ¬ WO D := by
    rintro ⟨l,g⟩
    obtain ⟨r,_,a,t⟩ := m
    apply w
    have k : image D (ev r) = quotient D E := by
      apply Sets.ext
      intro y
      rw [mem_image (fnEv r)]
      constructor
      · rintro ⟨x,u,rfl⟩
        exact at_val a u
      intro n
      obtain ⟨x,u⟩ := t _ n
      exact ⟨_,a.src u,(value a.unique u).symm⟩
    rw [← k]
    exact WO.image ⟨l,g⟩ (fnEv r)
  exact (p _ (redirect h m (nonempty w)) w).fwd.trans (p.subset h z).bwd

theorem splitTotal {P : V → Prop} (w : Pred P) (d : Fn F) (I : V) :
    total I F ≈ₛ total (cut I P) F ⊕ₛ total (cut I (fun x => ¬P x)) F := by
  have q : Pred (fun x => ¬P x) := fun x => .neg (w x)
  constructor
  · apply coverLe
    intro z v
    obtain ⟨i,x,m,n,rfl⟩ := (mem_total d).mp v
    by_cases b : P i
    · exact .inl ((tag d).mpr ⟨(mem_cut w).mpr ⟨m,b⟩,n⟩)
    exact .inr ((tag d).mpr ⟨(mem_cut q).mpr ⟨m,b⟩,n⟩)
  apply disjointLe
  · intro z v
    obtain ⟨i,x,m,n,rfl⟩ := (mem_total d).mp v
    exact (tag d).mpr ⟨((mem_cut w).mp m).1,n⟩
  · intro z v
    obtain ⟨i,x,m,n,rfl⟩ := (mem_total d).mp v
    exact (tag d).mpr ⟨((mem_cut q).mp m).1,n⟩
  intro z v b
  obtain ⟨i,x,m,n,rfl⟩ := (mem_total d).mp v
  exact ((mem_cut q).mp ((tag d).mp b).1).2 ((mem_cut w).mp m).2

structure Homogeneous (S : V) : Prop where
  seed : Seed S
  pp : PP V
  like : ∀ X, sub X S → ¬WO X → X ≈ₛ S

namespace Homogeneous
variable (h : Homogeneous S)
include h

theorem present (X : V) : ∃ A I, WO A ∧ WO I ∧ X ≈ₛ A ⊕ₛ I ⊗ S := by
  obtain ⟨U,o,l⟩ := seedBound h.pp h.seed X
  obtain ⟨D,d,c,t⟩ := slice l
  let P i := WO (D i)
  have w : Pred P := fun i => (d i).wo
  have y : Pred (fun i => ¬P i) := fun i => .neg (w i)
  have a := o.subset (A:=cut U P) fun _ k => ((mem_cut w).mp k).1
  have b := o.subset (A:=cut U (fun i => ¬P i)) fun _ k => ((mem_cut y).mp k).1
  have r := totalSame b h.seed.choiceWO d (fnConst S) fun i k =>
    h.like _ (c i) ((mem_cut y).mp k).2
  rw [const_total] at r
  exact ⟨_,_,a.total h.seed.choiceWO d (fun _ k => ((mem_cut w).mp k).2),b,
    t.trans ((splitTotal w d U).trans ((Same.refl _).plus r))⟩

end Homogeneous

end
end Material.Cardinals
