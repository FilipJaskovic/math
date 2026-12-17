import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelAbsoluteness
import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelFive

/-! The larger model can have new subsets of the domain. Each
row of the given equivalence relation is still an old subset. -/
namespace Material
universe u v
variable {V : Type u} {U : Type v} [Language V] [Language U]
open Language Sets

namespace Inside
variable [Sets V] [Sets U] (n : Inside V U)
variable {a b r x y z : V} {i j : U}

variable {d e l : V}

theorem partition (p : Partition d e) : Partition (n.up d) (n.up e) where
  bounded := by rw [← n.prodEq,n.subset]; exact p.bounded
  refl i m := by
    obtain ⟨_,rfl⟩ := n.down m
    exact n.edgeEq.mpr (p.refl _ (n.mem.mp m))
  symm _ _ m := by
    obtain ⟨_,_,rfl,rfl,g⟩ := n.endpoints m
    exact n.edgeEq.mpr (p.symm _ _ g)
  trans _ _ _ m k := by
    obtain ⟨_,_,rfl,rfl,g⟩ := n.endpoints m
    obtain ⟨_,_,h,rfl,f⟩ := n.endpoints k
    cases n.inj h
    exact n.edgeEq.mpr (p.trans _ _ _ g f)

omit [Sets U] in
theorem row (h : classAt e x a) :
    classAt (n.up e) (n.up x) (n.up a) := by
  intro u
  constructor
  · intro m
    obtain ⟨_,rfl⟩ := n.down m
    exact n.edgeEq.mpr ((h _).mp (n.mem.mp m))
  intro m
  obtain ⟨_,_,k,rfl,g⟩ := n.endpoints m
  cases n.inj k
  exact n.mem.mpr ((h _).mpr g)

theorem classes (p : Partition d e) : n.same (rows d e) (rows (n.up d) (n.up e)) := by
  intro u
  constructor
  · rintro ⟨v,m,h⟩
    obtain ⟨x,rfl⟩ := n.down m
    obtain ⟨t,q⟩ := p.row x
    exact ⟨t,⟨x,n.mem.mp m,q⟩,Sets.ext (fun z => (h z).trans (n.row q z).symm)⟩
  rintro ⟨t,⟨x,m,h⟩,rfl⟩
  exact ⟨_,n.mem.mpr m,n.row h⟩

section
omit [Sets V] [Sets U]

theorem sorts (a b : V) : n.same (both a b) (both (n.up a) (n.up b)) := by
  intro i
  constructor
  · rintro (m|m)
    · obtain ⟨_,rfl⟩ := n.down m
      exact ⟨_,.inl (n.mem.mp m),rfl⟩
    obtain ⟨_,rfl⟩ := n.down m
    exact ⟨_,.inr (n.mem.mp m),rfl⟩
  rintro ⟨_,m|m,rfl⟩
  · exact .inl (n.mem.mpr m)
  exact .inr (n.mem.mpr m)

theorem copiesEq (a b d : V) :
    n.same (copies a b d) (copies (n.up a) (n.up b) (n.up d)) := by
  intro u
  constructor
  · rintro ⟨v,m,h⟩
    obtain ⟨_,rfl⟩ := n.down m
    rcases h with rfl|rfl
    · exact ⟨_,⟨_,n.mem.mp m,.inl rfl⟩,(n.pairs ..).symm⟩
    exact ⟨_,⟨_,n.mem.mp m,.inr rfl⟩,(n.pairs ..).symm⟩
  rintro ⟨_,⟨_,m,rfl|rfl⟩,rfl⟩
  · exact ⟨_,n.mem.mpr m,.inl (n.pairs ..)⟩
  exact ⟨_,n.mem.mpr m,.inr (n.pairs ..)⟩

end

omit [Sets U] in
/-- Only descent of the wellorder test is used. -/
theorem order (o : OrderOn (n.up a) (n.up l)) : OrderOn a l := by
  constructor
  · intro x y h k f g
    have u := o.antisymm _ _ (n.mem.mpr h) (n.mem.mpr k) (n.edgeEq.mpr f) (n.edgeEq.mpr g)
    exact n.inj u
  rintro x h ⟨y,m⟩
  obtain ⟨i,u,r⟩ := o.least _ (n.subset.mpr h) ⟨_,n.mem.mpr m⟩
  obtain ⟨z,rfl⟩ := n.down u
  exact ⟨z,n.mem.mp u,fun _ v => n.edgeEq.mp (r _ (n.mem.mpr v))⟩

end Inside
end Material
#print axioms Material.Inside.classes
