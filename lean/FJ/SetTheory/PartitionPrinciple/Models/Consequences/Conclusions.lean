import FJ.SetTheory.PartitionPrinciple.Models.Consequences.PowerScale
import FJ.SetTheory.PartitionPrinciple.Cardinals.Projection

/-! Transfer all the conclusions together along the bijection of §17. -/

namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V] [Base V]
variable {o A K W B H Y r : V}

/-- The actual von Neumann cardinals and the actual power set occur
in the statements. The wellordered set W is the common width. -/
structure MainConclusions (o K W Y : V) : Prop where
  first : FirstUncountable o K
  witness : OnPower K Y W o
  projection : ∃ r, ProjectionLaws (power K) Y r
  streams : functions o (power K) ≈ₛ power K
  powers : PowerLaws (power K) Y K

/-- The additional width identification in Corollary 16.3. -/
structure TheoremsAB (o K W Y : V) : Prop extends MainConclusions o K W Y where
  second : NextOrdinal K W

theorem transferConclusions
    (first : FirstUncountable o K) (small : H ≼ power K) (parents : Width H W)
    (j : power K ≈ₛ B) (b : Basis B H)
    (ctrl : Projects B H r ∧ ParentControl B H r)
    (p : functions o H ≈ₛ H) (q : functions o B ≈ₛ B)
    (d : A ≈ₛ K) (r : PowerLaws B H A) :
    ∃ Y, H ≈ₛ Y ∧ MainConclusions o K W Y := by
  obtain ⟨Y,subY,t⟩ := asSubset small
  have u := (b.transport j).rename t
  have l := ctrl.2.large b ctrl.1.1 ctrl.1.2.1
  have c := Material.Cardinals.classify u ((transportFibre l j).rename t) (parents.move t)
  refine ⟨Y,t,first,
    ⟨subY,first.naturals,((Same.refl o).functions t.symm).trans (p.trans t),
      u.partition,fun _ => u.gap,c⟩,recodeProjection b ctrl.1 ctrl.2.bound j t,
    ((Same.refl o).functions j).trans (q.trans j.symm),first.order,subY,
    (fun _ z => z),?_,fun _ => fullPower u (le_refl _)⟩
  intro L w h
  obtain ⟨T,v,x,y,z⟩ := r.scale L w (d.fwd.trans h)
  exact ⟨T,v,((Same.refl L).functions t.symm).trans x,
    ((Same.refl L).functions j).trans y,z.trans ((Same.refl T).prod j.symm)⟩

theorem PowerScale.conclusions
    (s : PowerScale o K W B H) (b : Basis B H)
    (ctrl : Projects B H r ∧ ParentControl B H r)
    (p : functions o H ≈ₛ H) (q : functions o B ≈ₛ B)
    (d : A ≈ₛ K) (r : PowerLaws B H A) :
    ∃ Y, H ≈ₛ Y ∧ TheoremsAB o K W Y := by
  obtain ⟨Y,t,v⟩ := transferConclusions s.first s.small s.parents (s.full b) b ctrl p q d r
  exact ⟨Y,t,v,s.second⟩

end
end Material.Cardinals
