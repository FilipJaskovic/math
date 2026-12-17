import FJ.SetTheory.PartitionPrinciple.Cardinals.Spectrum

/-! Realizing the third coordinate by the projection from B to H.
The variable rows use the actual fibres of a single map. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V] [Base V]


variable {X Y I J B H A C M D N a b c : V} {F G : V → V}

theorem parentSpectrum (t : Basis B H) (h : LargeFibre B H) (p : Profile B H A a b c) :
    Spectrum B H H (fun _ => A) (H ⊗ A) b := by
  obtain ⟨_,m⟩ := t.has
  refine ⟨p.mid.wo,fun w => p.mid.stable w.wo (t.mh w),
    p.mid.le.trans (coord₂ m),fun d => parentBlock t h p d,?_⟩
  intro S k
  obtain ⟨r,u⟩ := BadProjection t.partition
  let G := row B (ev r)
  have g : Fn G := fnRow B (fnEv r)
  let F i := G i ⊗ S
  have f : Fn F := fun i => (g i).prod (.const S)
  refine ⟨fun i => A ⊕ₛ F i,fun i => (Expr.const A).plus (f i),?_,?_⟩
  · intro i v
    have d := (swapLe (G i) S).trans (prodLe (sub_le k) (u.2.2 i v).fwd)
    exact ⟨(plusLe (le_refl _) d).trans (p.absorbMid t),inlLe _ _⟩
  have d := (totalProd g H S).trans (((projTotal u).symm.prod (.refl _)).trans (swap _ _))
  have q := totalPlus (F:=fun _ => A) (fnConst A) f H
  rw [const_total] at q
  exact q.trans ((Same.refl _).plus d)

theorem childSpectrum (t : Basis B H) (A : V) :
    Spectrum B H B (fun _ => A) (B ⊗ A) nil :=
  rigid _ _ _ _ (fun _ d => childBlock t d)

theorem subPlus (s : sub X (M ⊕ₛ N)) :
    ∃ P Q, sub P M ∧ sub Q N ∧ X ≈ₛ P ⊕ₛ Q := by
  let L (u z : V) := pair u z ∈ X
  have l (u : V) : Pred (L u) := fun x => ((Expr.const u).pair x).mem (.const X)
  let P := cut M (L nil)
  let Q := cut N (L one)
  have h : X = P ⊕ₛ Q := by
    apply Sets.ext
    intro z
    constructor
    · intro n
      rcases mem_plus.mp (s _ n) with ⟨_,k,rfl⟩|⟨_,k,rfl⟩
      · exact mem_left.mpr ((mem_cut (l nil)).mpr ⟨k,n⟩)
      exact mem_right.mpr ((mem_cut (l one)).mpr ⟨k,n⟩)
    intro v
    rcases mem_plus.mp v with ⟨_,k,rfl⟩|⟨_,k,rfl⟩
    · exact ((mem_cut (l nil)).mp k).2
    exact ((mem_cut (l one)).mp k).2
  exact ⟨P,Q,fun _ k => ((mem_cut (l nil)).mp k).1,fun _ k => ((mem_cut (l one)).mp k).1,
    by rw [h]; exact .refl _⟩

theorem sumEndpoints (B C D M N : V) :
    (C ⊕ₛ M ⊗ B) ⊕ₛ D ⊕ₛ N ⊗ B ≈ₛ (C ⊕ₛ D) ⊕ₛ (M ⊕ₛ N) ⊗ B :=
  (four _ _ _ _).trans ((Same.refl _).plus (timesPlus _ _ _).symm)

theorem Spectrum.plus (p : Spectrum B H I F C M) (q : Spectrum B H J G D N) :
    Spectrum B H (I ⊕ₛ J) (Cardinals.casesOn F G) (C ⊕ₛ D) (M ⊕ₛ N) := by
  refine ⟨p.ord.plus q.ord,fun w => (timesPlus _ _ _).fwd.trans (plusLe (p.scale w) (q.scale w)),
    (timesPlus _ _ _).fwd.trans (plusLe p.inside q.inside),?_,?_⟩
  · intro U d h
    let L x := U (pair nil x)
    let R x := U (pair one x)
    have l : Fn L := tagFn d nil
    have r : Fn R := tagFn d one
    have a := p.bounds l (fun i k => by simpa [L] using h _ (mem_left.mpr k))
    have b := q.bounds r (fun i k => by simpa [R] using h _ (mem_right.mpr k))
    have v := overPlus (I:=I) (J:=J) d l r (fun _ _ => rfl) (fun _ _ => rfl)
    exact ⟨(plusLe a.1 b.1).trans v.bwd,v.fwd.trans
      ((plusLe a.2 b.2).trans (sumEndpoints ..).fwd)⟩
  intro S s
  obtain ⟨_,_,i,j,k⟩ := subPlus s
  exact ((p.attain _ i).plus (q.attain _ j)).move
    ((sumEndpoints ..).trans ((Same.refl _).plus (k.symm.prod (.refl _))))


theorem constPlus (p : Spectrum B H I (fun _ => A) (I ⊗ A) M)
    (q : Spectrum B H J (fun _ => A) (J ⊗ A) N) :
    Spectrum B H (I ⊕ₛ J) (fun _ => A) ((I ⊕ₛ J) ⊗ A) (M ⊕ₛ N) :=
  (p.plus q).replace (fun _ _ => by simp [casesOn]; exact .refl _)
    (timesPlus _ _ _).symm (.refl _)

end
end Material.Cardinals
